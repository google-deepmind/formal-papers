/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Pushdown Automata and Equivalence with Context-Free Grammars

This module develops nondeterministic pushdown automata (`Language.PushdownAutomaton`),
establishes basic closure properties under empty, universal, and finite-union operations, and
proves the equivalence between acceptance by final state, acceptance by empty stack, and
context-free grammars (`Language.isPDARecognizable_iff_acceptsEmptyStack`,
`Language.isPDARecognizable_iff_isContextFree`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Language.PushdownAutomaton`: nondeterministic pushdown automaton over input alphabet `α`,
  control states `Q`, and stack alphabet `Γ`.
* `Language.PushdownAutomaton.Step`, `Language.PushdownAutomaton.Steps`: single-step and
  multi-step configuration transition semantics.
* `Language.PushdownAutomaton.accepts`, `Language.PushdownAutomaton.acceptsEmptyStack`:
  final-state and empty-stack acceptance languages.
* `Language.PushdownAutomaton.reindex`: transport of a pushdown automaton along state and stack
  equivalences.
* `Language.IsPDARecognizable`: finite-state, finite-stack, finitely branching PDA recognizability.

## Main results

* `Language.IsPDARecognizable.zero`, `Language.IsPDARecognizable.top`,
  `Language.IsPDARecognizable.union`, `Language.IsPDARecognizable.biUnion_finset`: closure of
  PDA-recognizable languages under empty, universal, binary union, and finite indexed unions.
* `Language.isPDARecognizable_iff_acceptsEmptyStack`: equivalence of final-state and empty-stack
  acceptance.
* `Language.IsContextFree.isPDARecognizable`, `Language.IsPDARecognizable.isContextFree`,
  `Language.isPDARecognizable_iff_isContextFree`: Chomsky–Schützenberger–Evey equivalence with
  context-free grammars.

## References

* M.-P. Schützenberger, *On context-free languages and push-down automata*, Information and
  Control **6** (1963), 246–264, `doi:10.1016/S0019-9958(63)90306-1`.
* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*,
  Addison-Wesley, Reading, MA, 1979, `ISBN 0-201-02988-X`.
* M. Sipser, *Introduction to the Theory of Computation*, PWS Publishing, 1997,
  `ISBN 0-534-94728-X`.
* D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*, London Mathematical
  Society Student Texts **88**, Cambridge University Press, Cambridge, 2017,
  `doi:10.1017/9781316588246`.
* Johan van Benthem, Thomas Icard, *Interleaving Logic and Counting*, arXiv:2507.05219 (2025)
  (source licensed under CC BY 4.0).
-/

public section

universe u v w v' w'

/-! ### Part 1: Pushdown Automata and Basic Closure Properties -/

namespace Language

/-- A nondeterministic pushdown automaton over input alphabet `α`, control state type `Q`, and
stack alphabet `Γ`. The transition relation `step q a g` returns pairs `(q', γ)` reachable from
state `q` by reading `a : Option α` (`none` for an ε-transition, `some c` for consuming `c`),
popping `g` from the top of the stack, and pushing `γ` onto the stack. -/
@[ext]
structure PushdownAutomaton (α : Type u) (Q : Type v) (Γ : Type w) where
  /-- Initial control state. -/
  start : Q
  /-- Initial bottom-of-stack symbol. -/
  initStack : Γ
  /-- Set of accepting states for acceptance by final state. -/
  accept : Set Q
  /-- Nondeterministic transition relation `(q, a, g) ↦ {(q', γ)}`. -/
  step : Q → Option α → Γ → Set (Q × List Γ)

namespace PushdownAutomaton

variable {α : Type u} {Q : Type v} {Γ : Type w} {Q' : Type v'} {Γ' : Type w'}

/-- Single-step configuration transition `(q, w, s) ⊢ (q', w', s')` of a pushdown automaton `P`. -/
inductive Step (P : PushdownAutomaton α Q Γ) :
    (Q × List α × List Γ) → (Q × List α × List Γ) → Prop
  /-- An ε-transition popping `g` and pushing `γ` without consuming input. -/
  | eps {q q' : Q} {w : List α} {g : Γ} {γ s : List Γ}
      (h : (q', γ) ∈ P.step q none g) :
      Step P (q, w, g :: s) (q', w, γ ++ s)
  /-- A symbol-consuming transition reading `a`, popping `g`, and pushing `γ`. -/
  | read {q q' : Q} {a : α} {w : List α} {g : Γ} {γ s : List Γ}
      (h : (q', γ) ∈ P.step q (some a) g) :
      Step P (q, a :: w, g :: s) (q', w, γ ++ s)

/-- Multi-step configuration reachability for a pushdown automaton `P`. -/
def Steps (P : PushdownAutomaton α Q Γ) :
    (Q × List α × List Γ) → (Q × List α × List Γ) → Prop :=
  Relation.ReflTransGen P.Step

/-- Definitional characterization of `PushdownAutomaton.Steps` as `Relation.ReflTransGen`. -/
theorem steps_def (P : PushdownAutomaton α Q Γ) :
    P.Steps = Relation.ReflTransGen P.Step := by rfl

/-- No single transition step can occur from an empty stack. -/
lemma not_step_nil_stack {P : PushdownAutomaton α Q Γ} {q : Q} {w : List α}
    {c : Q × List α × List Γ} : ¬ P.Step (q, w, []) c := fun h ↦ by cases h

/-- Reflexivity of multi-step configuration reachability. -/
@[refl]
lemma Steps.refl {P : PushdownAutomaton α Q Γ} (c : Q × List α × List Γ) : P.Steps c c :=
  Relation.ReflTransGen.refl

/-- Lift a single transition step to multi-step reachability. -/
lemma Steps.single {P : PushdownAutomaton α Q Γ} {c₁ c₂ : Q × List α × List Γ}
    (h : P.Step c₁ c₂) : P.Steps c₁ c₂ := Relation.ReflTransGen.single h

/-- Transitivity of multi-step configuration reachability. -/
@[trans]
lemma Steps.trans {P : PushdownAutomaton α Q Γ} {c₁ c₂ c₃ : Q × List α × List Γ}
    (h₁ : P.Steps c₁ c₂) (h₂ : P.Steps c₂ c₃) : P.Steps c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Prepend a single transition step to a multi-step run. -/
lemma Step.head {P : PushdownAutomaton α Q Γ} {c₁ c₂ c₃ : Q × List α × List Γ}
    (h₁ : P.Step c₁ c₂) (h₂ : P.Steps c₂ c₃) : P.Steps c₁ c₃ :=
  Relation.ReflTransGen.head h₁ h₂

/-- Append a single transition step to a multi-step run. -/
lemma Steps.tail {P : PushdownAutomaton α Q Γ} {c₁ c₂ c₃ : Q × List α × List Γ}
    (h₁ : P.Steps c₁ c₂) (h₂ : P.Step c₂ c₃) : P.Steps c₁ c₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Any multi-step run starting with an empty stack must have zero steps. -/
lemma Steps.nil_stack_eq {P : PushdownAutomaton α Q Γ} {q : Q} {u : List α}
    {c : Q × List α × List Γ} (h : P.Steps (q, u, []) c) : c = (q, u, []) := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hstep, _⟩
  · rfl
  · exact (not_step_nil_stack hstep).elim

/-- Appending an unread input suffix `v` preserves any multi-step run. -/
lemma Steps.append_input {P : PushdownAutomaton α Q Γ} {q q' : Q} {u u' v : List α}
    {s s' : List Γ} (h : P.Steps (q, u, s) (q', u', s')) :
    P.Steps (q, u ++ v, s) (q', u' ++ v, s') := by
  change Relation.ReflTransGen _ _ _ at h
  generalize hc₁ : (q, u, s) = c₁ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q u s with
  | refl => cases hc₁; exact Steps.refl _
  | head hstep _ ih =>
    subst hc₁
    cases hstep with
    | eps ht => exact (Step.eps ht).head (ih rfl)
    | read ht => exact (Step.read ht).head (ih rfl)

/-- Appending an untouched stack suffix `t` preserves any multi-step run. -/
lemma Steps.append_stack {P : PushdownAutomaton α Q Γ} {q q' : Q} {u u' : List α}
    {s s' t : List Γ} (h : P.Steps (q, u, s) (q', u', s')) :
    P.Steps (q, u, s ++ t) (q', u', s' ++ t) := by
  change Relation.ReflTransGen _ _ _ at h
  generalize hc₁ : (q, u, s) = c₁ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q u s with
  | refl => cases hc₁; exact Steps.refl _
  | head hstep _ ih =>
    subst hc₁
    cases hstep with
    | @eps _ q'' _ g γ s₀ ht =>
      have hs : P.Step (q, u, g :: (s₀ ++ t)) (q'', u, (γ ++ s₀) ++ t) := by
        simpa [List.append_assoc] using Step.eps (s := s₀ ++ t) ht
      exact hs.head (ih rfl)
    | @read _ q'' a u₀ g γ s₀ ht =>
      have hs : P.Step (q, a :: u₀, g :: (s₀ ++ t)) (q'', u₀, (γ ++ s₀) ++ t) := by
        simpa [List.append_assoc] using Step.read (s := s₀ ++ t) ht
      exact hs.head (ih rfl)

private inductive StepsN (P : PushdownAutomaton α Q Γ) :
    ℕ → (Q × List α × List Γ) → (Q × List α × List Γ) → Prop
  | zero (c) : StepsN P 0 c c
  | succ {n c₁ c₂ c₃} (h₁ : P.Step c₁ c₂) (h₂ : StepsN P n c₂ c₃) : StepsN P (n + 1) c₁ c₃

private lemma steps_iff_exists_stepsN {P : PushdownAutomaton α Q Γ}
    {c₁ c₂ : Q × List α × List Γ} : P.Steps c₁ c₂ ↔ ∃ n, StepsN P n c₁ c₂ := by
  constructor
  · intro h; change Relation.ReflTransGen _ _ _ at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, StepsN.zero _⟩
    | head hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, StepsN.succ hs hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact Steps.refl _
    | succ hs _ ih => exact hs.head ih

private lemma stepsN_exists_split_input {P : PushdownAutomaton α Q Γ} {n : ℕ}
    {p q : Q} {w w' : List α} {s s' : List Γ} (h : StepsN P n (p, w, s) (q, w', s')) :
    ∃ u : List α, w = u ++ w' ∧ StepsN P n (p, u, s) (q, [], s') := by
  generalize hc₁ : (p, w, s) = c₁ at h
  generalize hc₂ : (q, w', s') = c₂ at h
  induction h generalizing p w s with
  | zero => cases hc₁.trans hc₂.symm; exact ⟨[], rfl, StepsN.zero _⟩
  | succ hstep _ ih =>
    subst hc₁
    cases hstep with
    | eps ht =>
      obtain ⟨u, rfl, hu⟩ := ih rfl hc₂
      exact ⟨u, rfl, StepsN.succ (Step.eps ht) hu⟩
    | read ht =>
      obtain ⟨u, rfl, hu⟩ := ih rfl hc₂
      exact ⟨_ :: u, rfl, StepsN.succ (Step.read ht) hu⟩

private lemma stepsN_split_stack_append {P : PushdownAutomaton α Q Γ} {n : ℕ}
    {p q : Q} {w w' : List α} {s₁ s₂ : List Γ} (h : StepsN P n (p, w, s₁ ++ s₂) (q, w', [])) :
    ∃ r : Q, ∃ w₁ : List α, ∃ n₁ n₂ : ℕ, n₁ + n₂ = n ∧
      StepsN P n₁ (p, w, s₁) (r, w₁, []) ∧ StepsN P n₂ (r, w₁, s₂) (q, w', []) := by
  generalize hc₁ : (p, w, s₁ ++ s₂) = c₁ at h
  generalize hc₂ : (q, w', []) = c₂ at h
  induction h generalizing p w s₁ with
  | zero =>
    have heq := hc₁.trans hc₂.symm
    simp only [Prod.mk.injEq, List.append_eq_nil_iff] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨p, w, 0, 0, rfl, StepsN.zero _, hc₂ ▸ StepsN.zero _⟩
  | succ hstep hrest ih =>
    subst hc₁
    cases s₁ with
    | nil =>
      refine ⟨p, w, 0, _, Nat.zero_add _, StepsN.zero _, ?_⟩
      simpa [← hc₂] using StepsN.succ hstep hrest
    | cons g s₁' =>
      cases hstep with
      | @eps _ q' _ _ γ _ ht =>
        obtain ⟨r, w₁, n₁, n₂, hsum, h₁, h₂⟩ :=
          ih (p := q') (w := w) (s₁ := γ ++ s₁') (by simp [List.append_assoc]) hc₂
        exact ⟨r, w₁, n₁ + 1, n₂, by omega, StepsN.succ (Step.eps ht) h₁, h₂⟩
      | @read _ q' _ w₀ _ γ _ ht =>
        obtain ⟨r, w₁, n₁, n₂, hsum, h₁, h₂⟩ :=
          ih (p := q') (w := w₀) (s₁ := γ ++ s₁') (by simp [List.append_assoc]) hc₂
        exact ⟨r, w₁, n₁ + 1, n₂, by omega, StepsN.succ (Step.read ht) h₁, h₂⟩

/-- Any run `(p, w, s₁ ++ s₂) ⊢* (q, [], [])` splits `w = u ++ v` with `(p, u, s₁) ⊢* (r, [], [])`
and `(r, v, s₂) ⊢* (q, [], [])`. -/
lemma Steps.split_stack_empty {P : PushdownAutomaton α Q Γ} {p q : Q} {w : List α}
    {s₁ s₂ : List Γ} (h : P.Steps (p, w, s₁ ++ s₂) (q, [], [])) :
    ∃ r : Q, ∃ u v : List α, w = u ++ v ∧
      P.Steps (p, u, s₁) (r, [], []) ∧ P.Steps (r, v, s₂) (q, [], []) := by
  obtain ⟨n, hn⟩ := steps_iff_exists_stepsN.mp h
  obtain ⟨r, w₁, n₁, n₂, _, h₁, h₂⟩ := stepsN_split_stack_append hn
  obtain ⟨u, rfl, hu⟩ := stepsN_exists_split_input h₁
  exact ⟨r, u, w₁, rfl, steps_iff_exists_stepsN.mpr ⟨n₁, hu⟩,
    steps_iff_exists_stepsN.mpr ⟨n₂, h₂⟩⟩

private lemma steps_map {P : PushdownAutomaton α Q Γ} {P' : PushdownAutomaton α Q' Γ'}
    (fQ : Q → Q') (fΓ : Γ → Γ')
    (hf : ∀ q a g q' γ, (q', γ) ∈ P.step q a g → (fQ q', γ.map fΓ) ∈ P'.step (fQ q) a (fΓ g))
    {q₁ q₂ : Q} {u u' : List α} {s s' : List Γ} (h : P.Steps (q₁, u, s) (q₂, u', s')) :
    P'.Steps (fQ q₁, u, s.map fΓ) (fQ q₂, u', s'.map fΓ) := by
  change Relation.ReflTransGen _ _ _ at h
  generalize hc₁ : (q₁, u, s) = c₁ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q₁ u s with
  | refl => cases hc₁; exact Steps.refl _
  | head hstep _ ih =>
    subst hc₁
    cases hstep with
    | @eps _ q' _ g γ s₀ ht =>
      have hs : P'.Step (fQ q₁, u, fΓ g :: s₀.map fΓ) (fQ q', u, (γ ++ s₀).map fΓ) := by
        simpa [List.map_append] using Step.eps (P := P') (s := s₀.map fΓ) (hf _ _ _ _ _ ht)
      exact hs.head (ih rfl)
    | @read _ q' a u₀ g γ s₀ ht =>
      have hs : P'.Step (fQ q₁, a :: u₀, fΓ g :: s₀.map fΓ) (fQ q', u₀, (γ ++ s₀).map fΓ) := by
        simpa [List.map_append] using Step.read (P := P') (s := s₀.map fΓ) (hf _ _ _ _ _ ht)
      exact hs.head (ih rfl)

private lemma steps_of_map {P : PushdownAutomaton α Q Γ} {P' : PushdownAutomaton α Q' Γ'}
    (fQ : Q → Q') (fΓ : Γ → Γ')
    (hf : ∀ q a g p, p ∈ P'.step (fQ q) a (fΓ g) →
      ∃ q' γ, (q', γ) ∈ P.step q a g ∧ p = (fQ q', γ.map fΓ))
    {q₁ : Q} {u u' : List α} {s : List Γ} {qf : Q'} {sf : List Γ'}
    (h : P'.Steps (fQ q₁, u, s.map fΓ) (qf, u', sf)) :
    ∃ q₂ : Q, ∃ s' : List Γ, qf = fQ q₂ ∧ sf = s'.map fΓ ∧ P.Steps (q₁, u, s) (q₂, u', s') := by
  change Relation.ReflTransGen _ _ _ at h
  generalize hc₁ : (fQ q₁, u, s.map fΓ) = c₁ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q₁ u s with
  | refl => cases hc₁; exact ⟨q₁, s, rfl, rfl, Steps.refl _⟩
  | head hstep _ ih =>
    subst hc₁
    cases s with
    | nil => exact (not_step_nil_stack hstep).elim
    | cons g s₀ =>
      cases hstep with
      | eps ht =>
        obtain ⟨q', γ, hmem, hpair⟩ := hf _ _ _ _ ht
        simp only [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, rfl⟩
        obtain ⟨q₂, s', hqf, hsf, hst⟩ := ih (q₁ := q') (u := u) (s := γ ++ s₀) (by
          simp [List.map_append])
        exact ⟨q₂, s', hqf, hsf, (Step.eps hmem).head hst⟩
      | @read _ _ a u₀ _ _ _ ht =>
        obtain ⟨q', γ, hmem, hpair⟩ := hf _ _ _ _ ht
        simp only [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, rfl⟩
        obtain ⟨q₂, s', hqf, hsf, hst⟩ := ih (q₁ := q') (u := u₀) (s := γ ++ s₀) (by
          simp [List.map_append])
        exact ⟨q₂, s', hqf, hsf, (Step.read hmem).head hst⟩

/-- The language accepted by `P` by final state. -/
def accepts (P : PushdownAutomaton α Q Γ) : Language α :=
  {w | ∃ q ∈ P.accept, ∃ γ, P.Steps (P.start, w, [P.initStack]) (q, [], γ)}

/-- Definitional unfolding of `PushdownAutomaton.accepts`. -/
theorem accepts_def (P : PushdownAutomaton α Q Γ) :
    P.accepts = {w | ∃ q ∈ P.accept, ∃ γ, P.Steps (P.start, w, [P.initStack]) (q, [], γ)} := by
  rfl

/-- Membership characterization for final-state acceptance. -/
@[simp]
theorem mem_accepts_iff (P : PushdownAutomaton α Q Γ) (w : List α) :
    w ∈ P.accepts ↔ ∃ q ∈ P.accept, ∃ γ, P.Steps (P.start, w, [P.initStack]) (q, [], γ) := by
  rfl

/-- The language accepted by `P` by empty stack. -/
def acceptsEmptyStack (P : PushdownAutomaton α Q Γ) : Language α :=
  {w | ∃ q, P.Steps (P.start, w, [P.initStack]) (q, [], [])}

/-- Definitional unfolding of `PushdownAutomaton.acceptsEmptyStack`. -/
theorem acceptsEmptyStack_def (P : PushdownAutomaton α Q Γ) :
    P.acceptsEmptyStack = {w | ∃ q, P.Steps (P.start, w, [P.initStack]) (q, [], [])} := by rfl

/-- Membership characterization for empty-stack acceptance. -/
@[simp]
theorem mem_acceptsEmptyStack_iff (P : PushdownAutomaton α Q Γ) (w : List α) :
    w ∈ P.acceptsEmptyStack ↔ ∃ q, P.Steps (P.start, w, [P.initStack]) (q, [], []) := by rfl

/-- Reindex the state type and stack alphabet of a pushdown automaton along equivalences. -/
def reindex (P : PushdownAutomaton α Q Γ) (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    PushdownAutomaton α Q' Γ' where
  start := eQ P.start
  initStack := eΓ P.initStack
  accept := eQ '' P.accept
  step q' a g' := (fun p : Q × List Γ ↦ (eQ p.1, p.2.map eΓ)) '' P.step (eQ.symm q') a (eΓ.symm g')

/-- Definitional unfolding of `PushdownAutomaton.reindex`. -/
theorem reindex_def (P : PushdownAutomaton α Q Γ) (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    P.reindex eQ eΓ =
      ⟨eQ P.start, eΓ P.initStack, eQ '' P.accept,
        fun q' a g' ↦
          (fun p : Q × List Γ ↦ (eQ p.1, p.2.map eΓ)) '' P.step (eQ.symm q') a (eΓ.symm g')⟩ := by
  rfl

/-- Reindexing states and stack symbols preserves the final-state accepted language. -/
@[simp]
theorem accepts_reindex (P : PushdownAutomaton α Q Γ) (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    (P.reindex eQ eΓ).accepts = P.accepts := by
  ext w
  simp only [mem_accepts_iff]
  constructor
  · rintro ⟨qf, ⟨q, hq, rfl⟩, γ', hsteps⟩
    obtain ⟨q₂, s', hq₂, _, hst⟩ := steps_of_map (P := P) (P' := P.reindex eQ eΓ) eQ eΓ
      (fun q a g p hp ↦ by
        rcases hp with ⟨⟨q', γ⟩, hm, rfl⟩
        exact ⟨q', γ, by simpa using hm, rfl⟩) (s := [P.initStack]) hsteps
    have hqq : q = q₂ := eQ.injective hq₂
    subst hqq
    exact ⟨q, hq, s', hst⟩
  · rintro ⟨q, hq, γ, hsteps⟩
    refine ⟨eQ q, ⟨q, hq, rfl⟩, γ.map eΓ, ?_⟩
    exact steps_map (P := P) (P' := P.reindex eQ eΓ) eQ eΓ
      (fun q a g q' γ hm ↦ ⟨(q', γ), by simpa using hm, rfl⟩) hsteps

/-- Reindexing states and stack symbols preserves the empty-stack accepted language. -/
@[simp]
theorem acceptsEmptyStack_reindex (P : PushdownAutomaton α Q Γ) (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    (P.reindex eQ eΓ).acceptsEmptyStack = P.acceptsEmptyStack := by
  ext w
  simp only [mem_acceptsEmptyStack_iff]
  constructor
  · rintro ⟨q', hsteps⟩
    obtain ⟨q₂, s', _, hs', hst⟩ := steps_of_map (P := P) (P' := P.reindex eQ eΓ) eQ eΓ
      (fun q a g p hp ↦ by
        rcases hp with ⟨⟨q', γ⟩, hm, rfl⟩
        exact ⟨q', γ, by simpa using hm, rfl⟩) (s := [P.initStack]) hsteps
    have : s' = [] := by simpa using hs'.symm
    subst this
    exact ⟨q₂, hst⟩
  · rintro ⟨q, hsteps⟩
    refine ⟨eQ q, ?_⟩
    exact steps_map (P := P) (P' := P.reindex eQ eΓ) eQ eΓ
      (fun q a g q' γ hm ↦ ⟨(q', γ), by simpa using hm, rfl⟩) hsteps

/-- Reindexing states and stack symbols preserves finite branching of `step`. -/
lemma finite_step_reindex {P : PushdownAutomaton α Q Γ} (hfin : ∀ q a g, (P.step q a g).Finite)
    (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') : ∀ q' a g', ((P.reindex eQ eΓ).step q' a g').Finite :=
  fun q' a g' ↦ (hfin (eQ.symm q') a (eΓ.symm g')).image _

end PushdownAutomaton

variable {α : Type u}

/-- A language `L` is PDA-recognizable if it is accepted by final state by a finite-state,
finite-stack-alphabet, finite-transition pushdown automaton. -/
def IsPDARecognizable (L : Language α) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (P : PushdownAutomaton α Q Γ),
    (∀ q a g, (P.step q a g).Finite) ∧ P.accepts = L

/-- Definitional unfolding of `Language.IsPDARecognizable`. -/
theorem isPDARecognizable_def (L : Language α) :
    L.IsPDARecognizable =
      (∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (P : PushdownAutomaton α Q Γ),
        (∀ q a g, (P.step q a g).Finite) ∧ P.accepts = L) := by rfl

/-- Universe-polymorphic characterization of PDA-recognizability. -/
theorem isPDARecognizable_iff {L : Language α} :
    L.IsPDARecognizable ↔
      ∃ (Q : Type v) (Γ : Type w) (_ : Fintype Q) (_ : Fintype Γ)
        (P : PushdownAutomaton α Q Γ),
        (∀ q a g, (P.step q a g).Finite) ∧ P.accepts = L := by
  constructor
  · rintro ⟨Q, Γ, _, _, P, hfin, rfl⟩
    exact ⟨ULift.{v} Q, ULift.{w} Γ, inferInstance, inferInstance,
      P.reindex Equiv.ulift.symm Equiv.ulift.symm,
      P.finite_step_reindex hfin _ _, P.accepts_reindex _ _⟩
  · rintro ⟨Q, Γ, _, _, P, hfin, rfl⟩
    exact ⟨Fin (Fintype.card Q), Fin (Fintype.card Γ), inferInstance, inferInstance,
      P.reindex (Fintype.equivFin Q) (Fintype.equivFin Γ),
      P.finite_step_reindex hfin _ _, P.accepts_reindex _ _⟩

/-- The empty language is PDA-recognizable. -/
theorem IsPDARecognizable.zero : (0 : Language α).IsPDARecognizable :=
  ⟨Unit, Unit, inferInstance, inferInstance, ⟨(), (), ∅, fun _ _ _ ↦ ∅⟩,
    fun _ _ _ ↦ Set.finite_empty, by ext w; simp⟩

/-- The universal language `⊤` is PDA-recognizable. -/
theorem IsPDARecognizable.top : (⊤ : Language α).IsPDARecognizable := by
  let P : PushdownAutomaton α Unit Unit :=
    ⟨(), (), Set.univ, fun _ a _ ↦ if a.isSome then {((), [()])} else ∅⟩
  refine ⟨Unit, Unit, inferInstance, inferInstance, P,
    fun _ a _ ↦ by dsimp [P]; split_ifs <;> simp, ?_⟩
  ext w
  constructor
  · intro _; trivial
  · intro _
    refine ⟨(), Set.mem_univ _, [()], ?_⟩
    clear ‹w ∈ ⊤›
    induction w with
    | nil => exact PushdownAutomaton.Steps.refl _
    | cons c cs ih =>
      have hs : P.Step ((), c :: cs, [()]) ((), cs, [()]) :=
        PushdownAutomaton.Step.read (P := P) (q := ()) (q' := ()) (a := c) (g := ()) (γ := [()])
          (by simp [P])
      exact hs.head ih

/-- PDA-recognizable languages are closed under finite union (`L₁ + L₂`). -/
theorem IsPDARecognizable.union {L₁ L₂ : Language α}
    (h₁ : L₁.IsPDARecognizable) (h₂ : L₂.IsPDARecognizable) :
    (L₁ + L₂).IsPDARecognizable := by
  rcases h₁ with ⟨Q₁, Γ₁, _, _, P₁, hfin₁, rfl⟩
  rcases h₂ with ⟨Q₂, Γ₂, _, _, P₂, hfin₂, rfl⟩
  let fQ₁ : Q₁ → Option (Q₁ ⊕ Q₂) := fun q ↦ some (.inl q)
  let fQ₂ : Q₂ → Option (Q₁ ⊕ Q₂) := fun q ↦ some (.inr q)
  let fΓ₁ : Γ₁ → Option (Γ₁ ⊕ Γ₂) := fun g ↦ some (.inl g)
  let fΓ₂ : Γ₂ → Option (Γ₁ ⊕ Γ₂) := fun g ↦ some (.inr g)
  let P : PushdownAutomaton α (Option (Q₁ ⊕ Q₂)) (Option (Γ₁ ⊕ Γ₂)) :=
    { start := none, initStack := none
      accept := (fQ₁ '' P₁.accept) ∪ (fQ₂ '' P₂.accept)
      step := fun q a g ↦ match q, a, g with
        | none, none, none =>
            {(fQ₁ P₁.start, [fΓ₁ P₁.initStack]), (fQ₂ P₂.start, [fΓ₂ P₂.initStack])}
        | some (.inl q₁), a, some (.inl g₁) =>
            (fun p : Q₁ × List Γ₁ ↦ (fQ₁ p.1, p.2.map fΓ₁)) '' P₁.step q₁ a g₁
        | some (.inr q₂), a, some (.inr g₂) =>
            (fun p : Q₂ × List Γ₂ ↦ (fQ₂ p.1, p.2.map fΓ₂)) '' P₂.step q₂ a g₂
        | _, _, _ => ∅ }
  have hfin : ∀ q a g, (P.step q a g).Finite := by
    rintro (_ | q₁ | q₂) (_ | a) (_ | g₁ | g₂)
    · exact (Set.finite_singleton _).insert _
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (hfin₁ q₁ none g₁).image _
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (hfin₁ q₁ (some a) g₁).image _
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (hfin₂ q₂ none g₂).image _
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (hfin₂ q₂ (some a) g₂).image _
  refine ⟨_, _, inferInstance, inferInstance, P, hfin, ?_⟩
  ext w
  simp only [PushdownAutomaton.mem_accepts_iff, Language.mem_add]
  constructor
  · rintro ⟨qf, hqf, γf, hsteps⟩
    rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨_, hstep, hrest⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, _⟩
      rcases hqf with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [fQ₁, fQ₂] at h
    · cases hstep with
      | read ht => exact (Set.notMem_empty _ ht).elim
      | eps ht =>
        simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨q₁', γ₁, rfl, _, hst⟩ :=
            PushdownAutomaton.steps_of_map (P := P₁) (P' := P) fQ₁ fΓ₁
              (fun q a g p ⟨⟨q', γ⟩, hm, hp⟩ ↦ ⟨q', γ, hm, hp.symm⟩) (s := [P₁.initStack]) hrest
          rcases hqf with ⟨q₁, hq₁, h⟩ | ⟨_, _, h⟩
          · simp only [fQ₁, Option.some.injEq, Sum.inl.injEq] at h; subst h
            exact Or.inl ⟨q₁, hq₁, γ₁, hst⟩
          · simp [fQ₁, fQ₂] at h
        · obtain ⟨q₂', γ₂, rfl, _, hst⟩ :=
            PushdownAutomaton.steps_of_map (P := P₂) (P' := P) fQ₂ fΓ₂
              (fun q a g p ⟨⟨q', γ⟩, hm, hp⟩ ↦ ⟨q', γ, hm, hp.symm⟩) (s := [P₂.initStack]) hrest
          rcases hqf with ⟨_, _, h⟩ | ⟨q₂, hq₂, h⟩
          · simp [fQ₁, fQ₂] at h
          · simp only [fQ₂, Option.some.injEq, Sum.inr.injEq] at h; subst h
            exact Or.inr ⟨q₂, hq₂, γ₂, hst⟩
  · rintro (⟨q₁, hq₁, γ₁, hst⟩ | ⟨q₂, hq₂, γ₂, hst⟩)
    · refine ⟨fQ₁ q₁, Or.inl ⟨q₁, hq₁, rfl⟩, γ₁.map fΓ₁, ?_⟩
      have h0 : P.Step (none, w, [none]) (fQ₁ P₁.start, w, [fΓ₁ P₁.initStack]) :=
        PushdownAutomaton.Step.eps (P := P) (q := none) (q' := fQ₁ P₁.start) (g := none)
          (γ := [fΓ₁ P₁.initStack]) (by simp [P])
      have h1 : P.Steps (fQ₁ P₁.start, w, [fΓ₁ P₁.initStack]) (fQ₁ q₁, [], γ₁.map fΓ₁) :=
        PushdownAutomaton.steps_map (P := P₁) (P' := P) fQ₁ fΓ₁
          (fun _ _ _ q' γ hm ↦ ⟨(q', γ), hm, rfl⟩) hst
      exact h0.head h1
    · refine ⟨fQ₂ q₂, Or.inr ⟨q₂, hq₂, rfl⟩, γ₂.map fΓ₂, ?_⟩
      have h0 : P.Step (none, w, [none]) (fQ₂ P₂.start, w, [fΓ₂ P₂.initStack]) :=
        PushdownAutomaton.Step.eps (P := P) (q := none) (q' := fQ₂ P₂.start) (g := none)
          (γ := [fΓ₂ P₂.initStack]) (by simp [P])
      have h1 : P.Steps (fQ₂ P₂.start, w, [fΓ₂ P₂.initStack]) (fQ₂ q₂, [], γ₂.map fΓ₂) :=
        PushdownAutomaton.steps_map (P := P₂) (P' := P) fQ₂ fΓ₂
          (fun _ _ _ q' γ hm ↦ ⟨(q', γ), hm, rfl⟩) hst
      exact h0.head h1

/-- PDA-recognizable languages are closed under finite indexed unions over any `Finset`. -/
theorem IsPDARecognizable.biUnion_finset {ι : Type*} (s : Finset ι) {L : ι → Language α}
    (hL : ∀ i ∈ s, (L i).IsPDARecognizable) :
    Language.IsPDARecognizable (⋃ i ∈ s, (L i : Set (List α))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty :
        (⋃ i ∈ (∅ : Finset ι), (L i : Set (List α))) = ((0 : Language α) : Set (List α)) := by
      ext w
      constructor
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨_, hi, _⟩
        exact absurd hi (Finset.notMem_empty _)
      · intro hw
        exact absurd hw (Set.notMem_empty w)
    rw [hempty]
    exact IsPDARecognizable.zero
  | @insert a s _ ih =>
    let rest : Language α := ⋃ i ∈ s, (L i : Set (List α))
    have heq :
        (⋃ i ∈ insert a s, (L i : Set (List α))) = ((L a + rest : Language α) : Set (List α)) := by
      ext w
      change (w ∈ ⋃ i ∈ insert a s, (L i : Set (List α))) ↔ w ∈ L a ∨ w ∈ rest
      constructor
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨i, hi, hwi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hwi
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, his, hwi⟩)
      · rintro (hw | hw)
        · exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, hw⟩
        · rcases Set.mem_iUnion₂.mp hw with ⟨i, his, hwi⟩
          exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem his, hwi⟩
    rw [heq]
    exact (hL a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

end Language

/-! ### Part 2: Final-State vs Empty-Stack Acceptance and Context-Free Grammars -/

section Equivalence

open Language

variable {α : Type u}

private def toEmptyStackPDA {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    PushdownAutomaton α (Bool ⊕ Q) (Option Γ) where
  start := .inl false
  initStack := none
  accept := ∅
  step q a g := match q, a, g with
    | .inl false, none, none => {(.inr P.start, [some P.initStack, none])}
    | .inr q, none, some g =>
        ((fun p : Q × List Γ ↦ (.inr p.1, p.2.map some)) '' P.step q none g) ∪
          {p | q ∈ P.accept ∧ p = (.inl true, [])}
    | .inr q, some c, some g =>
        (fun p : Q × List Γ ↦ (.inr p.1, p.2.map some)) '' P.step q (some c) g
    | .inr q, none, none => {p | q ∈ P.accept ∧ p = (.inl true, [])}
    | .inl true, none, _ => {(.inl true, [])}
    | _, _, _ => ∅

private lemma toEmptyStackPDA_finite {Q Γ : Type*} {P : PushdownAutomaton α Q Γ}
    (hfin : ∀ q a g, (P.step q a g).Finite) :
    ∀ q a g, ((toEmptyStackPDA P).step q a g).Finite := by
  rintro (b | q) (_ | c) (_ | g)
  · cases b <;> exact Set.finite_singleton _
  · cases b
    · exact Set.finite_empty
    · exact Set.finite_singleton _
  · cases b <;> exact Set.finite_empty
  · cases b <;> exact Set.finite_empty
  · exact (Set.finite_singleton ((Sum.inl true : Bool ⊕ Q), ([] : List (Option Γ)))).subset
      fun _ hp ↦ hp.2
  · exact ((hfin q none g).image _).union
      ((Set.finite_singleton ((Sum.inl true : Bool ⊕ Q), ([] : List (Option Γ)))).subset
        fun _ hp ↦ hp.2)
  · exact Set.finite_empty
  · exact (hfin q (some c) g).image _

private lemma toEmptyStackPDA_acceptsEmptyStack {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    (toEmptyStackPDA P).acceptsEmptyStack = P.accepts := by
  let E := toEmptyStackPDA P
  have hsim : ∀ {q₁ q₂ : Q} {u u' : List α} {s s' : List Γ},
      P.Steps (q₁, u, s) (q₂, u', s') →
      E.Steps (.inr q₁, u, s.map some ++ [none]) (.inr q₂, u', s'.map some ++ [none]) :=
    fun h ↦ (PushdownAutomaton.steps_map (P := P) (P' := E) Sum.inr some (fun q a g q' γ hm ↦ by
      cases a
      · exact Or.inl ⟨(q', γ), hm, rfl⟩
      · exact ⟨(q', γ), hm, rfl⟩) h).append_stack
  have hdrain : ∀ t : List (Option Γ), E.Steps (.inl true, [], t) (.inl true, [], []) := by
    intro t
    induction t with
    | nil => exact PushdownAutomaton.Steps.refl _
    | cons x xs ih =>
      have hx : E.Step (.inl true, [], x :: xs) (.inl true, [], xs) :=
        PushdownAutomaton.Step.eps (P := E) (q := .inl true) (g := x) (γ := [])
          (by simp [E, toEmptyStackPDA])
      exact hx.head ih
  have hdrain_nil : ∀ {w : List α} {t : List (Option Γ)} {qf : Bool ⊕ Q},
      E.Steps (.inl true, w, t) (qf, [], []) → w = [] := by
    intro w t qf h; change Relation.ReflTransGen _ _ _ at h
    generalize hc₁ : (Sum.inl true, w, t) = c₁ at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing w t with
    | refl => cases hc₁; rfl
    | head hstep _ ih =>
      subst hc₁
      cases hstep with
      | eps ht =>
        simp only [E, toEmptyStackPDA, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩; exact ih rfl
      | read ht => exact (Set.notMem_empty _ ht).elim
  have hrev : ∀ {q₁ : Q} {w : List α} {s : List Γ} {qf : Bool ⊕ Q},
      E.Steps (.inr q₁, w, s.map some ++ [none]) (qf, [], []) →
      ∃ q₂ ∈ P.accept, ∃ γ : List Γ, P.Steps (q₁, w, s) (q₂, [], γ) := by
    intro q₁ w s qf h; change Relation.ReflTransGen _ _ _ at h
    generalize hc₁ : (Sum.inr q₁, w, s.map some ++ [none]) = c₁ at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing q₁ w s with
    | refl => simp at hc₁
    | head hstep hrest ih =>
      subst hc₁
      cases s with
      | nil =>
        cases hstep with
        | read ht => exact (Set.notMem_empty _ ht).elim
        | eps ht =>
          rcases ht with ⟨hacc, hp⟩; simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
          have hw := hdrain_nil hrest; subst hw
          exact ⟨q₁, hacc, [], PushdownAutomaton.Steps.refl _⟩
      | cons g s' =>
        cases hstep with
        | eps ht =>
          rcases ht with ⟨⟨q', γ⟩, hmem, hp⟩ | ⟨hq₁, hp⟩
          · simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
            obtain ⟨q₂, hq₂, γ₂, hst⟩ :=
              ih (q₁ := q') (w := w) (s := γ ++ s') (by simp [List.map_append, List.append_assoc])
            exact ⟨q₂, hq₂, γ₂, (PushdownAutomaton.Step.eps hmem).head hst⟩
          · simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
            have hw := hdrain_nil hrest; subst hw
            exact ⟨q₁, hq₁, g :: s', PushdownAutomaton.Steps.refl _⟩
        | @read _ _ _ w₀ _ _ _ ht =>
          rcases ht with ⟨⟨q', γ⟩, hmem, hp⟩
          simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
          obtain ⟨q₂, hq₂, γ₂, hst⟩ :=
            ih (q₁ := q') (w := w₀) (s := γ ++ s') (by simp [List.map_append, List.append_assoc])
          exact ⟨q₂, hq₂, γ₂, (PushdownAutomaton.Step.read hmem).head hst⟩
  ext w
  simp only [PushdownAutomaton.mem_acceptsEmptyStack_iff, PushdownAutomaton.mem_accepts_iff]
  constructor
  · rintro ⟨qf, hsteps⟩
    rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨_, hstep, hrest⟩
    · simp at heq
    · cases hstep with
      | read ht => exact (Set.notMem_empty _ ht).elim
      | eps ht =>
        simp only [toEmptyStackPDA, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        exact hrev (s := [P.initStack]) hrest
  · rintro ⟨q, hq, γ, hst⟩
    refine ⟨.inl true, ?_⟩
    have h0 : E.Step (.inl false, w, [none]) (.inr P.start, w, [some P.initStack, none]) :=
      PushdownAutomaton.Step.eps (P := E) (q := .inl false) (q' := .inr P.start) (g := none)
        (γ := [some P.initStack, none]) (by simp [E, toEmptyStackPDA])
    have h1 := hsim hst
    cases γ with
    | nil =>
      have h2 : E.Step (.inr q, [], [none]) (.inl true, [], []) :=
        PushdownAutomaton.Step.eps (P := E) (q := .inr q) (q' := .inl true) (g := none) (γ := [])
          ⟨hq, rfl⟩
      exact h0.head (h1.tail h2)
    | cons g γ' =>
      have h2 : E.Step (.inr q, [], some g :: (γ'.map some ++ [none]))
          (.inl true, [], γ'.map some ++ [none]) :=
        PushdownAutomaton.Step.eps (P := E) (q := .inr q) (q' := .inl true) (g := some g)
          (γ := []) (Or.inr ⟨hq, rfl⟩)
      exact h0.head (h1.trans (h2.head (hdrain _)))

private def toFinalStatePDA {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    PushdownAutomaton α (Bool ⊕ Q) (Option Γ) where
  start := .inl false
  initStack := none
  accept := {.inl true}
  step q a g := match q, a, g with
    | .inl false, none, none => {(.inr P.start, [some P.initStack, none])}
    | .inr q, a, some g => (fun p : Q × List Γ ↦ (.inr p.1, p.2.map some)) '' P.step q a g
    | .inr _, none, none => {(.inl true, [])}
    | _, _, _ => ∅

private lemma toFinalStatePDA_finite {Q Γ : Type*} {P : PushdownAutomaton α Q Γ}
    (hfin : ∀ q a g, (P.step q a g).Finite) :
    ∀ q a g, ((toFinalStatePDA P).step q a g).Finite := by
  rintro (b | q) (_ | c) (_ | g)
  · cases b
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  · cases b <;> exact Set.finite_empty
  · cases b <;> exact Set.finite_empty
  · cases b <;> exact Set.finite_empty
  · exact Set.finite_singleton _
  · exact (hfin q none g).image _
  · exact Set.finite_empty
  · exact (hfin q (some c) g).image _

private lemma toFinalStatePDA_accepts {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    (toFinalStatePDA P).accepts = P.acceptsEmptyStack := by
  let F := toFinalStatePDA P
  have hsim : ∀ {q₁ q₂ : Q} {u u' : List α} {s s' : List Γ},
      P.Steps (q₁, u, s) (q₂, u', s') →
      F.Steps (.inr q₁, u, s.map some ++ [none]) (.inr q₂, u', s'.map some ++ [none]) :=
    fun h ↦ (PushdownAutomaton.steps_map (P := P) (P' := F) Sum.inr some
      (fun _ _ _ q' γ hm ↦ ⟨(q', γ), hm, rfl⟩) h).append_stack
  have hrev : ∀ {q₁ : Q} {w : List α} {s : List Γ} {γf : List (Option Γ)},
      F.Steps (.inr q₁, w, s.map some ++ [none]) (.inl true, [], γf) →
      ∃ q₂ : Q, P.Steps (q₁, w, s) (q₂, [], []) := by
    intro q₁ w s γf h; change Relation.ReflTransGen _ _ _ at h
    generalize hc₁ : (Sum.inr q₁, w, s.map some ++ [none]) = c₁ at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing q₁ w s with
    | refl => simp at hc₁
    | head hstep hrest ih =>
      subst hc₁
      cases s with
      | nil =>
        cases hstep with
        | read ht => exact (Set.notMem_empty _ ht).elim
        | eps ht =>
          simp only [F, toFinalStatePDA, Set.mem_singleton_iff, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩
          have heq := PushdownAutomaton.Steps.nil_stack_eq hrest
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, hw, _⟩; subst hw
          exact ⟨q₁, PushdownAutomaton.Steps.refl _⟩
      | cons g s' =>
        cases hstep with
        | eps ht =>
          rcases ht with ⟨⟨q', γ⟩, hmem, hp⟩
          simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
          obtain ⟨q₂, hst⟩ :=
            ih (q₁ := q') (w := w) (s := γ ++ s') (by simp [List.map_append, List.append_assoc])
          exact ⟨q₂, (PushdownAutomaton.Step.eps hmem).head hst⟩
        | @read _ _ _ w₀ _ _ _ ht =>
          rcases ht with ⟨⟨q', γ⟩, hmem, hp⟩
          simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
          obtain ⟨q₂, hst⟩ :=
            ih (q₁ := q') (w := w₀) (s := γ ++ s') (by simp [List.map_append, List.append_assoc])
          exact ⟨q₂, (PushdownAutomaton.Step.read hmem).head hst⟩
  ext w
  simp only [PushdownAutomaton.mem_accepts_iff, PushdownAutomaton.mem_acceptsEmptyStack_iff,
    toFinalStatePDA, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨γf, hsteps⟩
    rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨_, hstep, hrest⟩
    · simp at heq
    · cases hstep with
      | read ht => exact (Set.notMem_empty _ ht).elim
      | eps ht =>
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        exact hrev (s := [P.initStack]) hrest
  · rintro ⟨q, hst⟩
    refine ⟨[], ?_⟩
    have h0 : F.Step (.inl false, w, [none]) (.inr P.start, w, [some P.initStack, none]) :=
      PushdownAutomaton.Step.eps (P := F) (q := .inl false) (q' := .inr P.start) (g := none)
        (γ := [some P.initStack, none]) (by simp [F, toFinalStatePDA])
    have h2 : F.Step (.inr q, [], [none]) (.inl true, [], []) :=
      PushdownAutomaton.Step.eps (P := F) (q := .inr q) (g := none) (γ := [])
        (by simp [F, toFinalStatePDA])
    exact h0.head ((hsim hst).tail h2)

/-- Acceptance by final state and acceptance by empty stack define the same class of languages
for finite-transition pushdown automata. -/
theorem Language.isPDARecognizable_iff_acceptsEmptyStack (L : Language α) :
    L.IsPDARecognizable ↔
      ∃ (Q : Type v) (Γ : Type w) (_ : Fintype Q) (_ : Fintype Γ)
        (P : PushdownAutomaton α Q Γ),
        (∀ q a g, (P.step q a g).Finite) ∧ P.acceptsEmptyStack = L := by
  constructor
  · intro h
    rw [Language.isPDARecognizable_iff.{u, v, w}] at h
    rcases h with ⟨Q, Γ, _, _, P, hfin, rfl⟩
    exact ⟨Bool ⊕ Q, Option Γ, inferInstance, inferInstance, toEmptyStackPDA P,
      toEmptyStackPDA_finite hfin, toEmptyStackPDA_acceptsEmptyStack P⟩
  · rintro ⟨Q, Γ, _, _, P, hfin, rfl⟩
    rw [Language.isPDARecognizable_iff.{u, v, w}]
    exact ⟨Bool ⊕ Q, Option Γ, inferInstance, inferInstance, toFinalStatePDA P,
      toFinalStatePDA_finite hfin, toFinalStatePDA_accepts P⟩

private lemma isPDARecognizable_of_acceptsEmptyStack {Q : Type v} {Γ : Type w}
    [Finite Q] [Finite Γ] (P : PushdownAutomaton α Q Γ)
    (hfin : ∀ q a g, (P.step q a g).Finite) : P.acceptsEmptyStack.IsPDARecognizable := by
  have hQ : Fintype Q := Fintype.ofFinite Q
  have hΓ : Fintype Γ := Fintype.ofFinite Γ
  rw [Language.isPDARecognizable_iff.{u, v, w}]
  exact ⟨Bool ⊕ Q, Option Γ, inferInstance, inferInstance, toFinalStatePDA P,
    toFinalStatePDA_finite hfin, toFinalStatePDA_accepts P⟩

/-- Every context-free language is PDA-recognizable (for any alphabet `α`, finite or infinite). -/
theorem Language.IsContextFree.isPDARecognizable {L : Language α} (hL : L.IsContextFree) :
    L.IsPDARecognizable := by
  classical
  rcases hL with ⟨g, rfl⟩
  -- Step 1: Restrict the stack alphabet to symbols appearing in `g` and construct the 1-state PDA.
  let S : Finset (Symbol α g.NT) :=
    insert (.nonterminal g.initial)
      (g.rules.biUnion fun r ↦ insert (.nonterminal r.input) r.output.toFinset)
  let Γ := {x : Symbol α g.NT // x ∈ S}
  have hinit : Symbol.nonterminal g.initial ∈ S := Finset.mem_insert_self _ _
  have hout : ∀ r ∈ g.rules, ∀ x ∈ r.output, x ∈ S := fun r hr x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)⟩)
  let liftRule (r : {r // r ∈ g.rules}) : List Γ :=
    r.val.output.attach.map fun x ↦ ⟨x.val, hout r.val r.property x.val x.property⟩
  have hliftRule : ∀ r : {r // r ∈ g.rules}, (liftRule r).map Subtype.val = r.val.output := by
    intro r; simp [liftRule, List.map_map, Function.comp_def]
  let P : PushdownAutomaton α Unit Γ :=
    { start := (), initStack := ⟨.nonterminal g.initial, hinit⟩, accept := ∅
      step := fun _ a x ↦ match a, x.val with
        | none, .nonterminal A =>
            (fun r : {r // r ∈ g.rules} ↦ ((), liftRule r)) '' {r | r.val.input = A}
        | some c, .terminal b => if c = b then {((), [])} else ∅
        | _, _ => ∅ }
  have hfin : ∀ q a x, (P.step q a x).Finite := by
    rintro _ (_ | c) ⟨(_ | A), _⟩
    · exact Set.finite_empty
    · exact (Set.toFinite _).image _
    · dsimp [P]; split_ifs <;> simp
    · exact Set.finite_empty
  -- Step 2: Soundness (`P.acceptsEmptyStack ≤ g.language`) by induction on the run.
  have hrev : ∀ {w : List α} {γ : List Γ},
      P.Steps ((), w, γ) ((), [], []) → g.Derives (γ.map Subtype.val) (w.map Symbol.terminal) := by
    intro w γ h; change Relation.ReflTransGen _ _ _ at h
    generalize hc₁ : ((), w, γ) = c₁ at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing w γ with
    | refl => cases hc₁; exact ContextFreeGrammar.Derives.refl _
    | head hstep _ ih =>
      subst hc₁
      cases γ with
      | nil => exact (PushdownAutomaton.not_step_nil_stack hstep).elim
      | cons x γ' =>
        cases hstep with
        | eps ht =>
          rcases x with ⟨(_ | A), _⟩
          · exact (Set.notMem_empty _ ht).elim
          · rcases ht with ⟨r, hrA, hp⟩; simp only [Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩
            have hprod : g.Produces (.nonterminal A :: γ'.map Subtype.val)
                (r.val.output ++ γ'.map Subtype.val) :=
              ⟨r.val, r.property, hrA ▸ ContextFreeRule.Rewrites.head _⟩
            have hrest := ih rfl; rw [List.map_append, hliftRule] at hrest
            exact hprod.trans_derives hrest
        | @read _ _ c w₀ _ _ _ ht =>
          rcases x with ⟨(b | _), _⟩
          · dsimp [P] at ht
            split_ifs at ht with hcb
            · subst hcb; simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
              rcases ht with ⟨_, rfl⟩
              simpa using (ih rfl).append_left [Symbol.terminal c]
            · exact (Set.notMem_empty _ ht).elim
          · exact (Set.notMem_empty _ ht).elim
  -- Step 3: Completeness (`g.language ≤ P.acceptsEmptyStack`) by induction on the derivation.
  have hfwd_term : ∀ (w : List α) (γ : List Γ),
      γ.map Subtype.val = w.map Symbol.terminal → P.Steps ((), w, γ) ((), [], []) := by
    intro w
    induction w with
    | nil => rintro (_ | _) h <;> [exact PushdownAutomaton.Steps.refl _; simp at h]
    | cons a w' ih =>
      rintro (_ | ⟨⟨sx, hsx⟩, γ'⟩) h; · simp at h
      simp only [List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, h₂⟩
      have hs : P.Step ((), a :: w', ⟨.terminal a, hsx⟩ :: γ') ((), w', γ') := by
        simpa using PushdownAutomaton.Step.read (P := P) (γ := []) (by simp [P])
      exact hs.head (ih γ' h₂)
  have hfwd_prod : ∀ {u v : List (Symbol α g.NT)}, g.Produces u v →
      ∀ {γu γv : List Γ} {w : List α}, γu.map Subtype.val = u → γv.map Subtype.val = v →
        P.Steps ((), w, γv) ((), [], []) → P.Steps ((), w, γu) ((), [], []) := by
    intro u v ⟨r, hr, hrw⟩ γu γv w hγu hγv hsteps
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hsplit : ∀ {l : List Γ} {a b : List (Symbol α g.NT)}, l.map Subtype.val = a ++ b →
        ∃ la lb : List Γ, l = la ++ lb ∧ la.map Subtype.val = a ∧ lb.map Subtype.val = b := by
      intro l a b hab
      refine ⟨l.take a.length, l.drop a.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
      · rw [List.map_take, hab, List.take_left]
      · rw [List.map_drop, hab, List.drop_left]
    obtain ⟨γp, γmq, rfl, hγp, hγmq⟩ := hsplit (by simpa [List.append_assoc] using hγu)
    cases γmq with
    | nil => simp at hγmq
    | cons xA γq =>
      rcases xA with ⟨sx, hsx⟩
      simp only [List.map_cons, List.cons.injEq] at hγmq
      rcases hγmq with ⟨rfl, hγq⟩
      have hγv_eq : γv = γp ++ liftRule ⟨r, hr⟩ ++ γq := by
        apply List.map_injective_iff.mpr Subtype.val_injective
        simp [hγv, hγp, hγq, hliftRule]
      rw [hγv_eq, List.append_assoc] at hsteps
      obtain ⟨uState, w₁, w₂, rfl, h₁, h₂⟩ := hsteps.split_stack_empty
      cases uState
      have hstep : P.Step ((), w₂, ⟨.nonterminal r.input, hsx⟩ :: γq)
          ((), w₂, liftRule ⟨r, hr⟩ ++ γq) :=
        PushdownAutomaton.Step.eps (P := P) ⟨⟨r, hr⟩, rfl, rfl⟩
      have h₁' : P.Steps ((), w₁ ++ w₂, γp ++ ⟨.nonterminal r.input, hsx⟩ :: γq)
          ((), w₂, ⟨.nonterminal r.input, hsx⟩ :: γq) := by
        simpa using (h₁.append_input (v := w₂)).append_stack
          (t := ⟨.nonterminal r.input, hsx⟩ :: γq)
      exact h₁'.trans (hstep.head h₂)
  have hfwd : ∀ {u v : List (Symbol α g.NT)}, g.Derives u v →
      ∀ (w : List α), v = w.map Symbol.terminal → ∀ (hu : ∀ x ∈ u, x ∈ S),
        P.Steps ((), w, u.attach.map fun x ↦ ⟨x.val, hu x.val x.property⟩) ((), [], []) := by
    intro u v h w hv hu; change Relation.ReflTransGen _ _ _ at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact hfwd_term w _ (by rw [← hv]; simp [List.map_map, Function.comp_def])
    | head hprod _ ih =>
      rename_i u₁ u₂ _
      have hu₂ : ∀ x ∈ u₂, x ∈ S := by
        rcases hprod with ⟨r, hr, hrw⟩; obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
        intro x hx; simp only [List.mem_append] at hx
        rcases hx with (hp | ho) | hq
        · exact hu x (by simp [hp])
        · exact hout r hr x ho
        · exact hu x (by simp [hq])
      exact hfwd_prod hprod (by simp [List.map_map, Function.comp_def])
        (by simp [List.map_map, Function.comp_def]) (ih hu₂)
  -- Step 4: Conclude PDA-recognizability by converting empty-stack acceptance to final-state.
  have heq : P.acceptsEmptyStack = g.language := by
    ext w
    simp only [PushdownAutomaton.mem_acceptsEmptyStack_iff, ContextFreeGrammar.mem_language_iff]
    constructor
    · rintro ⟨_, hst⟩; simpa using hrev hst
    · intro hder
      refine ⟨(), ?_⟩
      simpa [P] using hfwd hder w rfl (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact hinit)
  rw [← heq]
  exact isPDARecognizable_of_acceptsEmptyStack P hfin

private def lastState {Q Γ : Type*} (q₀ : Q) (γ : List Γ) (f : Fin γ.length → Q) : Q :=
  if h : 0 < γ.length then f ⟨γ.length - 1, by omega⟩ else q₀

private def tripleNTList {Q Γ : Type*} (q₀ : Q) (γ : List Γ) (f : Fin γ.length → Q) :
    List (Symbol α (Option (Q × Γ × Q))) :=
  List.ofFn fun i : Fin γ.length ↦
    .nonterminal (some (if i.val = 0 then q₀ else f ⟨i.val - 1, by omega⟩, γ[i], f i))

private lemma lastState_cons {Q Γ : Type*} (q₀ : Q) (B : Γ) (γ : List Γ)
    (f : Fin (B :: γ).length → Q) :
    lastState q₀ (B :: γ) f = lastState (f ⟨0, by simp⟩) γ (fun i ↦ f i.succ) := by
  cases γ with
  | nil => simp [lastState]
  | cons B' γ' => simp [lastState, Fin.succ]

private lemma tripleNTList_cons {Q Γ : Type*} (q₀ : Q) (B : Γ) (γ : List Γ)
    (f : Fin (B :: γ).length → Q) :
    tripleNTList (α := α) q₀ (B :: γ) f =
      .nonterminal (some (q₀, B, f ⟨0, by simp⟩)) ::
        tripleNTList (f ⟨0, by simp⟩) γ (fun i ↦ f i.succ) := by
  simp only [tripleNTList, List.length_cons, List.ofFn_succ, Fin.val_zero, ↓reduceIte,
    List.cons.injEq]
  refine ⟨rfl, ?_⟩
  congr 1; funext i
  by_cases hi : i.val = 0
  · simp [hi, Fin.succ]
  · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hi,
      Nat.add_sub_cancel, Symbol.nonterminal.injEq, Option.some.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, List.getElem_cons_succ _ _ _ _⟩
    congr 1; ext; simp; omega

private def chainSteps {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    List (Symbol α (Option (Q × Γ × Q))) → List α → Prop
  | [], w => w = []
  | .terminal a :: s, w => ∃ w', w = a :: w' ∧ chainSteps P s w'
  | .nonterminal (some (p, A, q)) :: s, w =>
      ∃ u v, w = u ++ v ∧ P.Steps (p, u, [A]) (q, [], []) ∧ chainSteps P s v
  | .nonterminal none :: s, w =>
      ∃ u v, w = u ++ v ∧ u ∈ P.acceptsEmptyStack ∧ chainSteps P s v

private lemma chainSteps_append_iff {Q Γ : Type*} (P : PushdownAutomaton α Q Γ)
    {s₁ s₂ : List (Symbol α (Option (Q × Γ × Q)))} {w : List α} :
    chainSteps P (s₁ ++ s₂) w ↔ ∃ u v, w = u ++ v ∧ chainSteps P s₁ u ∧ chainSteps P s₂ v := by
  have hcons_split (R S₂ S₃ : List α → Prop) (w : List α) :
      (∃ u₁ v₁, w = u₁ ++ v₁ ∧ R u₁ ∧ ∃ u₂ v₂, v₁ = u₂ ++ v₂ ∧ S₂ u₂ ∧ S₃ v₂) ↔
        ∃ u v, w = u ++ v ∧ (∃ u₁ v₁, u = u₁ ++ v₁ ∧ R u₁ ∧ S₂ v₁) ∧ S₃ v := by
    constructor
    · rintro ⟨u₁, _, rfl, hu₁, u₂, v₂, rfl, hu₂, hv₂⟩
      exact ⟨u₁ ++ u₂, v₂, by simp [List.append_assoc], ⟨u₁, u₂, rfl, hu₁, hu₂⟩, hv₂⟩
    · rintro ⟨_, v₂, rfl, ⟨u₁, u₂, rfl, hu₁, hu₂⟩, hv₂⟩
      exact ⟨u₁, u₂ ++ v₂, by simp [List.append_assoc], hu₁, u₂, v₂, rfl, hu₂, hv₂⟩
  induction s₁ generalizing w with
  | nil =>
    simp only [List.nil_append, chainSteps]
    exact ⟨fun h ↦ ⟨[], w, rfl, rfl, h⟩, by rintro ⟨_, _, rfl, rfl, h⟩; exact h⟩
  | cons x s₁ ih =>
    cases x with
    | terminal a =>
      simp only [List.cons_append, chainSteps, ih]
      constructor
      · rintro ⟨_, rfl, u, v, rfl, hu, hv⟩; exact ⟨a :: u, v, rfl, ⟨u, rfl, hu⟩, hv⟩
      · rintro ⟨_, v, rfl, ⟨u, rfl, hu⟩, hv⟩; exact ⟨u ++ v, rfl, u, v, rfl, hu, hv⟩
    | nonterminal N =>
      rcases N with _ | ⟨p, A, q⟩
      · simpa only [List.cons_append, chainSteps, ih] using
          hcons_split (fun u ↦ u ∈ P.acceptsEmptyStack) (chainSteps P s₁) (chainSteps P s₂) w
      · simpa only [List.cons_append, chainSteps, ih] using
          hcons_split (fun u ↦ P.Steps (p, u, [A]) (q, [], [])) (chainSteps P s₁)
            (chainSteps P s₂) w

private lemma chainSteps_tripleNTList {Q Γ : Type*} (P : PushdownAutomaton α Q Γ)
    (q₀ : Q) (γ : List Γ) (f : Fin γ.length → Q) {w : List α}
    (h : chainSteps P (tripleNTList q₀ γ f) w) :
    P.Steps (q₀, w, γ) (lastState q₀ γ f, [], []) := by
  induction γ generalizing q₀ w with
  | nil =>
    simp only [tripleNTList, List.length_nil, List.ofFn_zero, chainSteps] at h
    subst h; simp only [lastState, List.length_nil, lt_self_iff_false, ↓reduceDIte]
    exact PushdownAutomaton.Steps.refl _
  | cons B γ' ih =>
    rw [tripleNTList_cons] at h; rcases h with ⟨u, v, rfl, hu, hv⟩
    rw [lastState_cons]
    simpa using ((hu.append_input (v := v)).append_stack (t := γ')).trans
      (ih (f ⟨0, by simp⟩) (fun i ↦ f i.succ) hv)

/-- Over a finite alphabet `α`, every PDA-recognizable language is context-free. -/
theorem Language.IsPDARecognizable.isContextFree [Finite α] {L : Language α}
    (hL : L.IsPDARecognizable) : L.IsContextFree := by
  classical
  have := Fintype.ofFinite α
  rw [Language.isPDARecognizable_iff_acceptsEmptyStack] at hL
  rcases hL with ⟨Q, Γ, _, _, P, hfin, rfl⟩
  -- Step 1: Build the triple-nonterminal CFG over `Option (Q × Γ × Q)`.
  let NT := Option (Q × Γ × Q)
  let termPref (a : Option α) : List (Symbol α NT) :=
    match a with | none => [] | some c => [.terminal c]
  let startRules : Finset (ContextFreeRule α NT) :=
    Finset.univ.image fun q : Q ↦ ⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩
  let stepRules : Finset (ContextFreeRule α NT) :=
    (Finset.univ : Finset (Q × Option α × Γ)).biUnion fun ⟨p, a, A⟩ ↦
      (hfin p a A).toFinset.biUnion fun ⟨q₀, γ⟩ ↦
        (Finset.univ : Finset (Fin γ.length → Q)).image fun f ↦
          ⟨some (p, A, lastState q₀ γ f), termPref a ++ tripleNTList q₀ γ f⟩
  let g : ContextFreeGrammar α := ⟨NT, none, startRules ∪ stepRules⟩
  have hmem_step : ∀ {p : Q} {a : Option α} {A : Γ} {q₀ : Q} {γ : List Γ},
      (q₀, γ) ∈ P.step p a A → ∀ f : Fin γ.length → Q,
      (⟨some (p, A, lastState q₀ γ f), termPref a ++ tripleNTList q₀ γ f⟩ :
        ContextFreeRule α NT) ∈ g.rules := fun {p a A q₀ γ} ht f ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p, a, A), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨(q₀, γ), (hfin p a A).mem_toFinset.mpr ht,
        Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩⟩⟩)
  -- Step 2: Soundness (`g.language ≤ P.acceptsEmptyStack`) via `chainSteps`.
  have hfwd_rule : ∀ r ∈ g.rules, ∀ w : List α,
      chainSteps P r.output w → chainSteps P [.nonterminal r.input] w := by
    intro r hr w hw
    rcases Finset.mem_union.mp hr with hs | hs
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
      rcases hw with ⟨u, v, rfl, hu, hv⟩; cases hv
      exact ⟨u, [], by simp, ⟨q, hu⟩, rfl⟩
    · obtain ⟨⟨p, a, A⟩, _, h1⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨⟨q₀, γ⟩, h2, h3⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h3
      have ht := (hfin p a A).mem_toFinset.mp h2
      cases a with
      | none =>
        exact ⟨w, [], by simp, (PushdownAutomaton.Step.eps ht).head
          (by simpa using chainSteps_tripleNTList P q₀ γ f hw), rfl⟩
      | some c =>
        rcases hw with ⟨w', rfl, hw'⟩
        exact ⟨c :: w', [], by simp, (PushdownAutomaton.Step.read ht).head
          (by simpa using chainSteps_tripleNTList P q₀ γ f hw'), rfl⟩
  have hfwd_der : ∀ {u v : List (Symbol α NT)}, g.Derives u v →
      ∀ w : List α, chainSteps P v w → chainSteps P u w := by
    intro u v h w hw; change Relation.ReflTransGen _ _ _ at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact hw
    | head hprod _ ih =>
      rcases hprod with ⟨r, hr, hrw⟩; obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      rw [List.append_assoc, chainSteps_append_iff] at ih
      obtain ⟨w₁, w₂₃, rfl, hw₁, hw₂₃⟩ := ih
      rw [chainSteps_append_iff] at hw₂₃
      obtain ⟨w₂, w₃, rfl, hw₂, hw₃⟩ := hw₂₃
      rw [List.append_assoc, chainSteps_append_iff]
      exact ⟨w₁, w₂ ++ w₃, rfl, hw₁, (chainSteps_append_iff P).mpr
        ⟨w₂, w₃, rfl, hfwd_rule r hr w₂ hw₂, hw₃⟩⟩
  -- Step 3: Completeness (`P.acceptsEmptyStack ≤ g.language`) by strong induction on run length.
  have hback : ∀ (n : ℕ) (p q : Q) (A : Γ) (w : List α),
      PushdownAutomaton.StepsN P n (p, w, [A]) (q, [], []) →
      g.Derives [.nonterminal (some (p, A, q))] (w.map Symbol.terminal) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p q A w hst
      cases hst with
      | @succ m _ _ _ hstep hrest =>
        have hmulti : ∀ (γ : List Γ) (q₀ : Q) (u : List α) (k : ℕ), k ≤ m →
            PushdownAutomaton.StepsN P k (q₀, u, γ) (q, [], []) →
            ∃ f : Fin γ.length → Q, lastState q₀ γ f = q ∧
              g.Derives (tripleNTList q₀ γ f) (u.map Symbol.terminal) := by
          intro γ
          induction γ with
          | nil =>
            intro q₀ u k _ hrun
            cases hrun with
            | zero => exact ⟨Fin.elim0, by simp [lastState], ContextFreeGrammar.Derives.refl _⟩
            | succ hs _ => exact (PushdownAutomaton.not_step_nil_stack hs).elim
          | cons B γ' ihγ =>
            intro q₀ u k hk hrun
            obtain ⟨r, u₂, n₁, n₂, hsum, h₁, h₂⟩ :=
              PushdownAutomaton.stepsN_split_stack_append (s₁ := [B]) (s₂ := γ') hrun
            obtain ⟨u₁, rfl, hu₁⟩ := PushdownAutomaton.stepsN_exists_split_input h₁
            have hd₁ := ih n₁ (by omega) q₀ r B u₁ hu₁
            obtain ⟨f', hlast', hd₂⟩ := ihγ r u₂ n₂ (by omega) h₂
            let f : Fin (B :: γ').length → Q := Fin.cases r f'
            refine ⟨f, ?_, ?_⟩
            · rw [lastState_cons]; simpa [f] using hlast'
            · rw [tripleNTList_cons]
              simpa [f, List.map_append] using
                (hd₁.append_right (tripleNTList r γ' f')).trans
                  (hd₂.append_left (u₁.map Symbol.terminal))
        cases hstep with
        | @eps _ q₀ _ _ γ _ ht =>
          obtain ⟨f, hlast, hder⟩ := hmulti γ q₀ w m le_rfl (by simpa using hrest)
          subst hlast
          have hp : g.Produces [.nonterminal (some (p, A, lastState q₀ γ f))]
              (termPref none ++ tripleNTList q₀ γ f) :=
            ⟨_, hmem_step ht f, ContextFreeRule.Rewrites.input_output⟩
          exact hp.trans_derives (by simpa [termPref] using hder)
        | @read _ q₀ c w' _ γ _ ht =>
          obtain ⟨f, hlast, hder⟩ := hmulti γ q₀ w' m le_rfl (by simpa using hrest)
          subst hlast
          have hp : g.Produces [.nonterminal (some (p, A, lastState q₀ γ f))]
              (termPref (some c) ++ tripleNTList q₀ γ f) :=
            ⟨_, hmem_step ht f, ContextFreeRule.Rewrites.input_output⟩
          exact hp.trans_derives (by simpa [termPref] using hder.append_left [Symbol.terminal c])
  -- Step 4: Combine both inclusions.
  refine ⟨g, ?_⟩
  ext w
  have hct : ∀ u : List α, chainSteps P (u.map Symbol.terminal) u := by
    intro u; induction u with | nil => rfl | cons _ _ ih => exact ⟨_, rfl, ih⟩
  simp only [ContextFreeGrammar.mem_language_iff, PushdownAutomaton.mem_acceptsEmptyStack_iff]
  constructor
  · intro hder
    rcases hfwd_der hder w (hct w) with ⟨u, v, rfl, hu, hv⟩
    cases hv; simpa using hu
  · rintro ⟨q, hst⟩
    obtain ⟨n, hn⟩ := PushdownAutomaton.steps_iff_exists_stepsN.mp hst
    have hprod : g.Produces [.nonterminal none]
        [.nonterminal (some (P.start, P.initStack, q))] :=
      ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩),
        ContextFreeRule.Rewrites.input_output⟩
    exact hprod.trans_derives (hback n P.start q P.initStack w hn)

/-- Over a finite alphabet `α`, a language is PDA-recognizable if and only if it is
context-free. -/
theorem Language.isPDARecognizable_iff_isContextFree [Finite α] (L : Language α) :
    L.IsPDARecognizable ↔ L.IsContextFree :=
  ⟨Language.IsPDARecognizable.isContextFree, Language.IsContextFree.isPDARecognizable⟩

end Equivalence

end
