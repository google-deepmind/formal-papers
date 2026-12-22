module

public import PaperLib.Computability.Automata.Diagnosability.Encoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Reduction from DFA Intersection Emptiness to Co-Diagnosability

This module constructs the canonical deterministic, deadlock-free, and divergence-free reduction
`FinDFAFamily.toCoDiagInstance` from finite-alphabet complete DFA intersection emptiness
(`FinDFAFamily.IsIntersectionEmpty`) to decentralized co-diagnosability
(`deadlockDivergenceFreeCoDiagnosableLanguage` and `coDiagnosableLanguage`).

## Main declarations

- **Structured co-diagnosability automaton**: `Diagnosability.CoDiagEvent`,
  `Diagnosability.CoDiagState`, `Diagnosability.coDiagLFSA`, `Diagnosability.coDiagObs`,
  `Diagnosability.coDiagLFSA_isDeterministic`, `Diagnosability.coDiagLFSA_isDeadlockFree`,
  `Diagnosability.coDiagLFSA_isDivergenceFree_agent`,
  `Diagnosability.coDiagLFSA_isDivergenceFree_global`,
  `Diagnosability.coDiagLFSA_isCoDiagnosable_iff`.
- **Finite `Fin`-indexed reduction and correctness**: `Diagnosability.FinDFAFamily.blockOffset`,
  `Diagnosability.FinDFAFamily.totalStates`, `Diagnosability.coDiagStateEquiv`,
  `Diagnosability.coDiagEventEquiv`, `Diagnosability.coDiagStepNat`,
  `Diagnosability.FinDFAFamily.toCoDiagInstance`,
  `Diagnosability.FinDFAFamily.toCoDiagInstance_toLFSA_eq`,
  `Diagnosability.FinDFAFamily.toCoDiagInstance_isDeterministic`,
  `Diagnosability.FinDFAFamily.toCoDiagInstance_isDeadlockFreeAndDivergenceFree`,
  `Diagnosability.FinDFAFamily.toCoDiagInstance_isDivergenceFree_global`,
  `Diagnosability.FinDFAFamily.toCoDiagInstance_mem_coDiagnosableLanguage_iff`,
- `Diagnosability.FinDFAFamily.toCoDiagInstance_mem_deadlockDivergenceFreeCoDiagnosableLanguage_iff`
- **Polynomial-time reduction builder**:
  `Diagnosability.computableInPolyTime_encode_toCoDiagInstance`.
-/

@[expose] public section

namespace Diagnosability

open Computability

/-! ### Reduction from DFA Intersection Emptiness to Co-Diagnosability -/

section Reduction

/-- Events of the co-diagnosability automaton constructed from a `FinDFAFamily`. -/
inductive CoDiagEvent (m nSym : ℕ) where
  | fault
  | dollar
  | hash
  | sym (a : Fin nSym)
  | branch (i : Fin m)
deriving DecidableEq

/-- States of the co-diagnosability automaton constructed from a `FinDFAFamily`. -/
inductive CoDiagState (F : FinDFAFamily) where
  | qInit
  | pPre
  | pPost
  | branchQ (i : Fin F.numAutomata) (q : Fin (F.stateCount i))
  | branchAcc (i : Fin F.numAutomata)
deriving DecidableEq

/-- Structured LFSA associated with a `FinDFAFamily`: a pre-fault branch `$ · Σ* · fault · #*`
and `m` normal branches `branch(i) · Σ* · #*` (entering `#*` iff `A_i` accepts the `Σ*` word). -/
def coDiagLFSA (F : FinDFAFamily) :
    LFSA (CoDiagEvent F.numAutomata (F.nSymPred + 1)) (CoDiagState F) where
  init := .qInit
  step x e :=
    match x, e with
    | .qInit, .dollar => {.pPre}
    | .qInit, .branch i => {.branchQ i (F.init i)}
    | .pPre, .sym _ => {.pPre}
    | .pPre, .fault => {.pPost}
    | .pPost, .hash => {.pPost}
    | .branchQ i q, .sym a => {.branchQ i (F.step i q a)}
    | .branchQ i q, .hash => if F.accept i q then {.branchAcc i} else ∅
    | .branchAcc i, .hash => {.branchAcc i}
    | _, _ => ∅

/-- Partial observation map of agent `i` in `coDiagLFSA F`: `fault`, `dollar`, and `branch i`
are unobservable, while `hash`, `sym a`, and `branch j` (`j ≠ i`) are observable. -/
def coDiagObs (m nSym : ℕ) (i : Fin m) : CoDiagEvent m nSym → Option (CoDiagEvent m nSym)
  | .fault => none
  | .dollar => none
  | .branch j => if j = i then none else some (.branch j)
  | .hash => some .hash
  | .sym a => some (.sym a)

private def coDiagStateRank (F : FinDFAFamily) : CoDiagState F → ℕ
  | .qInit => 2
  | .pPre => 1
  | .pPost => 0
  | .branchQ _ _ => 0
  | .branchAcc _ => 0

lemma coDiagLFSA_isDeterministic (F : FinDFAFamily) : (coDiagLFSA F).IsDeterministic := by
  intro x e y₁ hy₁ y₂ hy₂
  cases x <;> cases e <;> simp only [coDiagLFSA, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    at hy₁ hy₂
  all_goals try (subst hy₁; subst hy₂; rfl)
  split_ifs at hy₁ hy₂
  · simp only [Set.mem_singleton_iff] at hy₁ hy₂; subst hy₁; subst hy₂; rfl
  · simp at hy₁

lemma coDiagLFSA_isDeadlockFree (F : FinDFAFamily) : (coDiagLFSA F).IsDeadlockFree := by
  rw [LFSA.isDeadlockFree_iff]
  intro _ x _
  cases x with
  | qInit => exact ⟨.dollar, .pPre, by simp [coDiagLFSA]⟩
  | pPre => exact ⟨.fault, .pPost, by simp [coDiagLFSA]⟩
  | pPost => exact ⟨.hash, .pPost, by simp [coDiagLFSA]⟩
  | branchQ i q => exact ⟨.sym ⟨0, Nat.succ_pos _⟩, .branchQ i (F.step i q ⟨0, Nat.succ_pos _⟩),
      by simp [coDiagLFSA]⟩
  | branchAcc i => exact ⟨.hash, .branchAcc i, by simp [coDiagLFSA]⟩

private lemma coDiagStateRank_lt_of_unobs (F : FinDFAFamily) {x y : CoDiagState F}
    {e : CoDiagEvent F.numAutomata (F.nSymPred + 1)}
    (hstep : y ∈ (coDiagLFSA F).step x e)
    (hunobs : e = .fault ∨ e = .dollar ∨ ∃ j, e = .branch j) :
    coDiagStateRank F y < coDiagStateRank F x := by
  rcases hunobs with rfl | rfl | ⟨j, rfl⟩ <;> cases x <;>
    simp only [coDiagLFSA, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hstep
  all_goals (subst hstep; simp [coDiagStateRank])

lemma coDiagLFSA_isDivergenceFree_agent (F : FinDFAFamily) (i : Fin F.numAutomata) :
    (coDiagLFSA F).IsDivergenceFree {e | coDiagObs F.numAutomata (F.nSymPred + 1) i e = none} := by
  have hdec : ∀ (x y : CoDiagState F) (u : List (CoDiagEvent F.numAutomata (F.nSymPred + 1))),
      u ≠ [] → (∀ e ∈ u, coDiagObs F.numAutomata (F.nSymPred + 1) i e = none) →
      y ∈ (coDiagLFSA F).toNFA.evalFrom {x} u → coDiagStateRank F y < coDiagStateRank F x := by
    intro x y u hu hunobs hy
    induction u using List.reverseRecOn generalizing y with
    | nil => exact absurd rfl hu
    | append_singleton u' e ih =>
      rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet, LFSA.toNFA_step] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have he : coDiagObs F.numAutomata (F.nSymPred + 1) i e = none := hunobs e (by simp)
      have hun : e = .fault ∨ e = .dollar ∨ ∃ j, e = .branch j := by
        cases e with
        | fault => exact Or.inl rfl
        | dollar => exact Or.inr (Or.inl rfl)
        | branch j => exact Or.inr (Or.inr ⟨j, rfl⟩)
        | hash => simp [coDiagObs] at he
        | sym _ => simp [coDiagObs] at he
      have hlt := coDiagStateRank_lt_of_unobs F hzy hun
      by_cases hu' : u' = []
      · subst hu'
        simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hz
        rwa [hz] at hlt
      · exact Nat.lt_trans hlt (ih z hu' (fun a ha ↦ hunobs a (by simp [ha])) hz)
  intro x _ u hu hunobs hx_loop
  exact Nat.lt_irrefl _ (hdec x x u hu hunobs hx_loop)

lemma coDiagLFSA_isDivergenceFree_global (F : FinDFAFamily) (hpos : 0 < F.numAutomata) :
    (coDiagLFSA F).IsDivergenceFree
      {e | ∀ i : Fin F.numAutomata, coDiagObs F.numAutomata (F.nSymPred + 1) i e = none} := by
  have hdec : ∀ (x y : CoDiagState F) (u : List (CoDiagEvent F.numAutomata (F.nSymPred + 1))),
      u ≠ [] →
      (∀ e ∈ u, ∀ i : Fin F.numAutomata, coDiagObs F.numAutomata (F.nSymPred + 1) i e = none) →
      y ∈ (coDiagLFSA F).toNFA.evalFrom {x} u → coDiagStateRank F y < coDiagStateRank F x := by
    intro x y u hu hunobs hy
    induction u using List.reverseRecOn generalizing y with
    | nil => exact absurd rfl hu
    | append_singleton u' e ih =>
      rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet, LFSA.toNFA_step] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have he := hunobs e (by simp)
      have hun : e = .fault ∨ e = .dollar ∨ ∃ j, e = .branch j := by
        cases e with
        | fault => exact Or.inl rfl
        | dollar => exact Or.inr (Or.inl rfl)
        | branch j => exact Or.inr (Or.inr ⟨j, rfl⟩)
        | hash =>
          have h0 := he ⟨0, hpos⟩
          simp [coDiagObs] at h0
        | sym _ =>
          have h0 := he ⟨0, hpos⟩
          simp [coDiagObs] at h0
      have hlt := coDiagStateRank_lt_of_unobs F hzy hun
      by_cases hu' : u' = []
      · subst hu'
        simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hz
        rwa [hz] at hlt
      · exact Nat.lt_trans hlt (ih z hu' (fun a ha ↦ hunobs a (by simp [ha])) hz)
  intro x _ u hu hunobs hx_loop
  exact Nat.lt_irrefl _ (hdec x x u hu hunobs hx_loop)

private def symWord {m nSym : ℕ} (w : List (Fin nSym)) : List (CoDiagEvent m nSym) :=
  w.map .sym

@[simp]
private lemma symWord_nil {m nSym : ℕ} :
    symWord ([] : List (Fin nSym)) = ([] : List (CoDiagEvent m nSym)) :=
  rfl

@[simp]
private lemma symWord_append {m nSym : ℕ} (w₁ w₂ : List (Fin nSym)) :
    symWord (w₁ ++ w₂) = (symWord w₁ : List (CoDiagEvent m nSym)) ++ symWord w₂ :=
  List.map_append

private lemma append_singleton_inj {α : Type*} {xs ys : List α} {a b : α}
    (h : xs ++ [a] = ys ++ [b]) : xs = ys ∧ a = b := by
  have hlen : xs.length = ys.length := by
    have := congrArg List.length h; simp at this; omega
  have h' := List.append_inj h hlen
  exact ⟨h'.1, (List.cons.inj h'.2).1⟩

private lemma coDiagLFSA_eval_iff (F : FinDFAFamily)
    (τ : List (CoDiagEvent F.numAutomata (F.nSymPred + 1))) (x : CoDiagState F) :
    x ∈ (coDiagLFSA F).toNFA.eval τ ↔
      (x = .qInit ∧ τ = []) ∨
      (x = .pPre ∧ ∃ u, τ = .dollar :: symWord u) ∨
      (x = .pPost ∧ ∃ u k, τ = .dollar :: symWord u ++ [.fault] ++ List.replicate k .hash) ∨
      (∃ i u, x = .branchQ i (F.run i (F.init i) u) ∧ τ = .branch i :: symWord u) ∨
      (∃ i u k, F.Accepts i u ∧ x = .branchAcc i ∧
        τ = .branch i :: symWord u ++ List.replicate (k + 1) .hash) := by
  induction τ using List.reverseRecOn generalizing x with
  | nil => simp [coDiagLFSA]
  | append_singleton τ e ih =>
    rw [NFA.eval_append_singleton, NFA.mem_stepSet, LFSA.toNFA_step]
    constructor
    · rintro ⟨z, hz, hzy⟩
      rcases (ih z).mp hz with ⟨rfl, rfl⟩ | ⟨rfl, u, rfl⟩ | ⟨rfl, u, k, rfl⟩ |
          ⟨i, u, rfl, rfl⟩ | ⟨i, u, k, hacc, rfl, rfl⟩
      · cases e <;> simp only [coDiagLFSA, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hzy
        · subst hzy; exact Or.inr (Or.inl ⟨rfl, [], rfl⟩)
        · subst hzy; rename_i i
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, [], rfl, rfl⟩)))
      · cases e <;> simp only [coDiagLFSA, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hzy
        · subst hzy; exact Or.inr (Or.inr (Or.inl ⟨rfl, u, 0, by simp⟩))
        · subst hzy; rename_i a
          exact Or.inr (Or.inl ⟨rfl, u ++ [a], by simp [symWord]⟩)
      · cases e <;> simp only [coDiagLFSA, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hzy
        subst hzy
        exact Or.inr (Or.inr (Or.inl ⟨rfl, u, k + 1, by
          simp [List.replicate_succ', List.append_assoc]⟩))
      · cases e <;> simp only [coDiagLFSA, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hzy
        · split_ifs at hzy with hacc
          · simp only [Set.mem_singleton_iff] at hzy; subst hzy
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨i, u, 0, (F.accepts_iff i u).mpr hacc, rfl, by simp⟩)))
          · cases hzy
        · subst hzy; rename_i a
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, u ++ [a], by simp, by simp [symWord]⟩)))
      · cases e <;> simp only [coDiagLFSA, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hzy
        subst hzy
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, u, k + 1, hacc, rfl, by
          simp [List.replicate_succ', List.append_assoc]⟩)))
    · rintro (⟨rfl, h⟩ | ⟨rfl, u, h⟩ | ⟨rfl, u, k, h⟩ | ⟨i, u, rfl, h⟩ |
        ⟨i, u, k, hacc, rfl, h⟩)
      · cases τ <;> simp at h
      · cases u using List.reverseRecOn with
        | nil =>
          simp only [symWord_nil] at h
          have heq : τ = [] ∧ e = .dollar := by
            cases τ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq, and_true] at h
              exact ⟨rfl, h⟩
            | cons _ _ => simp at h
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨.qInit, (ih .qInit).mpr (Or.inl ⟨rfl, rfl⟩), by simp [coDiagLFSA]⟩
        | append_singleton u a =>
          have h' : τ ++ [e] = (.dollar :: symWord u) ++ [.sym a] := by
            simpa [symWord, List.append_assoc] using h
          obtain ⟨rfl, rfl⟩ := append_singleton_inj h'
          exact ⟨.pPre, (ih .pPre).mpr (Or.inr (Or.inl ⟨rfl, u, rfl⟩)), by simp [coDiagLFSA]⟩
      · cases k with
        | zero =>
          simp only [List.replicate_zero, List.append_nil] at h
          have h' : τ ++ [e] = (.dollar :: symWord u) ++ [.fault] := by
            simpa [List.append_assoc] using h
          obtain ⟨rfl, rfl⟩ := append_singleton_inj h'
          exact ⟨.pPre, (ih .pPre).mpr (Or.inr (Or.inl ⟨rfl, u, rfl⟩)), by simp [coDiagLFSA]⟩
        | succ k =>
          have h' : τ ++ [e] = (.dollar :: symWord u ++ [.fault] ++ List.replicate k .hash) ++
              [.hash] := by
            simpa [List.replicate_succ', List.append_assoc] using h
          obtain ⟨rfl, rfl⟩ := append_singleton_inj h'
          exact ⟨.pPost, (ih .pPost).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, u, k, rfl⟩))),
            by simp [coDiagLFSA]⟩
      · cases u using List.reverseRecOn with
        | nil =>
          simp only [symWord_nil] at h
          have heq : τ = [] ∧ e = .branch i := by
            cases τ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq, and_true] at h
              exact ⟨rfl, h⟩
            | cons _ _ => simp at h
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨.qInit, (ih .qInit).mpr (Or.inl ⟨rfl, rfl⟩), by simp [coDiagLFSA]⟩
        | append_singleton u a =>
          have h' : τ ++ [e] = (.branch i :: symWord u) ++ [.sym a] := by
            simpa [symWord, List.append_assoc] using h
          obtain ⟨rfl, rfl⟩ := append_singleton_inj h'
          refine ⟨.branchQ i (F.run i (F.init i) u),
            (ih _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, u, rfl, rfl⟩)))), ?_⟩
          simp [coDiagLFSA]
      · cases k with
        | zero =>
          have h' : τ ++ [e] = (.branch i :: symWord u) ++ [.hash] := by
            simpa [List.append_assoc] using h
          obtain ⟨rfl, rfl⟩ := append_singleton_inj h'
          refine ⟨.branchQ i (F.run i (F.init i) u),
            (ih _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, u, rfl, rfl⟩)))), ?_⟩
          simp [coDiagLFSA, (F.accepts_iff i u).mp hacc]
        | succ k =>
          have h' : τ ++ [e] =
              (.branch i :: symWord u ++ List.replicate (k + 1) .hash) ++ [.hash] := by
            simpa [List.replicate_succ', List.append_assoc] using h
          obtain ⟨rfl, rfl⟩ := append_singleton_inj h'
          refine ⟨.branchAcc i,
            (ih _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, u, k, hacc, rfl, rfl⟩)))), ?_⟩
          simp [coDiagLFSA]

private lemma not_mem_symWord {m nSym : ℕ} {e : CoDiagEvent m nSym} {u : List (Fin nSym)}
    (h : ∀ a, e ≠ .sym a) : e ∉ (symWord u : List (CoDiagEvent m nSym)) := by
  intro hm
  rcases List.mem_map.mp hm with ⟨a, _, rfl⟩
  exact h a rfl

private lemma obsProj_symWord {m nSym : ℕ} (i : Fin m) (u : List (Fin nSym)) :
    obsProj (coDiagObs m nSym i) (symWord u) = symWord u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change obsProj (coDiagObs m nSym i) (.sym a :: symWord u) = .sym a :: symWord u
    rw [obsProj_cons, coDiagObs, ih]

private lemma obsProj_replicate_hash {m nSym : ℕ} (i : Fin m) (k : ℕ) :
    obsProj (coDiagObs m nSym i) (List.replicate k .hash) = List.replicate k .hash := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, obsProj_cons, coDiagObs, ih]

private lemma symWord_append_replicate_hash_inj {m nSym : ℕ} {u₁ u₂ : List (Fin nSym)}
    {k₁ k₂ : ℕ}
    (h : (symWord u₁ : List (CoDiagEvent m nSym)) ++ List.replicate k₁ .hash =
      symWord u₂ ++ List.replicate k₂ .hash) : u₁ = u₂ ∧ k₁ = k₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      simp only [symWord_nil, List.nil_append] at h
      exact ⟨rfl, by simpa using congrArg List.length h⟩
    | cons a u₂ =>
      cases k₁ with
      | zero => simp [symWord] at h
      | succ k₁ => simp [symWord, List.replicate_succ] at h
  | cons a₁ u₁ ih =>
    cases u₂ with
    | nil =>
      cases k₂ with
      | zero => simp [symWord] at h
      | succ k₂ => simp [symWord, List.replicate_succ] at h
    | cons a₂ u₂ =>
      simp only [symWord, List.map_cons, List.cons_append, List.cons.injEq,
        CoDiagEvent.sym.injEq] at h
      obtain ⟨hu, hk⟩ := ih h.2
      exact ⟨congrArg₂ List.cons h.1 hu, hk⟩

/-- `coDiagLFSA F` is co-diagnosable iff the DFA family `F` has empty intersection. -/
theorem coDiagLFSA_isCoDiagnosable_iff (F : FinDFAFamily) :
    IsCoDiagnosable (coDiagLFSA F).language {.fault} (coDiagObs F.numAutomata (F.nSymPred + 1)) ↔
      F.IsIntersectionEmpty := by
  rw [F.isIntersectionEmpty_iff]
  constructor
  · rintro ⟨n, hn⟩ u
    by_contra hall
    push Not at hall
    let s : List (CoDiagEvent F.numAutomata (F.nSymPred + 1)) := .dollar :: symWord u ++ [.fault]
    let t : List (CoDiagEvent F.numAutomata (F.nSymPred + 1)) := List.replicate n .hash
    have hsL : s ∈ (coDiagLFSA F).language := by
      rw [LFSA.mem_language_iff_exists_eval]
      exact ⟨.pPost, (coDiagLFSA_eval_iff F s .pPost).mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, u, 0, by simp [s]⟩)))⟩
    have hs_end : EndsInFault {.fault} s := ⟨.dollar :: symWord u, .fault, rfl, by simp [s]⟩
    have hstL : s ++ t ∈ (coDiagLFSA F).language := by
      rw [LFSA.mem_language_iff_exists_eval]
      exact ⟨.pPost, (coDiagLFSA_eval_iff F (s ++ t) .pPost).mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, u, n, by simp [s, t, List.append_assoc]⟩)))⟩
    obtain ⟨i, hi⟩ := hn s hsL hs_end t hstL (by simp [t])
    let ω : List (CoDiagEvent F.numAutomata (F.nSymPred + 1)) :=
      .branch i :: symWord u ++ List.replicate n .hash
    have hωL : ω ∈ (coDiagLFSA F).language := by
      rw [LFSA.mem_language_iff_exists_eval]
      cases n with
      | zero =>
        exact ⟨.branchQ i (F.run i (F.init i) u), (coDiagLFSA_eval_iff F ω _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, u, rfl, by simp [ω]⟩))))⟩
      | succ k =>
        exact ⟨.branchAcc i, (coDiagLFSA_eval_iff F ω _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, u, k, hall i, rfl, rfl⟩))))⟩
    have hobs : obsProj (coDiagObs F.numAutomata (F.nSymPred + 1) i) ω =
        obsProj (coDiagObs F.numAutomata (F.nSymPred + 1) i) (s ++ t) := by
      simp [ω, s, t, obsProj_append, obsProj_cons, coDiagObs, obsProj_symWord,
        obsProj_replicate_hash, List.append_assoc]
    have hfault := hi ω hωL hobs
    obtain ⟨e, heω, hef⟩ := hfault
    rw [Set.mem_singleton_iff] at hef
    subst hef
    simp only [ω, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate] at heω
    rcases heω with h | h | ⟨_, h⟩
    · cases h
    · exact not_mem_symWord (fun a h' ↦ by cases h') h
    · cases h
  · intro hemp
    refine ⟨1, fun s hsL hs_end t hstL ht ↦ ?_⟩
    obtain ⟨s₀, ef, hef, rfl⟩ := hs_end
    rw [Set.mem_singleton_iff] at hef
    subst hef
    rw [LFSA.mem_language_iff_exists_eval] at hsL
    obtain ⟨xs, hxs⟩ := hsL
    have hu_eq : ∃ u, s₀ = .dollar :: symWord u := by
      rcases (coDiagLFSA_eval_iff F (s₀ ++ [.fault]) xs).mp hxs with
        ⟨_, h⟩ | ⟨_, u, h⟩ | ⟨_, u, k, h⟩ | ⟨i, u, _, h⟩ | ⟨i, u, k, _, _, h⟩
      · cases s₀ <;> simp at h
      · have hlast := congrArg List.getLast? h
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
          at hlast
        cases u using List.reverseRecOn with
        | nil => simp [symWord] at hlast
        | append_singleton u a =>
          simp only [symWord, List.map_append, List.map_singleton] at hlast
          rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton] at hlast
          cases hlast
      · cases k with
        | zero =>
          simp only [List.replicate_zero, List.append_nil] at h
          exact ⟨u, (append_singleton_inj h).1⟩
        | succ k =>
          have hlast := congrArg List.getLast? h
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            List.replicate_succ', ← List.append_assoc,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
            at hlast
          cases hlast
      · have hlast := congrArg List.getLast? h
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
          at hlast
        cases u using List.reverseRecOn with
        | nil => simp [symWord] at hlast
        | append_singleton u a =>
          simp only [symWord, List.map_append, List.map_singleton] at hlast
          rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton] at hlast
          cases hlast
      · have hlast := congrArg List.getLast? h
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          List.replicate_succ', ← List.append_assoc,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
          at hlast
        cases hlast
    obtain ⟨u, rfl⟩ := hu_eq
    rw [LFSA.mem_language_iff_exists_eval] at hstL
    obtain ⟨xst, hxst⟩ := hstL
    have ht_eq : ∃ k, t = List.replicate (k + 1) .hash := by
      rcases (coDiagLFSA_eval_iff F ((.dollar :: symWord u ++ [.fault]) ++ t) xst).mp hxst with
        ⟨_, h⟩ | ⟨_, u', h⟩ | ⟨_, u', k, h⟩ | ⟨i, u', _, h⟩ | ⟨i, u', k, _, _, h⟩
      · simp at h
      · have hmem : CoDiagEvent.fault ∈
            (.dollar :: symWord u' : List (CoDiagEvent F.numAutomata (F.nSymPred + 1))) := by
          rw [← h]; simp
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · exact absurd h2 (not_mem_symWord (fun a h' ↦ by cases h'))
      · have hu_pref : (symWord u : List (CoDiagEvent F.numAutomata (F.nSymPred + 1))) ++
            ([.fault] ++ t) = symWord u' ++ ([.fault] ++ List.replicate k .hash) := by
          simpa [List.append_assoc] using h
        have ht_rest : ∀ (w₁ w₂ : List (Fin (F.nSymPred + 1))) (r₁ r₂),
            (symWord w₁ : List (CoDiagEvent F.numAutomata (F.nSymPred + 1))) ++ (.fault :: r₁) =
              symWord w₂ ++ (.fault :: r₂) → r₁ = r₂ := by
          intro w₁; induction w₁ with
          | nil =>
            intro w₂ r₁ r₂ hw
            cases w₂ with
            | nil => simpa using hw
            | cons _ _ => simp [symWord] at hw
          | cons a₁ w₁ ih =>
            intro w₂ r₁ r₂ hw
            cases w₂ with
            | nil => simp [symWord] at hw
            | cons a₂ w₂ =>
              simp only [symWord, List.map_cons, List.cons_append, List.cons.injEq] at hw
              exact ih w₂ r₁ r₂ hw.2
        have htr := ht_rest u u' t (List.replicate k .hash)
          (by simpa [List.append_assoc] using hu_pref)
        subst htr
        cases k with
        | zero => simp at ht
        | succ k => exact ⟨k, rfl⟩
      · simp at h
      · simp at h
    obtain ⟨k, rfl⟩ := ht_eq
    obtain ⟨i, hi_nacc⟩ := hemp u
    refine ⟨i, fun ω hωL hobs ↦ ?_⟩
    rw [LFSA.mem_language_iff_exists_eval] at hωL
    obtain ⟨xω, hxω⟩ := hωL
    have hobs_rhs :
        obsProj (coDiagObs F.numAutomata (F.nSymPred + 1) i)
          ((.dollar :: symWord u ++ [.fault]) ++ List.replicate (k + 1) .hash) =
        symWord u ++ List.replicate (k + 1) .hash := by
      simp [obsProj_append, obsProj_cons, coDiagObs, obsProj_symWord,
        obsProj_replicate_hash, List.append_assoc]
    rw [hobs_rhs] at hobs
    rcases (coDiagLFSA_eval_iff F ω xω).mp hxω with
      ⟨_, rfl⟩ | ⟨_, u', rfl⟩ | ⟨_, u', r, rfl⟩ | ⟨j, u', _, rfl⟩ |
      ⟨j, u', r, hacc_j, _, rfl⟩
    · simp at hobs
    · have hhash : CoDiagEvent.hash ∈
          obsProj (coDiagObs F.numAutomata (F.nSymPred + 1) i) (.dollar :: symWord u') := by
        rw [hobs]; simp [List.replicate_succ]
      simp only [obsProj_cons, coDiagObs, obsProj_symWord] at hhash
      exact absurd hhash (not_mem_symWord (fun a h' ↦ by cases h'))
    · exact ⟨.fault, by simp, rfl⟩
    · have hhash : CoDiagEvent.hash ∈
          obsProj (coDiagObs F.numAutomata (F.nSymPred + 1) i) (.branch j :: symWord u') := by
        rw [hobs]; simp [List.replicate_succ]
      simp only [obsProj_cons, coDiagObs, obsProj_symWord] at hhash
      split_ifs at hhash with hji
      · exact absurd hhash (not_mem_symWord (fun a h' ↦ by cases h'))
      · simp only [List.mem_cons] at hhash
        rcases hhash with h1 | h2
        · cases h1
        · exact absurd h2 (not_mem_symWord (fun a h' ↦ by cases h'))
    · by_cases hji : j = i
      · subst hji
        simp only [obsProj_append, obsProj_cons, coDiagObs, ↓reduceIte, obsProj_symWord,
          obsProj_replicate_hash] at hobs
        obtain ⟨rfl, _⟩ := symWord_append_replicate_hash_inj hobs
        exact absurd hacc_j hi_nacc
      · have hhead := congrArg List.head? hobs
        simp only [obsProj_append, obsProj_cons, coDiagObs, hji, ↓reduceIte, obsProj_symWord,
          obsProj_replicate_hash, List.cons_append, List.head?_cons] at hhead
        cases u with
        | nil => simp [List.replicate_succ] at hhead
        | cons a u => simp [symWord] at hhead

/-! ### Conversion from `FinDFAFamily` to `FinCoDiagInstance` -/

/-- State offset of automaton `k` inside `FinDFAFamily.toCoDiagInstance F`. -/
def FinDFAFamily.blockOffset (F : FinDFAFamily) (k : ℕ) : ℕ :=
  3 + ((List.range k).map
    (fun j ↦ if hj : j < F.numAutomata then F.stateCount ⟨j, hj⟩ + 1 else 0)).sum

@[simp]
lemma FinDFAFamily.blockOffset_zero (F : FinDFAFamily) : F.blockOffset 0 = 3 := rfl

lemma FinDFAFamily.blockOffset_succ (F : FinDFAFamily) (k : ℕ) :
    F.blockOffset (k + 1) =
      F.blockOffset k + (if hk : k < F.numAutomata then F.stateCount ⟨k, hk⟩ + 1 else 0) := by
  simp only [FinDFAFamily.blockOffset, List.range_succ, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  omega

lemma FinDFAFamily.three_le_blockOffset (F : FinDFAFamily) (k : ℕ) : 3 ≤ F.blockOffset k := by
  simp [FinDFAFamily.blockOffset]

lemma FinDFAFamily.blockOffset_mono (F : FinDFAFamily) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    F.blockOffset k₁ ≤ F.blockOffset k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [FinDFAFamily.blockOffset_succ]; omega

/-- Total number of states in `FinDFAFamily.toCoDiagInstance F`. -/
def FinDFAFamily.totalStates (F : FinDFAFamily) : ℕ :=
  F.blockOffset F.numAutomata

lemma FinDFAFamily.three_le_totalStates (F : FinDFAFamily) : 3 ≤ F.totalStates :=
  F.three_le_blockOffset F.numAutomata

/-- Map a structured `CoDiagState F` into `Fin F.totalStates`. -/
def coDiagStateToFin (F : FinDFAFamily) : CoDiagState F → Fin F.totalStates
  | .qInit => ⟨0, by have := F.three_le_totalStates; omega⟩
  | .pPre => ⟨1, by have := F.three_le_totalStates; omega⟩
  | .pPost => ⟨2, by have := F.three_le_totalStates; omega⟩
  | .branchQ i q => ⟨F.blockOffset i.val + q.val, by
      have h1 : F.blockOffset (i.val + 1) ≤ F.totalStates := F.blockOffset_mono i.isLt
      rw [F.blockOffset_succ, dite_eq_left i.isLt] at h1
      have hfin : (⟨i.val, i.isLt⟩ : Fin F.numAutomata) = i := Fin.ext rfl
      rw [hfin] at h1
      have hq := q.isLt; omega⟩
  | .branchAcc i => ⟨F.blockOffset i.val + F.stateCount i, by
      have h1 : F.blockOffset (i.val + 1) ≤ F.totalStates := F.blockOffset_mono i.isLt
      rw [F.blockOffset_succ, dite_eq_left i.isLt] at h1
      have hfin : (⟨i.val, i.isLt⟩ : Fin F.numAutomata) = i := Fin.ext rfl
      rw [hfin] at h1; omega⟩

/-- Locate the automaton block `(i, d)` containing global state index `x` when
`3 ≤ x < blockOffset k`. -/
def locateBlockAux (F : FinDFAFamily) (x : ℕ) :
    ∀ k : ℕ, k ≤ F.numAutomata → 3 ≤ x → x < F.blockOffset k →
      Σ i : Fin F.numAutomata, {d : ℕ // x = F.blockOffset i.val + d ∧ d < F.stateCount i + 1}
  | 0, _, h3, hx => by
    exfalso; rw [FinDFAFamily.blockOffset_zero] at hx; omega
  | k + 1, hk, h3, hx =>
    if hlt : x < F.blockOffset k then
      locateBlockAux F x k (by omega) h3 hlt
    else
      let idx : Fin F.numAutomata := ⟨k, by omega⟩
      ⟨idx, ⟨x - F.blockOffset k, (Nat.add_sub_of_le (Nat.le_of_not_lt hlt)).symm, by
        have hstep := F.blockOffset_succ k
        rw [dite_eq_left (by omega : k < F.numAutomata)] at hstep
        change F.blockOffset (k + 1) = F.blockOffset k + (F.stateCount idx + 1) at hstep
        have hlt' : F.blockOffset k ≤ x := Nat.le_of_not_lt hlt
        omega⟩⟩

/-- Inverse map from `Fin F.totalStates` to `CoDiagState F`. -/
def coDiagStateOfFin (F : FinDFAFamily) (x : Fin F.totalStates) : CoDiagState F :=
  if hx0 : x.val = 0 then .qInit
  else if hx1 : x.val = 1 then .pPre
  else if hx2 : x.val = 2 then .pPost
  else
    let loc := locateBlockAux F x.val F.numAutomata le_rfl (by omega) x.isLt
    if hd : loc.2.val < F.stateCount loc.1 then .branchQ loc.1 ⟨loc.2.val, hd⟩
    else .branchAcc loc.1

/-- `coDiagStateToFin F` is injective. -/
lemma coDiagStateToFin_injective (F : FinDFAFamily) :
    Function.Injective (coDiagStateToFin F) := by
  intro s₁ s₂ heq
  have hval := congrArg Fin.val heq
  cases s₁ with
  | qInit =>
    cases s₂ with
    | qInit => rfl
    | pPre | pPost => simp [coDiagStateToFin] at hval
    | branchQ i q =>
      have := F.three_le_blockOffset i.val; dsimp [coDiagStateToFin] at hval; omega
    | branchAcc i =>
      have := F.three_le_blockOffset i.val; dsimp [coDiagStateToFin] at hval; omega
  | pPre =>
    cases s₂ with
    | pPre => rfl
    | qInit | pPost => simp [coDiagStateToFin] at hval
    | branchQ i q =>
      have := F.three_le_blockOffset i.val; dsimp [coDiagStateToFin] at hval; omega
    | branchAcc i =>
      have := F.three_le_blockOffset i.val; dsimp [coDiagStateToFin] at hval; omega
  | pPost =>
    cases s₂ with
    | pPost => rfl
    | qInit | pPre => simp [coDiagStateToFin] at hval
    | branchQ i q =>
      have := F.three_le_blockOffset i.val; dsimp [coDiagStateToFin] at hval; omega
    | branchAcc i =>
      have := F.three_le_blockOffset i.val; dsimp [coDiagStateToFin] at hval; omega
  | branchQ i₁ q₁ =>
    cases s₂ with
    | qInit | pPre | pPost =>
      have := F.three_le_blockOffset i₁.val; dsimp [coDiagStateToFin] at hval; omega
    | branchQ i₂ q₂ =>
      dsimp only [coDiagStateToFin] at hval
      rcases lt_trichotomy i₁.val i₂.val with hlt | heqi | hgt
      · have hle : F.blockOffset (i₁.val + 1) ≤ F.blockOffset i₂.val := F.blockOffset_mono hlt
        rw [F.blockOffset_succ, dite_eq_left i₁.isLt] at hle
        have hfin : (⟨i₁.val, i₁.isLt⟩ : Fin F.numAutomata) = i₁ := Fin.ext rfl
        rw [hfin] at hle; have := q₁.isLt; omega
      · have hi : i₁ = i₂ := Fin.ext heqi; subst hi
        have hq : q₁ = q₂ := Fin.ext (by omega); subst hq; rfl
      · have hle : F.blockOffset (i₂.val + 1) ≤ F.blockOffset i₁.val := F.blockOffset_mono hgt
        rw [F.blockOffset_succ, dite_eq_left i₂.isLt] at hle
        have hfin : (⟨i₂.val, i₂.isLt⟩ : Fin F.numAutomata) = i₂ := Fin.ext rfl
        rw [hfin] at hle; have := q₂.isLt; omega
    | branchAcc i₂ =>
      dsimp only [coDiagStateToFin] at hval
      rcases lt_trichotomy i₁.val i₂.val with hlt | heqi | hgt
      · have hle : F.blockOffset (i₁.val + 1) ≤ F.blockOffset i₂.val := F.blockOffset_mono hlt
        rw [F.blockOffset_succ, dite_eq_left i₁.isLt] at hle
        have hfin : (⟨i₁.val, i₁.isLt⟩ : Fin F.numAutomata) = i₁ := Fin.ext rfl
        rw [hfin] at hle; have := q₁.isLt; omega
      · have hi : i₁ = i₂ := Fin.ext heqi; subst hi; have := q₁.isLt; omega
      · have hle : F.blockOffset (i₂.val + 1) ≤ F.blockOffset i₁.val := F.blockOffset_mono hgt
        rw [F.blockOffset_succ, dite_eq_left i₂.isLt] at hle
        have hfin : (⟨i₂.val, i₂.isLt⟩ : Fin F.numAutomata) = i₂ := Fin.ext rfl
        rw [hfin] at hle; omega
  | branchAcc i₁ =>
    cases s₂ with
    | qInit | pPre | pPost =>
      have := F.three_le_blockOffset i₁.val; dsimp [coDiagStateToFin] at hval; omega
    | branchQ i₂ q₂ =>
      dsimp only [coDiagStateToFin] at hval
      rcases lt_trichotomy i₁.val i₂.val with hlt | heqi | hgt
      · have hle : F.blockOffset (i₁.val + 1) ≤ F.blockOffset i₂.val := F.blockOffset_mono hlt
        rw [F.blockOffset_succ, dite_eq_left i₁.isLt] at hle
        have hfin : (⟨i₁.val, i₁.isLt⟩ : Fin F.numAutomata) = i₁ := Fin.ext rfl
        rw [hfin] at hle; omega
      · have hi : i₁ = i₂ := Fin.ext heqi; subst hi; have := q₂.isLt; omega
      · have hle : F.blockOffset (i₂.val + 1) ≤ F.blockOffset i₁.val := F.blockOffset_mono hgt
        rw [F.blockOffset_succ, dite_eq_left i₂.isLt] at hle
        have hfin : (⟨i₂.val, i₂.isLt⟩ : Fin F.numAutomata) = i₂ := Fin.ext rfl
        rw [hfin] at hle; have := q₂.isLt; omega
    | branchAcc i₂ =>
      dsimp only [coDiagStateToFin] at hval
      rcases lt_trichotomy i₁.val i₂.val with hlt | heqi | hgt
      · have hle : F.blockOffset (i₁.val + 1) ≤ F.blockOffset i₂.val := F.blockOffset_mono hlt
        rw [F.blockOffset_succ, dite_eq_left i₁.isLt] at hle
        have hfin : (⟨i₁.val, i₁.isLt⟩ : Fin F.numAutomata) = i₁ := Fin.ext rfl
        rw [hfin] at hle; omega
      · have hi : i₁ = i₂ := Fin.ext heqi; subst hi; rfl
      · have hle : F.blockOffset (i₂.val + 1) ≤ F.blockOffset i₁.val := F.blockOffset_mono hgt
        rw [F.blockOffset_succ, dite_eq_left i₂.isLt] at hle
        have hfin : (⟨i₂.val, i₂.isLt⟩ : Fin F.numAutomata) = i₂ := Fin.ext rfl
        rw [hfin] at hle; omega

/-- `coDiagStateToFin F` is a right inverse to `coDiagStateOfFin F`. -/
lemma coDiagStateToFin_coDiagStateOfFin (F : FinDFAFamily) (x : Fin F.totalStates) :
    coDiagStateToFin F (coDiagStateOfFin F x) = x := by
  dsimp only [coDiagStateOfFin]
  split_ifs with hx0 hx1 hx2 hd
  · exact Fin.ext hx0.symm
  · exact Fin.ext hx1.symm
  · exact Fin.ext hx2.symm
  · exact Fin.ext (locateBlockAux F x.val F.numAutomata le_rfl (by omega) x.isLt).2.property.1.symm
  · set loc := locateBlockAux F x.val F.numAutomata le_rfl (by omega) x.isLt
    have hdeq : loc.2.val = F.stateCount loc.1 := by have := loc.2.property.2; omega
    exact Fin.ext (by simp [coDiagStateToFin, ← hdeq, ← loc.2.property.1])

/-- Equivalence between `CoDiagState F` and `Fin F.totalStates`. -/
def coDiagStateEquiv (F : FinDFAFamily) : CoDiagState F ≃ Fin F.totalStates where
  toFun := coDiagStateToFin F
  invFun := coDiagStateOfFin F
  left_inv _ := coDiagStateToFin_injective F (coDiagStateToFin_coDiagStateOfFin F _)
  right_inv x := coDiagStateToFin_coDiagStateOfFin F x

/-- Equivalence between `CoDiagEvent m nSym` and `Fin (3 + nSym + m)`. -/
def coDiagEventEquiv (m nSym : ℕ) : CoDiagEvent m nSym ≃ Fin (3 + nSym + m) where
  toFun
    | .fault => ⟨0, by omega⟩
    | .dollar => ⟨1, by omega⟩
    | .hash => ⟨2, by omega⟩
    | .sym a => ⟨3 + a.val, by omega⟩
    | .branch i => ⟨3 + nSym + i.val, by omega⟩
  invFun e :=
    if h0 : e.val = 0 then .fault
    else if h1 : e.val = 1 then .dollar
    else if h2 : e.val = 2 then .hash
    else if hs : e.val < 3 + nSym then .sym ⟨e.val - 3, by omega⟩
    else .branch ⟨e.val - (3 + nSym), by omega⟩
  left_inv e := by
    cases e with
    | fault | dollar | hash => simp
    | sym a =>
      have ha := a.isLt
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceDIte]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      simp
    | branch i =>
      have hi := i.isLt
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceDIte]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      simp
  right_inv e := by
    dsimp only
    split_ifs with h0 h1 h2 hs
    · exact Fin.ext h0.symm
    · exact Fin.ext h1.symm
    · exact Fin.ext h2.symm
    · exact Fin.ext (by simp; omega)
    · exact Fin.ext (by simp; omega)

/-- Natural-number transition indicator for `FinDFAFamily.toCoDiagInstance F`. -/
def coDiagStepNat (F : FinDFAFamily) (x e y : ℕ) : Bool :=
  (x == 0 && e == 1 && y == 1) ||
  (x == 1 && decide (3 ≤ e ∧ e < 3 + (F.nSymPred + 1)) && y == 1) ||
  (x == 1 && e == 0 && y == 2) ||
  (x == 2 && e == 2 && y == 2) ||
  (List.range F.numAutomata).any fun i ↦
    if hi : i < F.numAutomata then
      let idx : Fin F.numAutomata := ⟨i, hi⟩
      let off := F.blockOffset i
      let sc := F.stateCount idx
      (e == 3 + (F.nSymPred + 1) + i && x == 0 && y == off + (F.init idx).val) ||
      (if hx : off ≤ x ∧ x < off + sc then
        if he : 3 ≤ e ∧ e < 3 + (F.nSymPred + 1) then
          y == off + (F.step idx ⟨x - off, by omega⟩ ⟨e - 3, by omega⟩).val
        else false
      else false) ||
      (if hx : off ≤ x ∧ x < off + sc then
        e == 2 && F.accept idx ⟨x - off, by omega⟩ && y == off + sc
      else false) ||
      (x == off + sc && e == 2 && y == off + sc)
    else false

/-- Convert a `FinDFAFamily` into a deterministic, deadlock-free, and divergence-free
`FinCoDiagInstance`. -/
@[reducible]
def FinDFAFamily.toCoDiagInstance (F : FinDFAFamily) : FinCoDiagInstance where
  stateCount := F.totalStates
  eventCount := 3 + (F.nSymPred + 1) + F.numAutomata
  numAgents := F.numAutomata
  step x e y := coDiagStepNat F x.val e.val y.val
  init := ⟨0, by have := F.three_le_totalStates; omega⟩
  isFault e := e.val == 0
  isObs i e :=
    decide (2 ≤ e.val ∧ e.val < 3 + (F.nSymPred + 1)) ||
      (decide (3 + (F.nSymPred + 1) ≤ e.val) && decide (e.val - (3 + (F.nSymPred + 1)) ≠ i.val))

private lemma coDiagStepNat_block_in (F : FinDFAFamily) (i j : Fin F.numAutomata)
    (d : ℕ) (hd : d < F.stateCount j + 1) :
    F.blockOffset i.val ≤ F.blockOffset j.val + d ∧
      F.blockOffset j.val + d < F.blockOffset i.val + (F.stateCount i + 1) ↔ i = j := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hle : F.blockOffset (i.val + 1) ≤ F.blockOffset j.val := F.blockOffset_mono hlt
      rw [F.blockOffset_succ, dite_eq_left i.isLt] at hle
      have hfin : (⟨i.val, i.isLt⟩ : Fin F.numAutomata) = i := Fin.ext rfl
      rw [hfin] at hle; omega
    · exact Fin.ext heq
    · have hle : F.blockOffset (j.val + 1) ≤ F.blockOffset i.val := F.blockOffset_mono hgt
      rw [F.blockOffset_succ, dite_eq_left j.isLt] at hle
      have hfin : (⟨j.val, j.isLt⟩ : Fin F.numAutomata) = j := Fin.ext rfl
      rw [hfin] at hle; omega
  · rintro rfl; omega

private lemma coDiagStepNat_block_acc (F : FinDFAFamily) (i j : Fin F.numAutomata)
    (d : ℕ) (hd : d < F.stateCount j + 1) :
    F.blockOffset j.val + d = F.blockOffset i.val + F.stateCount i ↔
      i = j ∧ d = F.stateCount i := by
  constructor
  · intro heq
    have hmem : F.blockOffset i.val ≤ F.blockOffset j.val + d ∧
        F.blockOffset j.val + d < F.blockOffset i.val + (F.stateCount i + 1) := by omega
    obtain rfl := (coDiagStepNat_block_in F i j d hd).mp hmem
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma coDiagStateEquiv_eq_qInit {F : FinDFAFamily} {s : CoDiagState F}
    (h : (coDiagStateEquiv F s).val = 0) : s = .qInit := by
  cases s with
  | qInit => rfl
  | pPre | pPost => simp [coDiagStateEquiv, coDiagStateToFin] at h
  | branchQ i q | branchAcc i =>
    have := F.three_le_blockOffset i.val; dsimp [coDiagStateEquiv, coDiagStateToFin] at h; omega

private lemma coDiagStateEquiv_eq_pPre {F : FinDFAFamily} {s : CoDiagState F}
    (h : (coDiagStateEquiv F s).val = 1) : s = .pPre := by
  cases s with
  | pPre => rfl
  | qInit | pPost => simp [coDiagStateEquiv, coDiagStateToFin] at h
  | branchQ i q | branchAcc i =>
    have := F.three_le_blockOffset i.val; dsimp [coDiagStateEquiv, coDiagStateToFin] at h; omega

private lemma coDiagStateEquiv_eq_pPost {F : FinDFAFamily} {s : CoDiagState F}
    (h : (coDiagStateEquiv F s).val = 2) : s = .pPost := by
  cases s with
  | pPost => rfl
  | qInit | pPre => simp [coDiagStateEquiv, coDiagStateToFin] at h
  | branchQ i q | branchAcc i =>
    have := F.three_le_blockOffset i.val; dsimp [coDiagStateEquiv, coDiagStateToFin] at h; omega

private lemma coDiagStateEquiv_mem_branchQ {F : FinDFAFamily} {s : CoDiagState F} {k : ℕ}
    (hk : k < F.numAutomata)
    (h1 : F.blockOffset k ≤ (coDiagStateEquiv F s).val)
    (h2 : (coDiagStateEquiv F s).val < F.blockOffset k + F.stateCount ⟨k, hk⟩) :
    ∃ q : Fin (F.stateCount ⟨k, hk⟩),
      s = .branchQ ⟨k, hk⟩ q ∧ q.val = (coDiagStateEquiv F s).val - F.blockOffset k := by
  have h3 := F.three_le_blockOffset k
  cases s with
  | qInit | pPre | pPost => dsimp [coDiagStateEquiv, coDiagStateToFin] at h1; omega
  | branchQ j q =>
    dsimp only [coDiagStateEquiv, Equiv.coe_fn_mk, coDiagStateToFin] at h1 h2 ⊢
    let idx : Fin F.numAutomata := ⟨k, hk⟩
    have h1' : F.blockOffset idx.val ≤ F.blockOffset j.val + q.val := h1
    have h2' : F.blockOffset j.val + q.val < F.blockOffset idx.val + (F.stateCount idx + 1) := by
      have : F.blockOffset j.val + q.val < F.blockOffset idx.val + F.stateCount idx := h2
      omega
    obtain rfl := (coDiagStepNat_block_in F idx j q.val (by have := q.isLt; omega)).mp ⟨h1', h2'⟩
    exact ⟨q, rfl, by
      dsimp only [idx, coDiagStateEquiv, Equiv.coe_fn_mk, coDiagStateToFin]
      omega⟩
  | branchAcc j =>
    dsimp only [coDiagStateEquiv, Equiv.coe_fn_mk, coDiagStateToFin] at h1 h2
    let idx : Fin F.numAutomata := ⟨k, hk⟩
    have h1' : F.blockOffset idx.val ≤ F.blockOffset j.val + F.stateCount j := h1
    have h2' : F.blockOffset j.val + F.stateCount j < F.blockOffset idx.val + F.stateCount idx := h2
    have h2'' : F.blockOffset j.val + F.stateCount j < F.blockOffset idx.val + (F.stateCount idx +
      1) :=
      Nat.lt_trans h2' (by omega)
    obtain rfl := (coDiagStepNat_block_in F idx j (F.stateCount j) (Nat.lt_succ_self _)).mp
      ⟨h1', h2''⟩
    omega

private lemma coDiagStateEquiv_eq_branchQ_of_val {F : FinDFAFamily} {s : CoDiagState F} {k : ℕ}
    (hk : k < F.numAutomata) (q : Fin (F.stateCount ⟨k, hk⟩))
    (h : (coDiagStateEquiv F s).val = F.blockOffset k + q.val) :
    s = .branchQ ⟨k, hk⟩ q := by
  have hq := q.isLt
  have h1 : F.blockOffset k ≤ (coDiagStateEquiv F s).val := by rw [h]; omega
  have h2 : (coDiagStateEquiv F s).val < F.blockOffset k + F.stateCount ⟨k, hk⟩ := by rw [h]; omega
  obtain ⟨q', rfl, hq'⟩ := coDiagStateEquiv_mem_branchQ hk h1 h2
  dsimp only [coDiagStateEquiv, Equiv.coe_fn_mk, coDiagStateToFin] at h hq'
  exact congrArg (CoDiagState.branchQ ⟨k, hk⟩) (Fin.ext (by omega))

private lemma coDiagStateEquiv_eq_branchAcc {F : FinDFAFamily} {s : CoDiagState F} {k : ℕ}
    (hk : k < F.numAutomata)
    (h : (coDiagStateEquiv F s).val = F.blockOffset k + F.stateCount ⟨k, hk⟩) :
    s = .branchAcc ⟨k, hk⟩ := by
  have h3 := F.three_le_blockOffset k
  cases s with
  | qInit | pPre | pPost => dsimp [coDiagStateEquiv, coDiagStateToFin] at h; omega
  | branchQ j q =>
    dsimp only [coDiagStateEquiv, Equiv.coe_fn_mk, coDiagStateToFin] at h
    have h' : F.blockOffset j.val + q.val =
        F.blockOffset (⟨k, hk⟩ : Fin F.numAutomata).val + F.stateCount ⟨k, hk⟩ := h
    obtain ⟨hj, _⟩ := (coDiagStepNat_block_acc F ⟨k, hk⟩ j q.val (by have := q.isLt; omega)).mp h'
    subst hj; have := q.isLt; omega
  | branchAcc j =>
    dsimp only [coDiagStateEquiv, Equiv.coe_fn_mk, coDiagStateToFin] at h
    have h' : F.blockOffset j.val + F.stateCount j =
        F.blockOffset (⟨k, hk⟩ : Fin F.numAutomata).val + F.stateCount ⟨k, hk⟩ := h
    obtain ⟨hj, _⟩ := (coDiagStepNat_block_acc F ⟨k, hk⟩ j (F.stateCount j)
      (Nat.lt_succ_self _)).mp h'
    subst hj; rfl

private lemma coDiagEventEquiv_eq_fault {m nSym : ℕ} {e : CoDiagEvent m nSym}
    (h : (coDiagEventEquiv m nSym e).val = 0) : e = .fault := by
  cases e with
  | fault => rfl
  | dollar | hash => simp [coDiagEventEquiv] at h
  | sym a => simp [coDiagEventEquiv] at h
  | branch i => simp [coDiagEventEquiv] at h

private lemma coDiagEventEquiv_eq_dollar {m nSym : ℕ} {e : CoDiagEvent m nSym}
    (h : (coDiagEventEquiv m nSym e).val = 1) : e = .dollar := by
  cases e with
  | dollar => rfl
  | fault | hash => simp [coDiagEventEquiv] at h
  | sym a => simp [coDiagEventEquiv] at h; omega
  | branch i => simp [coDiagEventEquiv] at h; omega

private lemma coDiagEventEquiv_eq_hash {m nSym : ℕ} {e : CoDiagEvent m nSym}
    (h : (coDiagEventEquiv m nSym e).val = 2) : e = .hash := by
  cases e with
  | hash => rfl
  | fault | dollar => simp [coDiagEventEquiv] at h
  | sym a => simp [coDiagEventEquiv] at h; omega
  | branch i => simp [coDiagEventEquiv] at h; omega

private lemma coDiagEventEquiv_mem_sym {m nSym : ℕ} {e : CoDiagEvent m nSym}
    (h1 : 3 ≤ (coDiagEventEquiv m nSym e).val)
    (h2 : (coDiagEventEquiv m nSym e).val < 3 + nSym) :
    ∃ a : Fin nSym, e = .sym a ∧ a.val = (coDiagEventEquiv m nSym e).val - 3 := by
  cases e with
  | fault | dollar | hash => simp [coDiagEventEquiv] at h1
  | sym a => exact ⟨a, rfl, by simp [coDiagEventEquiv]⟩
  | branch i => simp [coDiagEventEquiv] at h2

private lemma coDiagEventEquiv_eq_branch {m nSym : ℕ} {e : CoDiagEvent m nSym} {k : ℕ}
    (hk : k < m) (h : (coDiagEventEquiv m nSym e).val = 3 + nSym + k) :
    e = .branch ⟨k, hk⟩ := by
  cases e with
  | fault | dollar | hash => simp [coDiagEventEquiv] at h; omega
  | sym a => have := a.isLt; simp [coDiagEventEquiv] at h; omega
  | branch i =>
    simp only [coDiagEventEquiv, Equiv.coe_fn_mk] at h
    have hi : i.val = k := by omega
    exact congrArg CoDiagEvent.branch (Fin.ext hi)

private lemma coDiagStepNat_iff (F : FinDFAFamily) (s₁ s₂ : CoDiagState F)
    (e : CoDiagEvent F.numAutomata (F.nSymPred + 1)) :
    coDiagStepNat F (coDiagStateEquiv F s₁).val (coDiagEventEquiv _ _ e).val
      (coDiagStateEquiv F s₂).val = true ↔
      s₂ ∈ (coDiagLFSA F).step s₁ e := by
  constructor
  · intro h
    simp only [coDiagStepNat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.any_eq_true, List.mem_range] at h
    rcases h with (((h | h) | h) | h) | ⟨k, hk, h⟩
    · obtain rfl := coDiagStateEquiv_eq_qInit h.1.1
      obtain rfl := coDiagEventEquiv_eq_dollar h.1.2
      obtain rfl := coDiagStateEquiv_eq_pPre h.2
      simp [coDiagLFSA]
    · obtain rfl := coDiagStateEquiv_eq_pPre h.1.1
      obtain ⟨a, rfl, _⟩ := coDiagEventEquiv_mem_sym h.1.2.1 h.1.2.2
      obtain rfl := coDiagStateEquiv_eq_pPre h.2
      simp [coDiagLFSA]
    · obtain rfl := coDiagStateEquiv_eq_pPre h.1.1
      obtain rfl := coDiagEventEquiv_eq_fault h.1.2
      obtain rfl := coDiagStateEquiv_eq_pPost h.2
      simp [coDiagLFSA]
    · obtain rfl := coDiagStateEquiv_eq_pPost h.1.1
      obtain rfl := coDiagEventEquiv_eq_hash h.1.2
      obtain rfl := coDiagStateEquiv_eq_pPost h.2
      simp [coDiagLFSA]
    · rw [dite_eq_left hk] at h
      simp only [Bool.or_eq_true] at h
      rcases h with ((h1 | h2) | h3) | h4
      · simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain rfl := coDiagEventEquiv_eq_branch hk h1.1.1
        obtain rfl := coDiagStateEquiv_eq_qInit h1.1.2
        obtain rfl := coDiagStateEquiv_eq_branchQ_of_val hk (F.init ⟨k, hk⟩) h1.2
        simp [coDiagLFSA]
      · split_ifs at h2 with hx he
        simp only [beq_iff_eq] at h2
        obtain ⟨q, rfl, hq⟩ := coDiagStateEquiv_mem_branchQ hk hx.1 hx.2
        obtain ⟨a, rfl, ha⟩ := coDiagEventEquiv_mem_sym he.1 he.2
        have hq_idx : (⟨(coDiagStateEquiv F (.branchQ ⟨k, hk⟩ q)).val - F.blockOffset k,
            by rw [← hq]; exact q.isLt⟩ : Fin (F.stateCount ⟨k, hk⟩)) = q :=
          Fin.ext hq.symm
        have ha_idx : (⟨(coDiagEventEquiv F.numAutomata (F.nSymPred + 1) (.sym a)).val - 3,
            by rw [← ha]; exact a.isLt⟩ : Fin (F.nSymPred + 1)) = a :=
          Fin.ext ha.symm
        rw [hq_idx, ha_idx] at h2
        obtain rfl := coDiagStateEquiv_eq_branchQ_of_val hk (F.step ⟨k, hk⟩ q a) h2
        simp [coDiagLFSA]
      · split_ifs at h3 with hx
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        obtain ⟨q, rfl, hq⟩ := coDiagStateEquiv_mem_branchQ hk hx.1 hx.2
        obtain rfl := coDiagEventEquiv_eq_hash h3.1.1
        have hq_idx : (⟨(coDiagStateEquiv F (.branchQ ⟨k, hk⟩ q)).val - F.blockOffset k,
            by rw [← hq]; exact q.isLt⟩ : Fin (F.stateCount ⟨k, hk⟩)) = q :=
          Fin.ext hq.symm
        rw [hq_idx] at h3
        obtain rfl := coDiagStateEquiv_eq_branchAcc hk h3.2
        simp [coDiagLFSA, h3.1.2]
      · simp only [Bool.and_eq_true, beq_iff_eq] at h4
        obtain rfl := coDiagStateEquiv_eq_branchAcc hk h4.1.1
        obtain rfl := coDiagEventEquiv_eq_hash h4.1.2
        obtain rfl := coDiagStateEquiv_eq_branchAcc hk h4.2
        simp [coDiagLFSA]
  · intro hs₂
    cases s₁ <;> cases e <;>
      simp only [coDiagLFSA, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hs₂
    · subst hs₂; simp [coDiagStepNat, coDiagStateEquiv, coDiagStateToFin, coDiagEventEquiv]
    · subst hs₂; rename_i i
      simp only [coDiagStepNat, coDiagStateEquiv, coDiagStateToFin, coDiagEventEquiv,
        Equiv.coe_fn_mk, Bool.or_eq_true, List.any_eq_true, List.mem_range]
      refine Or.inr ⟨i.val, i.isLt, ?_⟩
      rw [dite_eq_left i.isLt]; simp
    · subst hs₂; simp [coDiagStepNat, coDiagStateEquiv, coDiagStateToFin, coDiagEventEquiv]
    · subst hs₂; rename_i a; have ha := a.isLt
      simp [coDiagStepNat, coDiagStateEquiv, coDiagStateToFin, coDiagEventEquiv, ha]
    · subst hs₂; simp [coDiagStepNat, coDiagStateEquiv, coDiagStateToFin, coDiagEventEquiv]
    · rename_i i q
      split_ifs at hs₂ with hacc
      · simp only [Set.mem_singleton_iff] at hs₂; subst hs₂
        simp only [coDiagStepNat, coDiagStateEquiv, coDiagStateToFin, coDiagEventEquiv,
          Equiv.coe_fn_mk, Bool.or_eq_true, List.any_eq_true, List.mem_range]
        refine Or.inr ⟨i.val, i.isLt, ?_⟩
        rw [dite_eq_left i.isLt]
        simp only [Bool.or_eq_true]
        refine Or.inl (Or.inr ?_)
        have hx : F.blockOffset i.val ≤ F.blockOffset i.val + q.val ∧
            F.blockOffset i.val + q.val < F.blockOffset i.val + F.stateCount ⟨i.val, i.isLt⟩ :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q.isLt _⟩
        have hqsub : (⟨F.blockOffset i.val + q.val - F.blockOffset i.val, by omega⟩ :
            Fin (F.stateCount ⟨i.val, i.isLt⟩)) = q :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        by_cases hx' : F.blockOffset i.val ≤ F.blockOffset i.val + q.val ∧
            F.blockOffset i.val + q.val < F.blockOffset i.val + F.stateCount ⟨i.val, i.isLt⟩
        · simp [hx', hacc]
        · exact absurd hx hx'
      · cases hs₂
    · subst hs₂; rename_i i q a
      simp only [coDiagStepNat, coDiagStateEquiv, coDiagStateToFin, coDiagEventEquiv,
        Equiv.coe_fn_mk, Bool.or_eq_true, List.any_eq_true, List.mem_range]
      refine Or.inr ⟨i.val, i.isLt, ?_⟩
      rw [dite_eq_left i.isLt]
      simp only [Bool.or_eq_true]
      refine Or.inl (Or.inl (Or.inr ?_))
      have hx : F.blockOffset i.val ≤ F.blockOffset i.val + q.val ∧
          F.blockOffset i.val + q.val < F.blockOffset i.val + F.stateCount ⟨i.val, i.isLt⟩ :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q.isLt _⟩
      have he : 3 ≤ 3 + a.val ∧ 3 + a.val < 3 + (F.nSymPred + 1) :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.isLt _⟩
      simp [hx.1, hx.2, he.1, he.2]
    · subst hs₂; rename_i i
      simp only [coDiagStepNat, coDiagStateEquiv, coDiagStateToFin, coDiagEventEquiv,
        Equiv.coe_fn_mk, Bool.or_eq_true, List.any_eq_true, List.mem_range]
      refine Or.inr ⟨i.val, i.isLt, ?_⟩
      rw [dite_eq_left i.isLt]; simp

lemma FinDFAFamily.toCoDiagInstance_toLFSA_eq (F : FinDFAFamily) :
    F.toCoDiagInstance.toLFSA =
      (coDiagLFSA F).reindex (coDiagEventEquiv F.numAutomata (F.nSymPred + 1))
        (coDiagStateEquiv F) := by
  refine LFSA.ext ?_ ?_
  · funext x e
    ext y
    simp only [FinCoDiagInstance.toLFSA_step, LFSA.reindex_step, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(coDiagStateEquiv F).symm y, ?_, (coDiagStateEquiv F).apply_symm_apply y⟩
      rw [← coDiagStepNat_iff]
      simpa using h
    · rintro ⟨s₂, hs₂, rfl⟩
      rw [← coDiagStepNat_iff] at hs₂
      simpa using hs₂
  · rfl

private lemma toCoDiagInstance_isObs_eq_false_iff (F : FinDFAFamily) (i : Fin F.numAutomata)
    (s : CoDiagEvent F.numAutomata (F.nSymPred + 1)) :
    F.toCoDiagInstance.isObs i ((coDiagEventEquiv F.numAutomata (F.nSymPred + 1)) s) = false ↔
      coDiagObs F.numAutomata (F.nSymPred + 1) i s = none := by
  cases s with
  | fault =>
    have hlt : ¬ (3 + (F.nSymPred + 1) ≤ 0) := by omega
    simp [coDiagEventEquiv, coDiagObs, hlt]
  | dollar =>
    have hlt : ¬ (3 + (F.nSymPred + 1) ≤ 1) := by omega
    simp [coDiagEventEquiv, coDiagObs, hlt]
  | hash =>
    have hlt : 2 < 3 + (F.nSymPred + 1) := by omega
    simp [coDiagEventEquiv, coDiagObs, hlt]
  | sym a =>
    have ha := a.isLt
    have h2 : 2 ≤ 3 + a.val := by omega
    have h3 : 3 + a.val < 3 + (F.nSymPred + 1) := by omega
    simp [coDiagEventEquiv, coDiagObs, h2, h3]
  | branch j =>
    have hlt : ¬ (3 + (F.nSymPred + 1) + j.val < 3 + (F.nSymPred + 1)) := by omega
    have hle : 3 + (F.nSymPred + 1) ≤ 3 + (F.nSymPred + 1) + j.val := by omega
    have hsub : 3 + (F.nSymPred + 1) + j.val - (3 + (F.nSymPred + 1)) = j.val := by omega
    by_cases hji : j = i
    · subst hji; simp [coDiagEventEquiv, coDiagObs, hlt, hle, hsub]
    · have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      simp [coDiagEventEquiv, coDiagObs, hlt, hle, hsub, hji, hne]

lemma FinDFAFamily.toCoDiagInstance_isDeterministic (F : FinDFAFamily) :
    F.toCoDiagInstance.toLFSA.IsDeterministic := by
  rw [F.toCoDiagInstance_toLFSA_eq]
  exact (coDiagLFSA_isDeterministic F).reindex _ _

lemma FinDFAFamily.toCoDiagInstance_isDeadlockFreeAndDivergenceFree (F : FinDFAFamily) :
    F.toCoDiagInstance.IsDeadlockFreeAndDivergenceFree := by
  refine ⟨?_, ?_⟩
  · rw [F.toCoDiagInstance_toLFSA_eq]
    exact (coDiagLFSA_isDeadlockFree F).reindex _ _
  · intro i
    rw [F.toCoDiagInstance_toLFSA_eq]
    have hset : {e | F.toCoDiagInstance.isObs i e = false} =
        coDiagEventEquiv F.numAutomata (F.nSymPred + 1) ''
          {e | coDiagObs F.numAutomata (F.nSymPred + 1) i e = none} := by
      ext e
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro he
        let s := (coDiagEventEquiv F.numAutomata (F.nSymPred + 1)).symm e
        have hs : (coDiagEventEquiv F.numAutomata (F.nSymPred + 1)) s = e :=
          (coDiagEventEquiv _ _).apply_symm_apply e
        have he' : F.toCoDiagInstance.isObs i ((coDiagEventEquiv _ _) s) = false := hs ▸ he
        exact ⟨s, (toCoDiagInstance_isObs_eq_false_iff F i s).mp he', hs⟩
      · rintro ⟨s, hs, rfl⟩
        exact (toCoDiagInstance_isObs_eq_false_iff F i s).mpr hs
    rw [hset]
    exact (coDiagLFSA_isDivergenceFree_agent F i).reindex _ _

lemma FinDFAFamily.toCoDiagInstance_isDivergenceFree_global (F : FinDFAFamily)
    (hpos : 0 < F.numAutomata) :
    F.toCoDiagInstance.toLFSA.IsDivergenceFree
      {e | ∀ i : Fin F.numAutomata, F.toCoDiagInstance.isObs i e = false} := by
  rw [F.toCoDiagInstance_toLFSA_eq]
  have hset : {e | ∀ i : Fin F.numAutomata, F.toCoDiagInstance.isObs i e = false} =
      coDiagEventEquiv F.numAutomata (F.nSymPred + 1) ''
        {e | ∀ i : Fin F.numAutomata, coDiagObs F.numAutomata (F.nSymPred + 1) i e = none} := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro he
      let s := (coDiagEventEquiv F.numAutomata (F.nSymPred + 1)).symm e
      have hs : (coDiagEventEquiv F.numAutomata (F.nSymPred + 1)) s = e :=
        (coDiagEventEquiv _ _).apply_symm_apply e
      refine ⟨s, fun i ↦ ?_, hs⟩
      have he' : F.toCoDiagInstance.isObs i ((coDiagEventEquiv _ _) s) = false := hs ▸ he i
      exact (toCoDiagInstance_isObs_eq_false_iff F i s).mp he'
    · rintro ⟨s, hs, rfl⟩ i
      exact (toCoDiagInstance_isObs_eq_false_iff F i s).mpr (hs i)
  rw [hset]
  exact (coDiagLFSA_isDivergenceFree_global F hpos).reindex _ _

/-- `F.toCoDiagInstance` is co-diagnosable iff `F` has empty intersection. -/
theorem FinDFAFamily.toCoDiagInstance_mem_coDiagnosableLanguage_iff (F : FinDFAFamily) :
    F.toCoDiagInstance ∈ coDiagnosableLanguage ↔ F.IsIntersectionEmpty := by
  rw [mem_coDiagnosableLanguage_iff]
  have hlang : F.toCoDiagInstance.toLFSA.language =
      (List.map (coDiagEventEquiv F.numAutomata (F.nSymPred + 1))) ''
        (coDiagLFSA F).language := by
    rw [F.toCoDiagInstance_toLFSA_eq]
    exact (coDiagLFSA F).language_reindex (coDiagEventEquiv F.numAutomata (F.nSymPred + 1))
      (coDiagStateEquiv F)
  have hfault : F.toCoDiagInstance.faultEvents =
      coDiagEventEquiv F.numAutomata (F.nSymPred + 1) '' {.fault} := by
    ext e
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · intro he0
      rw [FinCoDiagInstance.mem_faultEvents_iff] at he0
      have h0 : e.val = 0 := by simpa [FinDFAFamily.toCoDiagInstance] using he0
      exact ⟨.fault, rfl, Fin.ext h0.symm⟩
    · rintro ⟨_, rfl, rfl⟩
      rw [FinCoDiagInstance.mem_faultEvents_iff]
      rfl
  have hobs : F.toCoDiagInstance.obs =
      fun i e₂ ↦ (coDiagObs F.numAutomata (F.nSymPred + 1) i
        ((coDiagEventEquiv F.numAutomata (F.nSymPred + 1)).symm e₂)).map
        (coDiagEventEquiv F.numAutomata (F.nSymPred + 1)) := by
    funext i
    funext e₂
    rw [← (coDiagEventEquiv F.numAutomata (F.nSymPred + 1)).apply_symm_apply e₂]
    generalize (coDiagEventEquiv F.numAutomata (F.nSymPred + 1)).symm e₂ = s
    rw [Equiv.symm_apply_apply]
    cases hco : coDiagObs F.numAutomata (F.nSymPred + 1) i s with
    | none =>
      have hfalse := (toCoDiagInstance_isObs_eq_false_iff F i s).mpr hco
      simpa using (FinCoDiagInstance.obs_eq_none_iff F.toCoDiagInstance i
        ((coDiagEventEquiv _ _) s)).mpr hfalse
    | some s' =>
      have htrue : F.toCoDiagInstance.isObs i ((coDiagEventEquiv _ _) s) = true := by
        cases hb : F.toCoDiagInstance.isObs i ((coDiagEventEquiv _ _) s) with
        | true => rfl
        | false =>
          rw [toCoDiagInstance_isObs_eq_false_iff] at hb
          rw [hb] at hco; cases hco
      have hss' : s = s' := by
        cases s <;> simp only [coDiagObs] at hco
        · cases hco
        · cases hco
        · exact Option.some.inj hco
        · exact Option.some.inj hco
        · split_ifs at hco with hji
          exact Option.some.inj hco
      subst hss'
      simpa using (FinCoDiagInstance.obs_eq_some_iff F.toCoDiagInstance i
        ((coDiagEventEquiv _ _) s) ((coDiagEventEquiv _ _) s)).mpr ⟨htrue, rfl⟩
  rw [hlang, hfault, hobs, isCoDiagnosable_reindex_iff]
  exact coDiagLFSA_isCoDiagnosable_iff F

/-- `F.toCoDiagInstance` is deadlock-free, divergence-free, and co-diagnosable iff `F` has empty
intersection. -/
theorem FinDFAFamily.toCoDiagInstance_mem_deadlockDivergenceFreeCoDiagnosableLanguage_iff
    (F : FinDFAFamily) :
    F.toCoDiagInstance ∈ deadlockDivergenceFreeCoDiagnosableLanguage ↔ F.IsIntersectionEmpty := by
  rw [mem_deadlockDivergenceFreeCoDiagnosableLanguage_iff]
  exact ⟨fun h ↦ F.toCoDiagInstance_mem_coDiagnosableLanguage_iff.mp h.2,
    fun h ↦ ⟨F.toCoDiagInstance_isDeadlockFreeAndDivergenceFree,
      F.toCoDiagInstance_mem_coDiagnosableLanguage_iff.mpr h⟩⟩

end Reduction

/-! ### Polynomial-Time Reduction Builder -/

section PolyTimeReduction

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-- Build `FinCoDiagInstance.encode ((F x).toCoDiagInstance)` in polynomial time from the
unary/Boolean table evaluators for `F : α → FinDFAFamily`. -/
theorem computableInPolyTime_encode_toCoDiagInstance {α αΓ : Type} {ea : α → List αΓ}
    (F : α → FinDFAFamily)
    (hna : ComputableInPolyTime ea unaryUnit (fun x ↦ (F x).numAutomata))
    (hns : ComputableInPolyTime ea unaryUnit (fun x ↦ (F x).nSymPred))
    (scFn : α × ℕ → ℕ)
    (hsc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit scFn)
    (hsc_eq : ∀ (x : α) (i : Fin (F x).numAutomata), scFn (x, i.val) = (F x).stateCount i)
    (initFn : α × ℕ → ℕ)
    (hinit : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit initFn)
    (hinit_eq : ∀ (x : α) (i : Fin (F x).numAutomata), initFn (x, i.val) = ((F x).init i).val)
    (stepFn : ((α × ℕ) × ℕ) × ℕ → ℕ)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) unaryUnit)
      unaryUnit stepFn)
    (hstep_eq : ∀ (x : α) (i : Fin (F x).numAutomata) (q : Fin ((F x).stateCount i))
      (a : Fin ((F x).nSymPred + 1)), stepFn (((x, i.val), q.val), a.val) = ((F x).step i q a).val)
    (accFn : (α × ℕ) × ℕ → Bool)
    (hacc : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool accFn)
    (hacc_eq : ∀ (x : α) (i : Fin (F x).numAutomata) (q : Fin ((F x).stateCount i)),
      accFn ((x, i.val), q.val) = (F x).accept i q) :
    ComputableInPolyTime ea FinCoDiagInstance.encode (fun x ↦ (F x).toCoDiagInstance) := by
  rcases computableInPolyTime_iff.mp hna with ⟨Mna⟩
  let _ := Mna.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mna.inputAlphabet
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  let offFn : α × ℕ → ℕ :=
    fun p ↦ 3 + ((List.range p.2).map (fun j ↦ scFn (p.1, j) + 1)).sum
  have hoff_eq : ∀ (x : α) (k : ℕ), k ≤ (F x).numAutomata →
      offFn (x, k) = (F x).blockOffset k := by
    intro x k hk
    dsimp only [offFn, FinDFAFamily.blockOffset]
    congr 1; congr 1
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [List.mem_range] at hj
    rw [dite_eq_left (by omega), hsc_eq x ⟨j, by omega⟩]
  have hoff_poly : ComputableInPolyTime enc1 unaryUnit offFn := by
    have hsum : ComputableInPolyTime (encodeProdList enc1 unaryUnit) unaryUnit
        (fun p : (α × ℕ) × ℕ ↦ scFn (p.1.1, p.2) + 1) :=
      ((pfst.comp pfst).prodMk psnd).comp (hsc.comp computableInPolyTime_succ_unary)
    exact ((pconst 3).prodMk (computableInPolyTime_sum_lt psnd hsum)).comp
      computableInPolyTime_add_unary
  have htot_poly : ComputableInPolyTime ea unaryUnit (fun x ↦ (F x).toCoDiagInstance.stateCount) :=
    (((computableInPolyTime_id ea).prodMk hna).comp hoff_poly).of_eq fun x ↦
      hoff_eq x (F x).numAutomata le_rfl
  have hec_poly : ComputableInPolyTime ea unaryUnit (fun x ↦ (F x).toCoDiagInstance.eventCount) :=
    ((((pconst 3).prodMk (hns.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_add_unary).prodMk hna).comp computableInPolyTime_add_unary
  have hfault_poly : ComputableInPolyTime enc1 encodeBool (fun p : α × ℕ ↦ decide (p.2 = 0)) :=
    (psnd.prodMk (pconst 0)).comp computableInPolyTime_eq_unary
  let obsFn : (α × ℕ) × ℕ → Bool := fun p ↦
    let nS := (F p.1.1).nSymPred + 1
    (decide (2 ≤ p.2) && decide (p.2 < 3 + nS)) ||
      (decide (3 + nS ≤ p.2) && !(decide (p.2 - (3 + nS) = p.1.2)))
  have hobs_poly : ComputableInPolyTime enc2 encodeBool obsFn := by
    have he : ComputableInPolyTime enc2 unaryUnit (fun p : (α × ℕ) × ℕ ↦ p.2) := psnd
    have hi : ComputableInPolyTime enc2 unaryUnit (fun p : (α × ℕ) × ℕ ↦ p.1.2) := pfst.comp psnd
    have h3nS : ComputableInPolyTime enc2 unaryUnit
        (fun p : (α × ℕ) × ℕ ↦ 3 + ((F p.1.1).nSymPred + 1)) :=
      ((pconst 3).prodMk (((pfst.comp pfst).comp hns).comp computableInPolyTime_succ_unary)).comp
        computableInPolyTime_add_unary
    have hle2 := ((pconst 2).prodMk he).comp computableInPolyTime_le_unary
    have hlt := (he.prodMk h3nS).comp computableInPolyTime_lt_unary
    have hge := (h3nS.prodMk he).comp computableInPolyTime_le_unary
    have hsub := (he.prodMk h3nS).comp computableInPolyTime_sub_unary
    have hneq := ((hsub.prodMk hi).comp computableInPolyTime_eq_unary).not
    exact (hle2.and hlt).or (hge.and hneq)
  let branchPred : (((α × ℕ) × ℕ) × ℕ) × ℕ → Bool := fun r ↦
    let x := r.1.1.1.1; let q := r.1.1.1.2; let e := r.1.1.2; let q' := r.1.2; let i := r.2
    let nS := (F x).nSymPred + 1; let off := offFn (x, i); let sc := scFn (x, i)
    (decide (e = 3 + nS + i) && decide (q = 0) && decide (q' = off + initFn (x, i))) ||
    (decide (off ≤ q) && decide (q < off + sc) && decide (3 ≤ e) && decide (e < 3 + nS) &&
      decide (q' = off + stepFn (((x, i), q - off), e - 3))) ||
    (decide (off ≤ q) && decide (q < off + sc) && decide (e = 2) && accFn ((x, i), q - off) &&
      decide (q' = off + sc)) ||
    (decide (q = off + sc) && decide (e = 2) && decide (q' = off + sc))
  have hbranch_poly : ComputableInPolyTime enc4 encodeBool branchPred := by
    have hx : ComputableInPolyTime enc4 ea (fun r ↦ r.1.1.1.1) :=
      ((pfst.comp pfst).comp pfst).comp pfst
    have hq : ComputableInPolyTime enc4 unaryUnit (fun r ↦ r.1.1.1.2) :=
      ((pfst.comp pfst).comp pfst).comp psnd
    have he : ComputableInPolyTime enc4 unaryUnit (fun r ↦ r.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have hq' : ComputableInPolyTime enc4 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
    have hi : ComputableInPolyTime enc4 unaryUnit (fun r ↦ r.2) := psnd
    have hxi : ComputableInPolyTime enc4 enc1 (fun r ↦ (r.1.1.1.1, r.2)) := hx.prodMk hi
    have hoff_r := hxi.comp hoff_poly
    have hsc_r := hxi.comp hsc
    have hinit_r := hxi.comp hinit
    have hnS_r := (hx.comp hns).comp computableInPolyTime_succ_unary
    have h3nS_r := ((pconst 3).prodMk hnS_r).comp computableInPolyTime_add_unary
    have h3nSi_r := (h3nS_r.prodMk hi).comp computableInPolyTime_add_unary
    have hoff_init_r := (hoff_r.prodMk hinit_r).comp computableInPolyTime_add_unary
    have hoff_sc_r := (hoff_r.prodMk hsc_r).comp computableInPolyTime_add_unary
    have hq_sub := (hq.prodMk hoff_r).comp computableInPolyTime_sub_unary
    have he_sub := (he.prodMk (pconst 3)).comp computableInPolyTime_sub_unary
    have hstep_r := ((hxi.prodMk hq_sub).prodMk he_sub).comp hstep
    have hoff_step_r := (hoff_r.prodMk hstep_r).comp computableInPolyTime_add_unary
    have hacc_r := (hxi.prodMk hq_sub).comp hacc
    have hc1 := (((he.prodMk h3nSi_r).comp computableInPolyTime_eq_unary).and
      ((hq.prodMk (pconst 0)).comp computableInPolyTime_eq_unary)).and
      ((hq'.prodMk hoff_init_r).comp computableInPolyTime_eq_unary)
    have hc2 := (((((hoff_r.prodMk hq).comp computableInPolyTime_le_unary).and
      ((hq.prodMk hoff_sc_r).comp computableInPolyTime_lt_unary)).and
      (((pconst 3).prodMk he).comp computableInPolyTime_le_unary)).and
      ((he.prodMk h3nS_r).comp computableInPolyTime_lt_unary)).and
      ((hq'.prodMk hoff_step_r).comp computableInPolyTime_eq_unary)
    have hc3 := (((((hoff_r.prodMk hq).comp computableInPolyTime_le_unary).and
      ((hq.prodMk hoff_sc_r).comp computableInPolyTime_lt_unary)).and
      ((he.prodMk (pconst 2)).comp computableInPolyTime_eq_unary)).and hacc_r).and
      ((hq'.prodMk hoff_sc_r).comp computableInPolyTime_eq_unary)
    have hc4 := (((hq.prodMk hoff_sc_r).comp computableInPolyTime_eq_unary).and
      ((he.prodMk (pconst 2)).comp computableInPolyTime_eq_unary)).and
      ((hq'.prodMk hoff_sc_r).comp computableInPolyTime_eq_unary)
    exact ((hc1.or hc2).or hc3).or hc4
  let fullStepFn : ((α × ℕ) × ℕ) × ℕ → Bool := fun p ↦
    let x := p.1.1.1; let q := p.1.1.2; let e := p.1.2; let q' := p.2
    let nS := (F x).nSymPred + 1
    (decide (q = 0) && decide (e = 1) && decide (q' = 1)) ||
    (decide (q = 1) && decide (3 ≤ e) && decide (e < 3 + nS) && decide (q' = 1)) ||
    (decide (q = 1) && decide (e = 0) && decide (q' = 2)) ||
    (decide (q = 2) && decide (e = 2) && decide (q' = 2)) ||
    (List.range (F x).numAutomata).any (fun i ↦ branchPred (p, i))
  have hfullStep_poly : ComputableInPolyTime enc3 encodeBool fullStepFn := by
    have hx3 : ComputableInPolyTime enc3 ea (fun p ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
    have hq3 : ComputableInPolyTime enc3 unaryUnit (fun p ↦ p.1.1.2) := (pfst.comp pfst).comp psnd
    have he3 : ComputableInPolyTime enc3 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
    have hq'3 : ComputableInPolyTime enc3 unaryUnit (fun p ↦ p.2) := psnd
    have h3nS3 := ((pconst 3).prodMk
      ((hx3.comp hns).comp computableInPolyTime_succ_unary)).comp computableInPolyTime_add_unary
    have hf1 := (((hq3.prodMk (pconst 0)).comp computableInPolyTime_eq_unary).and
      ((he3.prodMk (pconst 1)).comp computableInPolyTime_eq_unary)).and
      ((hq'3.prodMk (pconst 1)).comp computableInPolyTime_eq_unary)
    have hf2 := ((((hq3.prodMk (pconst 1)).comp computableInPolyTime_eq_unary).and
      (((pconst 3).prodMk he3).comp computableInPolyTime_le_unary)).and
      ((he3.prodMk h3nS3).comp computableInPolyTime_lt_unary)).and
      ((hq'3.prodMk (pconst 1)).comp computableInPolyTime_eq_unary)
    have hf3 := (((hq3.prodMk (pconst 1)).comp computableInPolyTime_eq_unary).and
      ((he3.prodMk (pconst 0)).comp computableInPolyTime_eq_unary)).and
      ((hq'3.prodMk (pconst 2)).comp computableInPolyTime_eq_unary)
    have hf4 := (((hq3.prodMk (pconst 2)).comp computableInPolyTime_eq_unary).and
      ((he3.prodMk (pconst 2)).comp computableInPolyTime_eq_unary)).and
      ((hq'3.prodMk (pconst 2)).comp computableInPolyTime_eq_unary)
    have hany := (hx3.comp hna).exists_lt hbranch_poly
    exact (((hf1.or hf2).or hf3).or hf4).or hany
  refine computableInPolyTime_encode_finCoDiagInstance (fun x ↦ (F x).toCoDiagInstance)
    htot_poly hec_poly hna (pconst 0)
    fullStepFn hfullStep_poly ?_
    (fun p ↦ decide (p.2 = 0)) hfault_poly
    (fun x e ↦ by change decide (e.val = 0) = (e.val == 0); rfl)
    obsFn hobs_poly
    (fun x i e ↦ by
      change obsFn ((x, i.val), e.val) =
        (decide (2 ≤ e.val ∧ e.val < 3 + ((F x).nSymPred + 1)) ||
          (decide (3 + ((F x).nSymPred + 1) ≤ e.val) &&
            decide (e.val - (3 + ((F x).nSymPred + 1)) ≠ i.val)))
      simp [obsFn, Bool.decide_and])
  intro x q e q'
  dsimp only [fullStepFn, branchPred, coDiagStepNat]
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp [Bool.decide_and, and_assoc]
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
    rw [dite_eq_left hi]
    let idx : Fin (F x).numAutomata := ⟨i, hi⟩
    have hoff_i : offFn (x, i) = (F x).blockOffset i := hoff_eq x i (by omega)
    have hsc_i : scFn (x, i) = (F x).stateCount ⟨i, hi⟩ := hsc_eq x idx
    have hinit_i : initFn (x, i) = ((F x).init ⟨i, hi⟩).val := hinit_eq x idx
    simp only [hoff_i, hsc_i, hinit_i]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine or_congr (or_congr (or_congr ?_ ?_) ?_) ?_
    · simp [and_assoc]
    · by_cases hx :
          (F x).blockOffset i ≤ q.val ∧ q.val < (F x).blockOffset i + (F x).stateCount ⟨i, hi⟩
      · rw [dite_eq_left hx]
        by_cases he : 3 ≤ e.val ∧ e.val < 3 + ((F x).nSymPred + 1)
        · rw [dite_eq_left he]
          have hst : stepFn (((x, i), q.val - (F x).blockOffset i), e.val - 3) =
              ((F x).step ⟨i, hi⟩ ⟨q.val - (F x).blockOffset i, by omega⟩ ⟨e.val -
                3, by omega⟩).val :=
            hstep_eq x ⟨i, hi⟩ ⟨q.val - (F x).blockOffset i, by omega⟩ ⟨e.val - 3, by omega⟩
          simp [hx.1, hx.2, he.1, he.2, hst]
        · rw [dite_eq_right he]
          have he' : ¬ (3 ≤ e.val) ∨ ¬ (e.val < 3 + ((F x).nSymPred + 1)) := by omega
          rcases he' with h' | h' <;> simp [h']
      · rw [dite_eq_right hx]
        have hx' : ¬ ((F x).blockOffset i ≤ q.val) ∨
            ¬ (q.val < (F x).blockOffset i + (F x).stateCount ⟨i, hi⟩) := by omega
        rcases hx' with h' | h' <;> simp [h']
    · by_cases hx :
          (F x).blockOffset i ≤ q.val ∧ q.val < (F x).blockOffset i + (F x).stateCount ⟨i, hi⟩
      · rw [dite_eq_left hx]
        have hac : accFn ((x, i), q.val - (F x).blockOffset i) =
            (F x).accept ⟨i, hi⟩ ⟨q.val - (F x).blockOffset i, by omega⟩ :=
          hacc_eq x ⟨i, hi⟩ ⟨q.val - (F x).blockOffset i, by omega⟩
        simp [hx.1, hx.2, hac, and_assoc]
      · rw [dite_eq_right hx]
        have hx' : ¬ ((F x).blockOffset i ≤ q.val) ∨
            ¬ (q.val < (F x).blockOffset i + (F x).stateCount ⟨i, hi⟩) := by omega
        rcases hx' with h' | h' <;> simp [h']
    · simp [and_assoc]

end PolyTimeReduction

end Diagnosability
