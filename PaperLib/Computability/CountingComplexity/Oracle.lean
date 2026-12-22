module

public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Defs
import all PaperLib.Computability.Complexity.PolynomialTime.Basic

/-!
# Oracle Multi-Stack Turing Machines

This module defines deterministic polynomial-time multi-stack Turing machines with decision oracles
(`Turing.BoolOracleFinTM2`, `Computability.OracleComputableInPolyTime`) and function oracles
(`Turing.FuncOracleFinTM2`, `Computability.FuncOracleComputableInPolyTime`), establishes syntactic
stack-growth and polynomial output-length envelopes for both machine models, and provides internal
unified statement-lifting, stack-transfer, and sequential machine composition primitives used by
downstream oracle-class and transcript modules.

## Main declarations

- **Decision-oracle machines**: `Turing.OracleTM2.Stmt`, `Turing.OracleTM2.stepAux`,
  `Turing.OracleTM2.step`, `Turing.OracleTM2.Stmt.pushBound`,
  `Turing.OracleTM2.Stmt.length_stepAux_stk_le`, `Turing.BoolOracleFinTM2`,
  `Turing.BoolOracleFinTM2.Cfg`, `Turing.BoolOracleFinTM2.step`, `Turing.BoolOracleFinTM2.initList`,
  `Turing.BoolOracleFinTM2.haltList`, `Turing.BoolOracleFinTM2.stepPushBound`,
  `Turing.BoolOracleFinTM2.pushBound_le_stepPushBound`,
  `Turing.BoolOracleFinTM2.length_step_stk_le`,
  `Turing.BoolOracleFinTM2.length_iterate_step_stk_le`, `Turing.BoolOracleTM2OutputsInTime`,
  `Turing.BoolOracleTM2OutputsInTime.mono`, `Turing.BoolOracleTM2OutputsInTime.length_le`,
  `Turing.BoolOracleTM2ComputableInPolyTime`,
  `Turing.BoolOracleTM2ComputableInPolyTime.outputBoundPoly`,
  `Turing.BoolOracleTM2ComputableInPolyTime.length_output_le`,
  `Computability.OracleComputableInPolyTime`, `Computability.OracleComputableInPolyTime.of_eq`.
- **Function-oracle machines**: `Turing.FuncOracleTM2.Stmt`, `Turing.FuncOracleTM2.stepAux`,
  `Turing.FuncOracleTM2.step`, `Turing.FuncOracleTM2.Stmt.pushBound`, `Turing.FuncOracleFinTM2`,
  `Turing.FuncOracleFinTM2.Cfg`, `Turing.FuncOracleFinTM2.step`,
  `Turing.FuncOracleFinTM2.initList`, `Turing.FuncOracleFinTM2.haltList`,
  `Turing.FuncOracleFinTM2.stepPushBound`, `Turing.FuncOracleTM2OutputsInTime`,
  `Turing.FuncOracleTM2OutputsInTime.mono`, `Turing.FuncOracleTM2ComputableInPolyTime`,
  `Turing.FuncOracleTM2ComputableInPolyTime.outputBoundPoly`,
  `Turing.FuncOracleTM2ComputableInPolyTime.length_output_le`,
  `Computability.FuncOracleComputableInPolyTime`,
  `Computability.FuncOracleComputableInPolyTime.of_eq`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

public section

/-! ### Section 1: Oracle Multi-Stack Machines (`BoolOracleFinTM2`, `FuncOracleFinTM2`) -/

namespace Turing

open Computability StateTransition

/-- Unified statement syntax for multi-stack machines parameterized by whether a function-oracle
answer stack `ka : Option K` is present. -/
private inductive BaseOracleStmt {K : Type} (Γ : K → Type) (Λ σ : Type) (kq : K)
    (ka : Option K) : Type
  | push (k : K) (f : σ → Γ k) (q : BaseOracleStmt Γ Λ σ kq ka)
  | peek (k : K) (f : σ → Option (Γ k) → σ) (q : BaseOracleStmt Γ Λ σ kq ka)
  | pop (k : K) (f : σ → Option (Γ k) → σ) (q : BaseOracleStmt Γ Λ σ kq ka)
  | load (a : σ → σ) (q : BaseOracleStmt Γ Λ σ kq ka)
  | branch (c : σ → Bool) (q₁ q₂ : BaseOracleStmt Γ Λ σ kq ka)
  | goto (l : σ → Λ)
  | halt
  | dquery (f : σ → Bool → σ) (q : BaseOracleStmt Γ Λ σ kq ka)
  | fquery (q : BaseOracleStmt Γ Λ σ kq ka)

namespace OracleTM2

/-- Statements of a multi-stack Turing machine with a binary decision oracle reading stack `kq`. -/
inductive Stmt {K : Type} (Γ : K → Type) (Λ σ : Type) (kq : K) : Type
  /-- Push `f v` onto stack `k` and continue with `q`. -/
  | push (k : K) (f : σ → Γ k) (q : Stmt Γ Λ σ kq)
  /-- Peek top of stack `k`, update state with `f`, and continue with `q`. -/
  | peek (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq)
  /-- Pop top of stack `k`, update state with `f`, and continue with `q`. -/
  | pop (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq)
  /-- Update internal state via `a` and continue with `q`. -/
  | load (a : σ → σ) (q : Stmt Γ Λ σ kq)
  /-- Branch on `c v` to `q₁` (`true`) or `q₂` (`false`). -/
  | branch (c : σ → Bool) (q₁ q₂ : Stmt Γ Λ σ kq)
  /-- Jump to label `l v`. -/
  | goto (l : σ → Λ)
  /-- Halt execution. -/
  | halt
  /-- Query decision oracle on stack `kq`, update state via `f v b`, and continue with `q`. -/
  | query (f : σ → Bool → σ) (q : Stmt Γ Λ σ kq)

/-- Default statement is `Stmt.halt`. -/
instance Stmt.instInhabited {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    Inhabited (Stmt Γ Λ σ kq) := ⟨.halt⟩

/-- Single-statement execution with decision oracle `O` and query-stack alphabet `qA`. -/
def stepAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) :
    Stmt Γ Λ σ kq → σ → (∀ k, List (Γ k)) → TM2.Cfg Γ Λ σ
  | .push k f q, v, S => stepAux O qA q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => stepAux O qA q (f v (S k).head?) S
  | .pop k f q, v, S => stepAux O qA q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => stepAux O qA q (a v) S
  | .branch c q₁ q₂, v, S => cond (c v) (stepAux O qA q₁ v S) (stepAux O qA q₂ v S)
  | .goto l, v, S => ⟨some (l v), v, S⟩
  | .halt, v, S => ⟨none, v, S⟩
  | .query f q, v, S => stepAux O qA q (f v (O ((S kq).map qA))) S

/-- Definitional unfolding of `Turing.OracleTM2.stepAux`. -/
lemma stepAux_def {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (s : Stmt Γ Λ σ kq)
    (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA s v S = match s with
      | .push k f q => stepAux O qA q v (Function.update S k (f v :: S k))
      | .peek k f q => stepAux O qA q (f v (S k).head?) S
      | .pop k f q => stepAux O qA q (f v (S k).head?) (Function.update S k (S k).tail)
      | .load a q => stepAux O qA q (a v) S
      | .branch c q₁ q₂ => cond (c v) (stepAux O qA q₁ v S) (stepAux O qA q₂ v S)
      | .goto l => ⟨some (l v), v, S⟩
      | .halt => ⟨none, v, S⟩
      | .query f q => stepAux O qA q (f v (O ((S kq).map qA))) S := by cases s <;> rfl

@[simp] lemma stepAux_push {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (k : K) (f : σ → Γ k) (q : Stmt Γ Λ σ kq)
    (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA (.push k f q) v S = stepAux O qA q v (Function.update S k (f v :: S k)) := by rfl

@[simp] lemma stepAux_peek {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (k : K) (f : σ → Option (Γ k) → σ)
    (q : Stmt Γ Λ σ kq) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA (.peek k f q) v S = stepAux O qA q (f v (S k).head?) S := by rfl

@[simp] lemma stepAux_pop {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (k : K) (f : σ → Option (Γ k) → σ)
    (q : Stmt Γ Λ σ kq) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA (.pop k f q) v S =
      stepAux O qA q (f v (S k).head?) (Function.update S k (S k).tail) := by rfl

@[simp] lemma stepAux_load {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (a : σ → σ) (q : Stmt Γ Λ σ kq)
    (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA (.load a q) v S = stepAux O qA q (a v) S := by rfl

@[simp] lemma stepAux_branch {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (c : σ → Bool) (q₁ q₂ : Stmt Γ Λ σ kq)
    (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA (.branch c q₁ q₂) v S =
      cond (c v) (stepAux O qA q₁ v S) (stepAux O qA q₂ v S) := by rfl

@[simp] lemma stepAux_goto {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (l : σ → Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA (.goto l) v S = ⟨some (l v), v, S⟩ := by rfl

@[simp] lemma stepAux_halt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA (.halt : Stmt Γ Λ σ kq) v S = ⟨none, v, S⟩ := by rfl

@[simp] lemma stepAux_query {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (f : σ → Bool → σ) (q : Stmt Γ Λ σ kq)
    (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA (.query f q) v S = stepAux O qA q (f v (O ((S kq).map qA))) S := by rfl

/-- Single configuration transition of an oracle multi-stack program `M` with oracle `O`. -/
def step {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (M : Λ → Stmt Γ Λ σ kq) :
    TM2.Cfg Γ Λ σ → Option (TM2.Cfg Γ Λ σ)
  | ⟨none, _, _⟩ => none | ⟨some l, v, S⟩ => some (stepAux O qA (M l) v S)

/-- Definitional unfolding of `Turing.OracleTM2.step`. -/
lemma step_def {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (M : Λ → Stmt Γ Λ σ kq) (c : TM2.Cfg Γ Λ σ) :
    step O qA M c = match c with
      | ⟨none, _, _⟩ => none | ⟨some l, v, S⟩ => some (stepAux O qA (M l) v S) := by cases c; rfl

@[simp, grind =] lemma step_none {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {kq : K} (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (M : Λ → Stmt Γ Λ σ kq)
    (v : σ) (S : ∀ k, List (Γ k)) : step O qA M ⟨none, v, S⟩ = none := by rfl

@[simp, grind =] lemma step_some {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {kq : K} (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (M : Λ → Stmt Γ Λ σ kq)
    (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    step O qA M ⟨some l, v, S⟩ = some (stepAux O qA (M l) v S) := by rfl

namespace Stmt

/-- Syntactic upper bound on the number of `push` operations along any execution path. -/
def pushBound {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} : Stmt Γ Λ σ kq → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q | .pop _ _ q | .load _ q | .query _ q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ | .halt => 0

/-- Definitional unfolding of `Turing.OracleTM2.Stmt.pushBound`. -/
lemma pushBound_def {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} (s : Stmt Γ Λ σ kq) :
    s.pushBound = match s with
      | .push _ _ q => q.pushBound + 1
      | .peek _ _ q | .pop _ _ q | .load _ q | .query _ q => q.pushBound
      | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
      | .goto _ | .halt => 0 := by cases s <;> rfl

@[simp] lemma pushBound_push {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K}
    (k : K) (f : σ → Γ k) (q : Stmt Γ Λ σ kq) :
    (Stmt.push k f q).pushBound = q.pushBound + 1 := by rfl

@[simp] lemma pushBound_peek {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K}
    (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq) :
    (Stmt.peek k f q).pushBound = q.pushBound := by rfl

@[simp] lemma pushBound_pop {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K}
    (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq) :
    (Stmt.pop k f q).pushBound = q.pushBound := by rfl

@[simp] lemma pushBound_load {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K}
    (a : σ → σ) (q : Stmt Γ Λ σ kq) : (Stmt.load a q).pushBound = q.pushBound := by rfl

@[simp] lemma pushBound_query {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K}
    (f : σ → Bool → σ) (q : Stmt Γ Λ σ kq) : (Stmt.query f q).pushBound = q.pushBound := by rfl

@[simp] lemma pushBound_branch {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K}
    (c : σ → Bool) (q₁ q₂ : Stmt Γ Λ σ kq) :
    (Stmt.branch c q₁ q₂).pushBound = max q₁.pushBound q₂.pushBound := by rfl

@[simp] lemma pushBound_goto {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K}
    (l : σ → Λ) : (Stmt.goto l : Stmt Γ Λ σ kq).pushBound = 0 := by rfl

@[simp] lemma pushBound_halt {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    (Stmt.halt : Stmt Γ Λ σ kq).pushBound = 0 := by rfl

/-- Executing `OracleTM2.stepAux O qA s v S` increases each stack's length by at most
`s.pushBound`. -/
theorem length_stepAux_stk_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) (s : Stmt Γ Λ σ kq)
    (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAux O qA s v S).stk k).length ≤ (S k).length + s.pushBound := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [stepAux, pushBound]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek _ f q ih => simpa only [stepAux, pushBound] using ih (f v (S _).head?) S
  | pop k' f q ih =>
    simp only [stepAux, pushBound]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [stepAux, pushBound] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, pushBound]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [stepAux]
  | query f q ih => simpa only [stepAux, pushBound] using ih (f v (O ((S kq).map qA))) S

end Stmt

end OracleTM2

/-- Bundled finite multi-stack Turing machine equipped with a designated binary query stack `kq`. -/
structure BoolOracleFinTM2 where
  /-- Index type of stacks. -/ {K : Type}
  /-- Decidable equality on stack indices. -/ [KDecidableEq : DecidableEq K]
  /-- Finiteness of stack indices. -/ [KFin : Fintype K]
  /-- Input stack index. -/ k₀ : K
  /-- Output stack index. -/ k₁ : K
  /-- Oracle query stack index. -/ kq : K
  /-- Type of symbols on each stack. -/ Γ : K → Type
  /-- Finiteness of the input stack alphabet. -/ [Γk₀Fin : Fintype (Γ k₀)]
  /-- Binary encoding equivalence for the query stack alphabet. -/ queryAlpha : Γ kq ≃ Bool
  /-- Type of program labels. -/ Λ : Type
  /-- Finiteness of program labels. -/ [ΛFin : Fintype Λ]
  /-- Entry label of the machine. -/ main : Λ
  /-- Type of finite internal states. -/ σ : Type
  /-- Finiteness of internal states. -/ [σFin : Fintype σ]
  /-- Initial (and halting) internal state. -/ initialState : σ
  /-- Transition program mapping each label to an `OracleTM2.Stmt`. -/
  m : Λ → OracleTM2.Stmt Γ Λ σ kq

namespace BoolOracleFinTM2

instance instDecidableEqK (tm : BoolOracleFinTM2) : DecidableEq tm.K := tm.KDecidableEq

instance instInhabitedσ (tm : BoolOracleFinTM2) : Inhabited tm.σ := ⟨tm.initialState⟩

/-- Configuration type of an `BoolOracleFinTM2`. -/
abbrev Cfg (tm : BoolOracleFinTM2) : Type := TM2.Cfg tm.Γ tm.Λ tm.σ

/-- Single execution step of `tm : BoolOracleFinTM2` with decision oracle `O`. -/
@[expose] def step (tm : BoolOracleFinTM2) (O : List Bool → Bool) : tm.Cfg → Option tm.Cfg :=
  OracleTM2.step O tm.queryAlpha tm.m

/-- Definitional unfolding of `Turing.BoolOracleFinTM2.step`. -/
lemma step_def (tm : BoolOracleFinTM2) (O : List Bool → Bool) :
    tm.step O = OracleTM2.step O tm.queryAlpha tm.m := by rfl

/-- Initial configuration of `tm : BoolOracleFinTM2` loaded with input list `s` on stack `k₀`. -/
@[expose] def initList (tm : BoolOracleFinTM2) (s : List (tm.Γ tm.k₀)) : tm.Cfg where
  l := some tm.main; var := tm.initialState
  stk k := @dite (List (tm.Γ k)) (k = tm.k₀) (tm.KDecidableEq k tm.k₀) (fun h ↦ h ▸ s) (fun _ ↦ [])

/-- Definitional unfolding of `Turing.BoolOracleFinTM2.initList`. -/
lemma initList_def (tm : BoolOracleFinTM2) (s : List (tm.Γ tm.k₀)) :
    tm.initList s =
      ⟨some tm.main, tm.initialState,
        fun k ↦ @dite (List (tm.Γ k)) (k = tm.k₀) (tm.KDecidableEq k tm.k₀)
          (fun h ↦ h ▸ s) (fun _ ↦ [])⟩ := rfl

/-- Halted configuration of `tm : BoolOracleFinTM2` holding output list `s` on stack `k₁`. -/
@[expose] def haltList (tm : BoolOracleFinTM2) (s : List (tm.Γ tm.k₁)) : tm.Cfg where
  l := none; var := tm.initialState
  stk k := @dite (List (tm.Γ k)) (k = tm.k₁) (tm.KDecidableEq k tm.k₁) (fun h ↦ h ▸ s) (fun _ ↦ [])

/-- Definitional unfolding of `Turing.BoolOracleFinTM2.haltList`. -/
lemma haltList_def (tm : BoolOracleFinTM2) (s : List (tm.Γ tm.k₁)) :
    tm.haltList s =
      ⟨none, tm.initialState,
        fun k ↦ @dite (List (tm.Γ k)) (k = tm.k₁) (tm.KDecidableEq k tm.k₁)
          (fun h ↦ h ▸ s) (fun _ ↦ [])⟩ := rfl

/-- Maximum syntactic `pushBound` across all labeled statements of `tm : BoolOracleFinTM2`. -/
def stepPushBound (tm : BoolOracleFinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound

/-- Definitional unfolding of `Turing.BoolOracleFinTM2.stepPushBound`. -/
lemma stepPushBound_def (tm : BoolOracleFinTM2) :
    tm.stepPushBound = (let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound) := by rfl

/-- Every labeled statement `tm.m l` has `pushBound` at most `tm.stepPushBound`. -/
theorem pushBound_le_stepPushBound (tm : BoolOracleFinTM2) (l : tm.Λ) :
    (tm.m l).pushBound ≤ tm.stepPushBound := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').pushBound) (Finset.mem_univ l)

/-- A single step of `tm : BoolOracleFinTM2` increases any stack's length by at most
`tm.stepPushBound`. -/
theorem length_step_stk_le (tm : BoolOracleFinTM2) (O : List Bool → Bool) {c c' : tm.Cfg}
    (h : tm.step O c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tm.stepPushBound := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [step] at h
  · rw [← Option.some.inj h]
    exact (OracleTM2.Stmt.length_stepAux_stk_le O tm.queryAlpha (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.pushBound_le_stepPushBound l) _)

/-- Iterating `tm.step O` for `t` steps increases every stack's length by at most
`t * tm.stepPushBound`. -/
theorem length_iterate_step_stk_le (tm : BoolOracleFinTM2) (O : List Bool → Bool) (t : ℕ)
    {c c' : tm.Cfg} (h : (flip bind (tm.step O))^[t] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + t * tm.stepPushBound := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step O c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind (tm.step O))^[t] (tm.step O c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step (tm.step O) t hstep] at h
      have h₁ := tm.length_step_stk_le O hstep k; have h₂ := ih h; rw [Nat.succ_mul]; omega

end BoolOracleFinTM2

/-- Proof that `tm : BoolOracleFinTM2` with decision oracle `O` outputs `L'` on `L` in `≤ t`
steps. -/
@[expose] def BoolOracleTM2OutputsInTime (O : List Bool → Bool) (tm : BoolOracleFinTM2)
    (L : List (tm.Γ tm.k₀)) (L' : Option (List (tm.Γ tm.k₁))) (t : ℕ) : Type :=
  EvalsToInTime (tm.step O) (tm.initList L) (Option.map tm.haltList L') t

/-- Definitional unfolding of `Turing.BoolOracleTM2OutputsInTime`. -/
lemma oracleTM2OutputsInTime_def (O : List Bool → Bool) (tm : BoolOracleFinTM2)
    (L : List (tm.Γ tm.k₀)) (L' : Option (List (tm.Γ tm.k₁))) (t : ℕ) :
    BoolOracleTM2OutputsInTime O tm L L' t =
      EvalsToInTime (tm.step O) (tm.initList L) (Option.map tm.haltList L') t := by rfl

/-- Monotone weakening of step budgets for `BoolOracleTM2OutputsInTime`. -/
def BoolOracleTM2OutputsInTime.mono {O : List Bool → Bool} {tm : BoolOracleFinTM2}
    {L : List (tm.Γ tm.k₀)} {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : BoolOracleTM2OutputsInTime O tm L L' m₁) (hm : m₁ ≤ m₂) :
    BoolOracleTM2OutputsInTime O tm L L' m₂ where
  toEvalsTo := h.toEvalsTo; steps_le_m := h.steps_le_m.trans hm

/-- Syntactic stack-growth bound: if `tm` outputs `L'` from `L` in at most `m` steps with oracle
`O`, then `L'.length ≤ L.length + m * tm.stepPushBound`. -/
theorem BoolOracleTM2OutputsInTime.length_le {O : List Bool → Bool} {tm : BoolOracleFinTM2}
    {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {m : ℕ}
    (h : BoolOracleTM2OutputsInTime O tm L (some L') m) :
    L'.length ≤ L.length + m * tm.stepPushBound := by
  have hiter := tm.length_iterate_step_stk_le O h.steps h.evals_in_steps tm.k₁
  have hk₁ : (tm.haltList L').stk tm.k₁ = L' := by simp [BoolOracleFinTM2.haltList]
  have hinit : ∀ k, ((tm.initList L).stk k).length ≤ L.length := fun k ↦ by
    simp only [BoolOracleFinTM2.initList]; split_ifs with hk <;> [ (subst hk; exact le_rfl); simp ]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (hinit tm.k₁) (Nat.mul_le_mul_right _ h.steps_le_m))

/-- A polynomial-time decision-oracle multi-stack Turing machine witness computing `f : α → β`
relative to `(ea, eb)` with oracle `O`. -/
structure BoolOracleTM2ComputableInPolyTime (O : List Bool → Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) where
  /-- Underlying decision-oracle multi-stack machine. -/ tm : BoolOracleFinTM2
  /-- Input stack alphabet equivalence. -/ inputAlphabet : tm.Γ tm.k₀ ≃ αΓ
  /-- Output stack alphabet equivalence. -/ outputAlphabet : tm.Γ tm.k₁ ≃ βΓ
  /-- Polynomial step-count bound. -/ time : Polynomial ℕ
  /-- Correctness and time bound on every input `a : α`. -/
  outputsFun : ∀ a, BoolOracleTM2OutputsInTime O tm
    (List.map inputAlphabet.invFun (ea a))
    (some (List.map outputAlphabet.invFun (eb (f a)))) (time.eval (ea a).length)

/-- Explicit polynomial `X + C h.tm.stepPushBound * h.time` bounding the output encoding length. -/
noncomputable def BoolOracleTM2ComputableInPolyTime.outputBoundPoly {O : List Bool → Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : BoolOracleTM2ComputableInPolyTime O ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time

/-- Definitional unfolding of `Turing.BoolOracleTM2ComputableInPolyTime.outputBoundPoly`. -/
lemma BoolOracleTM2ComputableInPolyTime.outputBoundPoly_def {O : List Bool → Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : BoolOracleTM2ComputableInPolyTime O ea eb f) :
    h.outputBoundPoly = Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time := by rfl

@[simp, grind =] lemma BoolOracleTM2ComputableInPolyTime.eval_outputBoundPoly {O : List Bool → Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : BoolOracleTM2ComputableInPolyTime O ea eb f) (n : ℕ) :
    h.outputBoundPoly.eval n = n + h.tm.stepPushBound * h.time.eval n := by simp [outputBoundPoly]

/-- Every `h : BoolOracleTM2ComputableInPolyTime O ea eb f` satisfies
`(eb (f a)).length ≤ h.outputBoundPoly.eval (ea a).length`. -/
theorem BoolOracleTM2ComputableInPolyTime.length_output_le {O : List Bool → Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : BoolOracleTM2ComputableInPolyTime O ea eb f) (a : α) :
    (eb (f a)).length ≤ h.outputBoundPoly.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le; simp only [List.length_map] at hout
  rw [eval_outputBoundPoly, mul_comm]; exact hout

namespace FuncOracleTM2

/-- Statements of a multi-stack Turing machine with a function oracle reading stack `kq` and
overwriting stack `ka` with the oracle answer. -/
inductive Stmt {K : Type} (Γ : K → Type) (Λ σ : Type) (kq ka : K) : Type
  /-- Push `f v` onto stack `k` and continue with `q`. -/
  | push (k : K) (f : σ → Γ k) (q : Stmt Γ Λ σ kq ka)
  /-- Peek top of stack `k`, update state with `f`, and continue with `q`. -/
  | peek (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq ka)
  /-- Pop top of stack `k`, update state with `f`, and continue with `q`. -/
  | pop (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq ka)
  /-- Update internal state via `a` and continue with `q`. -/
  | load (a : σ → σ) (q : Stmt Γ Λ σ kq ka)
  /-- Branch on `c v` to `q₁` (`true`) or `q₂` (`false`). -/
  | branch (c : σ → Bool) (q₁ q₂ : Stmt Γ Λ σ kq ka)
  /-- Jump to label `l v`. -/
  | goto (l : σ → Λ)
  /-- Halt execution. -/
  | halt
  /-- Query function oracle on `kq`, overwrite `ka` with the answer, and continue `q`. -/
  | fquery (q : Stmt Γ Λ σ kq ka)

/-- Default statement is `Stmt.halt`. -/
instance Stmt.instInhabited {K : Type} {Γ : K → Type} {Λ σ : Type} {kq ka : K} :
    Inhabited (Stmt Γ Λ σ kq ka) := ⟨.halt⟩

/-- Single-statement execution with function oracle `O : List Bool → List Bool`. -/
def stepAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) :
    Stmt Γ Λ σ kq ka → σ → (∀ k, List (Γ k)) → TM2.Cfg Γ Λ σ
  | .push k f q, v, S => stepAux O qA aA q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => stepAux O qA aA q (f v (S k).head?) S
  | .pop k f q, v, S => stepAux O qA aA q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => stepAux O qA aA q (a v) S
  | .branch c q₁ q₂, v, S => cond (c v) (stepAux O qA aA q₁ v S) (stepAux O qA aA q₂ v S)
  | .goto l, v, S => ⟨some (l v), v, S⟩
  | .halt, v, S => ⟨none, v, S⟩
  | .fquery q, v, S => stepAux O qA aA q v (Function.update S ka ((O ((S kq).map qA)).map aA.symm))

/-- Definitional unfolding of `Turing.FuncOracleTM2.stepAux`. -/
lemma stepAux_def {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool)
    (s : Stmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA aA s v S = match s with
      | .push k f q => stepAux O qA aA q v (Function.update S k (f v :: S k))
      | .peek k f q => stepAux O qA aA q (f v (S k).head?) S
      | .pop k f q => stepAux O qA aA q (f v (S k).head?) (Function.update S k (S k).tail)
      | .load a q => stepAux O qA aA q (a v) S
      | .branch c q₁ q₂ => cond (c v) (stepAux O qA aA q₁ v S) (stepAux O qA aA q₂ v S)
      | .goto l => ⟨some (l v), v, S⟩
      | .halt => ⟨none, v, S⟩
      | .fquery q =>
        stepAux O qA aA q v (Function.update S ka ((O ((S kq).map qA)).map aA.symm)) := by
  cases s <;> rfl

@[simp] lemma stepAux_push {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA aA (.push k f q) v S =
      stepAux O qA aA q v (Function.update S k (f v :: S k)) := by rfl

@[simp] lemma stepAux_peek {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA aA (.peek k f q) v S = stepAux O qA aA q (f v (S k).head?) S := by rfl

@[simp] lemma stepAux_pop {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA aA (.pop k f q) v S =
      stepAux O qA aA q (f v (S k).head?) (Function.update S k (S k).tail) := by rfl

@[simp] lemma stepAux_load {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) (a : σ → σ)
    (q : Stmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA aA (.load a q) v S = stepAux O qA aA q (a v) S := by rfl

@[simp] lemma stepAux_branch {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA aA (.branch c q₁ q₂) v S =
      cond (c v) (stepAux O qA aA q₁ v S) (stepAux O qA aA q₂ v S) := by rfl

@[simp] lemma stepAux_goto {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) (l : σ → Λ) (v : σ)
    (S : ∀ k, List (Γ k)) : stepAux O qA aA (.goto l) v S = ⟨some (l v), v, S⟩ := by rfl

@[simp] lemma stepAux_halt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) (v : σ)
    (S : ∀ k, List (Γ k)) : stepAux O qA aA (.halt : Stmt Γ Λ σ kq ka) v S = ⟨none, v, S⟩ := by rfl

@[simp] lemma stepAux_fquery {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool) (q : Stmt Γ Λ σ kq ka)
    (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux O qA aA (.fquery q) v S =
      stepAux O qA aA q v (Function.update S ka ((O ((S kq).map qA)).map aA.symm)) := by rfl

/-- Single configuration transition of a function-oracle multi-stack program `M`. -/
def step {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool)
    (M : Λ → Stmt Γ Λ σ kq ka) : TM2.Cfg Γ Λ σ → Option (TM2.Cfg Γ Λ σ)
  | ⟨none, _, _⟩ => none | ⟨some l, v, S⟩ => some (stepAux O qA aA (M l) v S)

/-- Definitional unfolding of `Turing.FuncOracleTM2.step`. -/
lemma step_def {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq ka : K}
    (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool)
    (M : Λ → Stmt Γ Λ σ kq ka) (c : TM2.Cfg Γ Λ σ) :
    step O qA aA M c = match c with
      | ⟨none, _, _⟩ => none | ⟨some l, v, S⟩ => some (stepAux O qA aA (M l) v S) := by
  cases c; rfl

@[simp, grind =] lemma step_none {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {kq ka : K} (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool)
    (M : Λ → Stmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    step O qA aA M ⟨none, v, S⟩ = none := by rfl

@[simp, grind =] lemma step_some {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {kq ka : K} (O : List Bool → List Bool) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool)
    (M : Λ → Stmt Γ Λ σ kq ka) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    step O qA aA M ⟨some l, v, S⟩ = some (stepAux O qA aA (M l) v S) := by rfl

/-- Syntactic upper bound on the number of `push` operations along any execution path. -/
def Stmt.pushBound {K : Type} {Γ : K → Type} {Λ σ : Type} {kq ka : K} :
    Stmt Γ Λ σ kq ka → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q | .pop _ _ q | .load _ q | .fquery q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ | .halt => 0

end FuncOracleTM2

/-- Bundled finite multi-stack Turing machine equipped with distinct binary query (`kq`) and
answer (`ka`) stacks for a function oracle `O : List Bool → List Bool`. -/
structure FuncOracleFinTM2 where
  /-- Index type of stacks. -/ {K : Type}
  /-- Decidable equality on stack indices. -/ [KDecidableEq : DecidableEq K]
  /-- Finiteness of stack indices. -/ [KFin : Fintype K]
  /-- Input stack index. -/ k₀ : K
  /-- Output stack index. -/ k₁ : K
  /-- Function-oracle query stack index. -/ kq : K
  /-- Function-oracle answer stack index. -/ ka : K
  /-- Distinctness of query and answer stacks (`kq ≠ ka`). -/ kq_ne_ka : kq ≠ ka
  /-- Type of symbols on each stack. -/ Γ : K → Type
  /-- Finiteness of the input stack alphabet. -/ [Γk₀Fin : Fintype (Γ k₀)]
  /-- Binary encoding equivalence for the query stack alphabet. -/ queryAlpha : Γ kq ≃ Bool
  /-- Binary encoding equivalence for the answer stack alphabet. -/ answerAlpha : Γ ka ≃ Bool
  /-- Type of program labels. -/ Λ : Type
  /-- Finiteness of program labels. -/ [ΛFin : Fintype Λ]
  /-- Entry label of the machine. -/ main : Λ
  /-- Type of finite internal states. -/ σ : Type
  /-- Finiteness of internal states. -/ [σFin : Fintype σ]
  /-- Initial (and halting) internal state. -/ initialState : σ
  /-- Transition program mapping each label to a `FuncOracleTM2.Stmt`. -/
  m : Λ → FuncOracleTM2.Stmt Γ Λ σ kq ka

namespace FuncOracleFinTM2

instance instDecidableEqK (tm : FuncOracleFinTM2) : DecidableEq tm.K := tm.KDecidableEq

instance instInhabitedσ (tm : FuncOracleFinTM2) : Inhabited tm.σ := ⟨tm.initialState⟩

/-- Configuration type of a `FuncOracleFinTM2`. -/
abbrev Cfg (tm : FuncOracleFinTM2) : Type := TM2.Cfg tm.Γ tm.Λ tm.σ

/-- Single execution step of `tm : FuncOracleFinTM2` with function oracle `O`. -/
@[expose] def step (tm : FuncOracleFinTM2) (O : List Bool → List Bool) : tm.Cfg → Option tm.Cfg :=
  FuncOracleTM2.step O tm.queryAlpha tm.answerAlpha tm.m

/-- Definitional unfolding of `Turing.FuncOracleFinTM2.step`. -/
lemma step_def (tm : FuncOracleFinTM2) (O : List Bool → List Bool) :
    tm.step O = FuncOracleTM2.step O tm.queryAlpha tm.answerAlpha tm.m := by rfl

/-- Initial configuration of `tm : FuncOracleFinTM2` loaded with `s` on stack `k₀`. -/
@[expose] def initList (tm : FuncOracleFinTM2) (s : List (tm.Γ tm.k₀)) : tm.Cfg where
  l := some tm.main; var := tm.initialState
  stk k := @dite (List (tm.Γ k)) (k = tm.k₀) (tm.KDecidableEq k tm.k₀) (fun h ↦ h ▸ s) (fun _ ↦ [])

/-- Definitional unfolding of `Turing.FuncOracleFinTM2.initList`. -/
lemma initList_def (tm : FuncOracleFinTM2) (s : List (tm.Γ tm.k₀)) :
    tm.initList s =
      ⟨some tm.main, tm.initialState,
        fun k ↦ @dite (List (tm.Γ k)) (k = tm.k₀) (tm.KDecidableEq k tm.k₀)
          (fun h ↦ h ▸ s) (fun _ ↦ [])⟩ := rfl

/-- Halted configuration of `tm : FuncOracleFinTM2` holding `s` on stack `k₁`. -/
@[expose] def haltList (tm : FuncOracleFinTM2) (s : List (tm.Γ tm.k₁)) : tm.Cfg where
  l := none; var := tm.initialState
  stk k := @dite (List (tm.Γ k)) (k = tm.k₁) (tm.KDecidableEq k tm.k₁) (fun h ↦ h ▸ s) (fun _ ↦ [])

/-- Definitional unfolding of `Turing.FuncOracleFinTM2.haltList`. -/
lemma haltList_def (tm : FuncOracleFinTM2) (s : List (tm.Γ tm.k₁)) :
    tm.haltList s =
      ⟨none, tm.initialState,
        fun k ↦ @dite (List (tm.Γ k)) (k = tm.k₁) (tm.KDecidableEq k tm.k₁)
          (fun h ↦ h ▸ s) (fun _ ↦ [])⟩ := rfl

/-- Maximum syntactic `pushBound` across all labeled statements of `tm : FuncOracleFinTM2`. -/
def stepPushBound (tm : FuncOracleFinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound

end FuncOracleFinTM2

/-- Proof that `tm : FuncOracleFinTM2` with oracle `O` outputs `L'` on `L` in `≤ t` steps. -/
@[expose] def FuncOracleTM2OutputsInTime (O : List Bool → List Bool) (tm : FuncOracleFinTM2)
    (L : List (tm.Γ tm.k₀)) (L' : Option (List (tm.Γ tm.k₁))) (t : ℕ) : Type :=
  EvalsToInTime (tm.step O) (tm.initList L) (Option.map tm.haltList L') t

/-- Definitional unfolding of `Turing.FuncOracleTM2OutputsInTime`. -/
lemma funcOracleTM2OutputsInTime_def (O : List Bool → List Bool) (tm : FuncOracleFinTM2)
    (L : List (tm.Γ tm.k₀)) (L' : Option (List (tm.Γ tm.k₁))) (t : ℕ) :
    FuncOracleTM2OutputsInTime O tm L L' t =
      EvalsToInTime (tm.step O) (tm.initList L) (Option.map tm.haltList L') t := by rfl

/-- Monotone weakening of step budgets for `FuncOracleTM2OutputsInTime`. -/
def FuncOracleTM2OutputsInTime.mono {O : List Bool → List Bool} {tm : FuncOracleFinTM2}
    {L : List (tm.Γ tm.k₀)} {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : FuncOracleTM2OutputsInTime O tm L L' m₁) (hm : m₁ ≤ m₂) :
    FuncOracleTM2OutputsInTime O tm L L' m₂ where
  toEvalsTo := h.toEvalsTo; steps_le_m := h.steps_le_m.trans hm

/-- A polynomial-time function-oracle multi-stack Turing machine witness computing `f : α → β`. -/
structure FuncOracleTM2ComputableInPolyTime (O : List Bool → List Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) where
  /-- Underlying function-oracle multi-stack machine. -/ tm : FuncOracleFinTM2
  /-- Input stack alphabet equivalence. -/ inputAlphabet : tm.Γ tm.k₀ ≃ αΓ
  /-- Output stack alphabet equivalence. -/ outputAlphabet : tm.Γ tm.k₁ ≃ βΓ
  /-- Polynomial step-count bound. -/ time : Polynomial ℕ
  /-- Correctness and time bound on every input `a : α`. -/
  outputsFun : ∀ a, FuncOracleTM2OutputsInTime O tm
    (List.map inputAlphabet.invFun (ea a))
    (some (List.map outputAlphabet.invFun (eb (f a)))) (time.eval (ea a).length)

private lemma funcOracle_stepAux_bounds {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} {kq ka : K} (hne : kq ≠ ka) (O : List Bool → List Bool) (B : Polynomial ℕ)
    (hB : ∀ w, (O w).length ≤ B.eval w.length) (qA : Γ kq ≃ Bool) (aA : Γ ka ≃ Bool)
    (s : FuncOracleTM2.Stmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    (∀ k, k ≠ ka → ((FuncOracleTM2.stepAux O qA aA s v S).stk k).length ≤
      (S k).length + s.pushBound) ∧
    ((FuncOracleTM2.stepAux O qA aA s v S).stk ka).length ≤
      max ((S ka).length + s.pushBound) (B.eval ((S kq).length + s.pushBound) + s.pushBound) := by
  induction s generalizing v S with
  | push k' f q ih =>
    rcases ih v (Function.update S k' (f v :: S k')) with ⟨ihk, ihka⟩
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have h1 := ihk k hk
      by_cases hkk' : k = k'
      · subst hkk'; simp only [FuncOracleTM2.stepAux, FuncOracleTM2.Stmt.pushBound,
          Function.update_self, List.length_cons] at h1 ⊢; omega
      · simp only [FuncOracleTM2.stepAux, FuncOracleTM2.Stmt.pushBound,
          Function.update_of_ne hkk'] at h1 ⊢; omega
    · simp only [FuncOracleTM2.stepAux, FuncOracleTM2.Stmt.pushBound]
      have hka_upd : (Function.update S k' (f v :: S k') ka).length ≤ (S ka).length + 1 := by
        by_cases hk' : ka = k' <;> [ (subst hk'; simp); simp [hk'] ]
      have hkq_upd : (Function.update S k' (f v :: S k') kq).length ≤ (S kq).length + 1 := by
        by_cases hk' : kq = k' <;> [ (subst hk'; simp); simp [hk'] ]
      have hB' : B.eval ((Function.update S k' (f v :: S k') kq).length + q.pushBound) ≤
          B.eval ((S kq).length + (q.pushBound + 1)) :=
        B.monotone_eval_nat (by omega)
      refine ihka.trans (max_le (le_trans (by omega) (le_max_left _ _))
        (le_trans (by omega) (le_max_right _ _)))
  | peek k' f q ih => exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    rcases ih (f v (S k').head?) (Function.update S k' (S k').tail) with ⟨ihk, ihka⟩
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have h1 := ihk k hk
      by_cases hkk' : k = k'
      · subst hkk'; simp only [FuncOracleTM2.stepAux, FuncOracleTM2.Stmt.pushBound,
          Function.update_self, List.length_tail] at h1 ⊢; omega
      · simp only [FuncOracleTM2.stepAux, FuncOracleTM2.Stmt.pushBound,
          Function.update_of_ne hkk'] at h1 ⊢; exact h1
    · simp only [FuncOracleTM2.stepAux, FuncOracleTM2.Stmt.pushBound]
      have hka_upd : (Function.update S k' (S k').tail ka).length ≤ (S ka).length := by
        by_cases hk' : ka = k' <;> [ (subst hk'; simp); simp [hk'] ]
      have hkq_upd : (Function.update S k' (S k').tail kq).length ≤ (S kq).length := by
        by_cases hk' : kq = k' <;> [ (subst hk'; simp); simp [hk'] ]
      have hB' : B.eval ((Function.update S k' (S k').tail kq).length + q.pushBound) ≤
          B.eval ((S kq).length + q.pushBound) := B.monotone_eval_nat (by omega)
      refine ihka.trans (max_le (le_trans (by omega) (le_max_left _ _))
        (le_trans (by omega) (le_max_right _ _)))
  | load a q ih => exact ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v
    · rcases ih₂ v S with ⟨ihk, ihka⟩
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · simpa [FuncOracleTM2.stepAux, hcv, FuncOracleTM2.Stmt.pushBound] using
          (ihk k hk).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · simp only [FuncOracleTM2.stepAux, hcv, Bool.cond_false, FuncOracleTM2.Stmt.pushBound]
        have hB' : B.eval ((S kq).length + q₂.pushBound) ≤
            B.eval ((S kq).length + max q₁.pushBound q₂.pushBound) :=
          B.monotone_eval_nat (Nat.add_le_add_left (le_max_right _ _) _)
        refine ihka.trans (max_le (le_trans (Nat.add_le_add_left (le_max_right _ _) _)
          (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _)))
    · rcases ih₁ v S with ⟨ihk, ihka⟩
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · simpa [FuncOracleTM2.stepAux, hcv, FuncOracleTM2.Stmt.pushBound] using
          (ihk k hk).trans (Nat.add_le_add_left (le_max_left _ _) _)
      · simp only [FuncOracleTM2.stepAux, hcv, Bool.cond_true, FuncOracleTM2.Stmt.pushBound]
        have hB' : B.eval ((S kq).length + q₁.pushBound) ≤
            B.eval ((S kq).length + max q₁.pushBound q₂.pushBound) :=
          B.monotone_eval_nat (Nat.add_le_add_left (le_max_left _ _) _)
        refine ihka.trans (max_le (le_trans (Nat.add_le_add_left (le_max_left _ _) _)
          (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _)))
  | goto _ => exact ⟨fun _ _ ↦ by simp [FuncOracleTM2.stepAux],
      le_trans (by simp [FuncOracleTM2.stepAux]) (le_max_left _ _)⟩
  | halt => exact ⟨fun _ _ ↦ by simp [FuncOracleTM2.stepAux],
      le_trans (by simp [FuncOracleTM2.stepAux]) (le_max_left _ _)⟩
  | fquery q ih =>
    let S' := Function.update S ka ((O ((S kq).map qA)).map aA.symm)
    rcases ih v S' with ⟨ihk, ihka⟩
    have hS'kq : (S' kq).length = (S kq).length := by simp [S', Function.update_of_ne hne]
    have hS'ka : (S' ka).length ≤ B.eval (S kq).length := by simpa [S'] using hB ((S kq).map qA)
    have hB1 : B.eval (S kq).length ≤ B.eval ((S kq).length + q.pushBound) :=
      B.monotone_eval_nat (Nat.le_add_right _ _)
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simpa [FuncOracleTM2.stepAux, S', Function.update_of_ne hk, FuncOracleTM2.Stmt.pushBound]
        using ihk k hk
    · simp only [FuncOracleTM2.stepAux, FuncOracleTM2.Stmt.pushBound]
      refine ihka.trans (max_le ?_ (by rw [hS'kq]; exact le_max_right _ _))
      exact le_trans (by omega) (le_max_right _ _)

/-- Explicit polynomial bounding the output encoding length of a `FuncOracleTM2ComputableInPolyTime`
computation when `O` has polynomial output-length bound `B`. -/
noncomputable def FuncOracleTM2ComputableInPolyTime.outputBoundPoly {O : List Bool → List Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : FuncOracleTM2ComputableInPolyTime O ea eb f) (B : Polynomial ℕ) : Polynomial ℕ :=
  let P := Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time
  P + B.comp P

/-- When `O` has polynomial output-length bound `B`, every `h : FuncOracleTM2ComputableInPolyTime O
ea eb f` satisfies `(eb (f a)).length ≤ (h.outputBoundPoly B).eval (ea a).length`. -/
theorem FuncOracleTM2ComputableInPolyTime.length_output_le {O : List Bool → List Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : FuncOracleTM2ComputableInPolyTime O ea eb f) (B : Polynomial ℕ)
    (hB : ∀ w, (O w).length ≤ B.eval w.length) (a : α) :
    (eb (f a)).length ≤ (h.outputBoundPoly B).eval (ea a).length := by
  let L := (ea a).map h.inputAlphabet.invFun
  have hinv : ∀ (t : ℕ) (c : h.tm.Cfg),
      (flip bind (h.tm.step O))^[t] (some (h.tm.initList L)) = some c →
      (∀ k, k ≠ h.tm.ka → (c.stk k).length ≤ L.length + t * h.tm.stepPushBound) ∧
      (c.stk h.tm.ka).length ≤ (L.length + t * h.tm.stepPushBound) +
        B.eval (L.length + t * h.tm.stepPushBound) := fun t ↦ by
    induction t with
    | zero =>
      intro c hc; obtain rfl := Option.some.inj hc
      have h0 : ∀ k, ((h.tm.initList L).stk k).length ≤ L.length := fun k ↦ by
        simp only [FuncOracleFinTM2.initList]
        split_ifs with hk <;> [ (subst hk; exact le_rfl); simp ]
      exact ⟨fun k _ ↦ by simpa using h0 k, le_trans (h0 _) (by simp)⟩
    | succ t ih =>
      intro c hc
      rw [Function.iterate_succ_apply'] at hc
      rcases hpre : (flip bind (h.tm.step O))^[t] (some (h.tm.initList L)) with _ | c₀
      · rw [hpre] at hc; cases hc
      · rw [hpre] at hc; change h.tm.step O c₀ = some c at hc
        rcases ih c₀ hpre with ⟨ihk, ihka⟩
        rcases c₀ with ⟨_ | l, v, S⟩
        · simp [FuncOracleFinTM2.step] at hc
        · obtain rfl := Option.some.inj hc
          have hst := funcOracle_stepAux_bounds h.tm.kq_ne_ka O B hB h.tm.queryAlpha
            h.tm.answerAlpha (h.tm.m l) v S
          have hlB : (h.tm.m l).pushBound ≤ h.tm.stepPushBound := by
            let _ := h.tm.ΛFin
            exact Finset.le_sup (f := fun l' ↦ (h.tm.m l').pushBound) (Finset.mem_univ l)
          have hmul : (t + 1) * h.tm.stepPushBound =
              t * h.tm.stepPushBound + h.tm.stepPushBound := Nat.add_one_mul _ _
          have hk_step : ∀ k, k ≠ h.tm.ka →
              (S k).length + (h.tm.m l).pushBound ≤ L.length + (t + 1) * h.tm.stepPushBound :=
            fun k hk ↦ by
              have hS : (S k).length ≤ L.length + t * h.tm.stepPushBound := ihk k hk; omega
          have hkq_len : (S h.tm.kq).length + (h.tm.m l).pushBound ≤
              L.length + (t + 1) * h.tm.stepPushBound := hk_step h.tm.kq h.tm.kq_ne_ka
          have hBmono : B.eval ((S h.tm.kq).length + (h.tm.m l).pushBound) ≤
              B.eval (L.length + (t + 1) * h.tm.stepPushBound) := B.monotone_eval_nat hkq_len
          have hBmono0 : B.eval (L.length + t * h.tm.stepPushBound) ≤
              B.eval (L.length + (t + 1) * h.tm.stepPushBound) :=
            B.monotone_eval_nat (by omega)
          have hSka : (S h.tm.ka).length ≤
              L.length + t * h.tm.stepPushBound + B.eval (L.length + t * h.tm.stepPushBound) :=
            ihka
          refine ⟨fun k hk ↦ (hst.1 k hk).trans (hk_step k hk), hst.2.trans (max_le ?_ ?_)⟩ <;>
            omega
  have hout := h.outputsFun a
  rcases hinv hout.steps (h.tm.haltList ((eb (f a)).map h.outputAlphabet.invFun))
    hout.evals_in_steps with ⟨hk_ne, hka⟩
  have hk₁ : ((h.tm.haltList ((eb (f a)).map h.outputAlphabet.invFun)).stk h.tm.k₁).length =
      (eb (f a)).length := by simp [FuncOracleFinTM2.haltList]
  have hle : L.length + hout.steps * h.tm.stepPushBound ≤
      (ea a).length + h.tm.stepPushBound * h.time.eval (ea a).length := by
    have hs := hout.steps_le_m
    have hm : hout.steps * h.tm.stepPushBound ≤ h.tm.stepPushBound * h.time.eval (ea a).length := by
      rw [mul_comm hout.steps]; exact Nat.mul_le_mul_left _ hs
    simp only [L, List.length_map]; omega
  have hBfin : B.eval (L.length + hout.steps * h.tm.stepPushBound) ≤
      B.eval ((ea a).length + h.tm.stepPushBound * h.time.eval (ea a).length) :=
    B.monotone_eval_nat hle
  simp only [FuncOracleTM2ComputableInPolyTime.outputBoundPoly, Polynomial.eval_add,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  by_cases heq : h.tm.k₁ = h.tm.ka
  · have hcast : ∀ (k' : h.tm.K) (hk' : k' = h.tm.k₁) (l : List (h.tm.Γ h.tm.k₁)),
        ((hk' ▸ l : List (h.tm.Γ k'))).length = l.length := by rintro _ rfl _; rfl
    have hstk_eq : ((h.tm.haltList ((eb (f a)).map h.outputAlphabet.invFun)).stk h.tm.ka).length =
        ((eb (f a)).map h.outputAlphabet.invFun).length := by
      simp only [FuncOracleFinTM2.haltList]; split_ifs with h'
      · exact hcast _ h' _
      · exact absurd heq.symm h'
    simp only [List.length_map] at hstk_eq; omega
  · have hk' := hk_ne h.tm.k₁ heq; rw [hk₁] at hk'; omega

end Turing

namespace Computability

open Turing

/-- Polynomial-time computability with decision oracle `O : List Bool → Bool`. -/
def OracleComputableInPolyTime (O : List Bool → Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  Nonempty (BoolOracleTM2ComputableInPolyTime O ea eb f)

/-- Definitional unfolding of `Computability.OracleComputableInPolyTime`. -/
lemma oracleComputableInPolyTime_def (O : List Bool → Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    OracleComputableInPolyTime O ea eb f =
      Nonempty (BoolOracleTM2ComputableInPolyTime O ea eb f) := by rfl

@[simp, grind =] lemma oracleComputableInPolyTime_iff {O : List Bool → Bool} {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} :
    OracleComputableInPolyTime O ea eb f ↔
      Nonempty (BoolOracleTM2ComputableInPolyTime O ea eb f) := Iff.rfl

/-- Extensionality for `OracleComputableInPolyTime`. -/
theorem OracleComputableInPolyTime.of_eq {O : List Bool → Bool} {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (hf : OracleComputableInPolyTime O ea eb f) (h : ∀ x, f x = g x) :
    OracleComputableInPolyTime O ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

/-- Polynomial-time computability with function oracle `O : List Bool → List Bool`. -/
def FuncOracleComputableInPolyTime (O : List Bool → List Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  Nonempty (FuncOracleTM2ComputableInPolyTime O ea eb f)

/-- Definitional unfolding of `Computability.FuncOracleComputableInPolyTime`. -/
lemma funcOracleComputableInPolyTime_def (O : List Bool → List Bool) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    FuncOracleComputableInPolyTime O ea eb f =
      Nonempty (FuncOracleTM2ComputableInPolyTime O ea eb f) := by rfl

@[simp, grind =] lemma funcOracleComputableInPolyTime_iff {O : List Bool → List Bool}
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} :
    FuncOracleComputableInPolyTime O ea eb f ↔
      Nonempty (FuncOracleTM2ComputableInPolyTime O ea eb f) := Iff.rfl

/-- Extensionality for `FuncOracleComputableInPolyTime`. -/
theorem FuncOracleComputableInPolyTime.of_eq {O : List Bool → List Bool} {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (hf : FuncOracleComputableInPolyTime O ea eb f) (h : ∀ x, f x = g x) :
    FuncOracleComputableInPolyTime O ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

end Computability

/-! ### Section 2: Unified Machine Combinators (Embedding, Single Query, Comp, ProdMk) -/

namespace Turing

open Computability StateTransition

private def BaseOracleStmt.applyFQ {K : Type} [DecidableEq K] {Γ : K → Type} {kq : K}
    (Of : List Bool → List Bool) (qA : Γ kq ≃ Bool) :
    (ka : Option K) → (∀ k, ka = some k → Γ k ≃ Bool) → (∀ k, List (Γ k)) → (∀ k, List (Γ k))
  | none, _, S => S
  | some k, aA, S => Function.update S k ((Of ((S kq).map qA)).map (aA k rfl).symm)

private def BaseOracleStmt.stepAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    {ka : Option K} (Od : List Bool → Bool) (Of : List Bool → List Bool) (qA : Γ kq ≃ Bool)
    (aA : ∀ k, ka = some k → Γ k ≃ Bool) :
    BaseOracleStmt Γ Λ σ kq ka → σ → (∀ k, List (Γ k)) → TM2.Cfg Γ Λ σ
  | .push k f q, v, S => q.stepAux Od Of qA aA v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => q.stepAux Od Of qA aA (f v (S k).head?) S
  | .pop k f q, v, S => q.stepAux Od Of qA aA (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => q.stepAux Od Of qA aA (a v) S
  | .branch c q₁ q₂, v, S => cond (c v) (q₁.stepAux Od Of qA aA v S) (q₂.stepAux Od Of qA aA v S)
  | .goto l, v, S => ⟨some (l v), v, S⟩
  | .halt, v, S => ⟨none, v, S⟩
  | .dquery f q, v, S => q.stepAux Od Of qA aA (f v (Od ((S kq).map qA))) S
  | .fquery q, v, S => q.stepAux Od Of qA aA v (BaseOracleStmt.applyFQ Of qA ka aA S)

private def BaseOracleStmt.step {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    {ka : Option K} (Od : List Bool → Bool) (Of : List Bool → List Bool) (qA : Γ kq ≃ Bool)
    (aA : ∀ k, ka = some k → Γ k ≃ Bool) (M : Λ → BaseOracleStmt Γ Λ σ kq ka) :
    TM2.Cfg Γ Λ σ → Option (TM2.Cfg Γ Λ σ)
  | ⟨none, _, _⟩ => none | ⟨some l, v, S⟩ => some ((M l).stepAux Od Of qA aA v S)

private def BaseOracleStmt.lift {K K' : Type} {Γ : K → Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    {kq : K} {kq' : K'} {ka : Option K} {ka' : Option K'}
    (injK : K → K') (eΓ : ∀ k, Γ k ≃ Γ' (injK k)) (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    BaseOracleStmt Γ Λ σ kq ka → BaseOracleStmt Γ' Λ' σ' kq' ka'
  | .push k f q => .push (injK k) (fun s ↦ eΓ k (f (getσ s))) (q.lift injK eΓ injΛ onHalt getσ setσ)
  | .peek k f q => .peek (injK k) (fun s o ↦ setσ s (f (getσ s) (o.map (eΓ k).symm)))
      (q.lift injK eΓ injΛ onHalt getσ setσ)
  | .pop k f q => .pop (injK k) (fun s o ↦ setσ s (f (getσ s) (o.map (eΓ k).symm)))
      (q.lift injK eΓ injΛ onHalt getσ setσ)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (q.lift injK eΓ injΛ onHalt getσ setσ)
  | .branch c q₁ q₂ => .branch (fun s ↦ c (getσ s))
      (q₁.lift injK eΓ injΛ onHalt getσ setσ) (q₂.lift injK eΓ injΛ onHalt getσ setσ)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt
  | .dquery f q => .dquery (fun s b ↦ setσ s (f (getσ s) b)) (q.lift injK eΓ injΛ onHalt getσ setσ)
  | .fquery q => .fquery (q.lift injK eΓ injΛ onHalt getσ setσ)

private def liftGCfg {K K' : Type} {Γ : K → Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injΛ : Λ → Λ') (onHalt : Option Λ') (mkσ : σ → σ')
    (mkStk : (∀ k, List (Γ k)) → ∀ k', List (Γ' k')) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

private lemma BaseOracleStmt.stepAux_lift {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    {kq : K} {kq' : K'} {ka : Option K} {ka' : Option K'}
    (Od : List Bool → Bool) (Of : List Bool → List Bool)
    (qA : Γ kq ≃ Bool) (qA' : Γ' kq' ≃ Bool)
    (aA : ∀ k, ka = some k → Γ k ≃ Bool) (aA' : ∀ k, ka' = some k → Γ' k ≃ Bool)
    (injK : K → K') (eΓ : ∀ k, Γ k ≃ Γ' (injK k)) (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ k)) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = (S k).map (eΓ k))
    (hupdStk : ∀ S k u,
      Function.update (mkStk S) (injK k) (u.map (eΓ k)) = mkStk (Function.update S k u))
    (hqStk : ∀ S, (mkStk S kq').map qA' = (S kq).map qA)
    (hka : ka' = ka.map injK)
    (haA : ∀ (k : K) (hk : ka = some k) (hk' : ka' = some (injK k)) (b : Bool),
      (aA' (injK k) hk').symm b = eΓ k ((aA k hk).symm b))
    (s : BaseOracleStmt Γ Λ σ kq ka) (v : σ) (S : ∀ k, List (Γ k)) :
    (s.lift injK eΓ injΛ onHalt getσ setσ).stepAux Od Of qA' aA' (mkσ v) (mkStk S) =
      liftGCfg injΛ onHalt mkσ mkStk (s.stepAux Od Of qA aA v S) := by
  induction s generalizing v S with
  | push _ _ _ ih =>
    simp only [lift, stepAux, hget, hgetStk]; rw [← List.map_cons, hupdStk]; exact ih v _
  | peek _ _ _ ih =>
    simp only [lift, stepAux, hget, hgetStk, List.head?_map, Option.map_map, Function.comp_def,
      Equiv.symm_apply_apply, hset]; rw [Option.map_id']; exact ih _ S
  | pop _ _ _ ih =>
    simp only [lift, stepAux, hget, hgetStk, List.head?_map, Option.map_map, Function.comp_def,
      Equiv.symm_apply_apply, hset, ← List.map_tail, hupdStk]; rw [Option.map_id']; exact ih _ _
  | load _ _ ih => simp only [lift, stepAux, hget, hset]; exact ih _ S
  | branch c _ _ ih₁ ih₂ =>
    simp only [lift, stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto _ => simp [lift, stepAux, liftGCfg, hget]
  | halt => cases onHalt <;> simp [lift, stepAux, liftGCfg]
  | dquery _ _ ih => simp only [lift, stepAux, hget, hqStk, hset]; exact ih _ S
  | fquery _ ih =>
    subst hka; cases ka with
    | none => simpa only [lift, stepAux, applyFQ, Option.map_none] using ih v S
    | some k =>
      simp only [lift, stepAux, applyFQ, Option.map_some, hqStk]
      have hmap : List.map (aA' (injK k) rfl).symm (Of ((S kq).map qA)) =
          (List.map (aA k rfl).symm (Of ((S kq).map qA))).map (eΓ k) := by
        rw [List.map_map]; exact List.map_congr_left fun b _ ↦ haA k rfl rfl b
      rw [hmap, hupdStk]; exact ih v _

private lemma BaseOracleStmt.iterate_lift {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    {kq : K} {kq' : K'} {ka : Option K} {ka' : Option K'}
    (Od : List Bool → Bool) (Of : List Bool → List Bool)
    (qA : Γ kq ≃ Bool) (qA' : Γ' kq' ≃ Bool)
    (aA : ∀ k, ka = some k → Γ k ≃ Bool) (aA' : ∀ k, ka' = some k → Γ' k ≃ Bool)
    (injK : K → K') (eΓ : ∀ k, Γ k ≃ Γ' (injK k)) (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ k)) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = (S k).map (eΓ k))
    (hupdStk : ∀ S k u,
      Function.update (mkStk S) (injK k) (u.map (eΓ k)) = mkStk (Function.update S k u))
    (hqStk : ∀ S, (mkStk S kq').map qA' = (S kq).map qA)
    (hka : ka' = ka.map injK)
    (haA : ∀ (k : K) (hk : ka = some k) (hk' : ka' = some (injK k)) (b : Bool),
      (aA' (injK k) hk').symm b = eΓ k ((aA k hk).symm b))
    (M₀ : Λ → BaseOracleStmt Γ Λ σ kq ka) (M' : Λ' → BaseOracleStmt Γ' Λ' σ' kq' ka')
    (hM : ∀ l, M' (injΛ l) = (M₀ l).lift injK eΓ injΛ onHalt getσ setσ)
    (t : ℕ) {c c' : TM2.Cfg Γ Λ σ}
    (ht : (flip bind (BaseOracleStmt.step Od Of qA aA M₀))^[t] (some c) = some c') :
    (flip bind (BaseOracleStmt.step Od Of qA' aA' M'))^[t]
        (some (liftGCfg injΛ onHalt mkσ mkStk c)) =
      some (liftGCfg injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (BaseOracleStmt.step Od Of qA aA M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · rw [iterate_bind_some_step _ t
          (show BaseOracleStmt.step Od Of qA aA M₀ ⟨some l, v, S⟩ = _ from rfl)] at ht
      have hstep : BaseOracleStmt.step Od Of qA' aA' M'
          (liftGCfg injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftGCfg injΛ onHalt mkσ mkStk ((M₀ l).stepAux Od Of qA aA v S)) := by
        change some ((M' (injΛ l)).stepAux Od Of qA' aA' (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_lift Od Of qA qA' aA aA' injK eΓ injΛ onHalt getσ setσ mkσ hget hset
          mkStk hgetStk hupdStk hqStk hka haA]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

private def bTransfer {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type} {kq' : K'} {ka' : Option K'}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : σ' → Option (Γ' kDst) → σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) :
    BaseOracleStmt Γ' Λ' σ' kq' ka' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun s o ↦ setOpt s (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d)
          (.load (fun s ↦ setOpt s none) (.goto fun _ ↦ lLoop)))
        (.load (fun s ↦ setOpt s none)
          (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

private lemma exists_iterate_bTransfer {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} {kq' : K'} {ka' : Option K'}
    (Od : List Bool → Bool) (Of : List Bool → List Bool) (qA' : Γ' kq' ≃ Bool)
    (aA' : ∀ k, ka' = some k → Γ' k ≃ Bool) (M : Λ' → BaseOracleStmt Γ' Λ' σ' kq' ka')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : σ' → Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_s : ∀ x, getOpt (setOpt v₀ (some x)) = some x) (hget_n : getOpt (setOpt v₀ none) = none)
    (hres_s : ∀ x, setOpt (setOpt v₀ (some x)) none = v₀)
    (hres_n : setOpt (setOpt v₀ none) none = v₀)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = bTransfer kSrc kDst tr getOpt setOpt lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (BaseOracleStmt.step Od Of qA' aA' M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc; · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some ((M lLoop).stepAux Od Of qA' aA' v₀ _) = _
        rw [hM, hd]; cases onEmpty <;> simp [bTransfer, BaseOracleStmt.stepAux]
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some ((M lLoop).stepAux Od Of qA' aA' v₀ _) = _
      rw [hM, hd]
      simp only [bTransfer, BaseOracleStmt.stepAux, Function.update_of_ne hne, Function.update_self,
        List.head?_nil, Option.map_none, hget_n, hres_n, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;>
        exact congrArg some (cfg_ext rfl rfl fun k ↦ by
          simpa [BaseOracleStmt.stepAux] using hstk [] acc k)
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some ((M lLoop).stepAux Od Of qA' aA' v₀ _) = _
      rw [hM, hd]
      simp only [bTransfer, BaseOracleStmt.stepAux, Function.update_of_ne hne, Function.update_self,
        List.head?_cons, Option.map_some, hget_s, hres_s, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk; rw [Function.update_self, Function.update_self,
          hstk (x :: xs) acc k, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk,
          hstk (x :: xs) acc k, Function.update_of_ne hk]; rfl

private structure BaseOracleMachine {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) (Od : List Bool → Bool) (Of : List Bool → List Bool) (isFunc : Bool) where
  {K : Type}
  [KDecEq : DecidableEq K]
  [KFin : Fintype K]
  k₀ : K
  k₁ : K
  kq : K
  ka : Option K
  hka : ka.isSome = isFunc
  hkq_ne_ka : ka ≠ some kq
  Γ : K → Type
  [Γk₀Fin : Fintype (Γ k₀)]
  qA : Γ kq ≃ Bool
  aA : ∀ k, ka = some k → Γ k ≃ Bool
  {Λ σ : Type}
  [ΛFin : Fintype Λ]
  [σFin : Fintype σ]
  main : Λ
  v₀ : σ
  m : Λ → BaseOracleStmt Γ Λ σ kq ka
  inA : Γ k₀ ≃ αΓ
  outA : Γ k₁ ≃ βΓ
  time : Polynomial ℕ
  outB : Polynomial ℕ
  len_out : ∀ a, (eb (f a)).length ≤ outB.eval (ea a).length
  run : ∀ a, ∃ s ≤ time.eval (ea a).length,
    (flip bind (BaseOracleStmt.step Od Of qA aA m))^[s]
      (some ⟨some main, v₀,
        fun k ↦ @dite (List (Γ k)) (k = k₀) (KDecEq k k₀)
          (fun h ↦ h ▸ (ea a).map inA.invFun) (fun _ ↦ [])⟩) =
      some ⟨none, v₀,
        fun k ↦ @dite (List (Γ k)) (k = k₁) (KDecEq k k₁)
          (fun h ↦ h ▸ (eb (f a)).map outA.invFun) (fun _ ↦ [])⟩

private noncomputable def liftStkMap {K K' : Type}
    {Γ : K → Type} {Γ' : K' → Type} (injK : K → K') (_hinj : Function.Injective injK)
    (eΓ : ∀ k, Γ k ≃ Γ' (injK k)) (S : ∀ k, List (Γ k)) : ∀ k', List (Γ' k') := by
  classical
  exact fun k' ↦
    if h : ∃ k, injK k = k' then (h.choose_spec ▸ (S h.choose).map (eΓ h.choose)) else []

private lemma liftStkMap_apply {K K' : Type}
    {Γ : K → Type} {Γ' : K' → Type} (injK : K → K') (hinj : Function.Injective injK)
    (eΓ : ∀ k, Γ k ≃ Γ' (injK k)) (S : ∀ k, List (Γ k)) (k : K) :
    liftStkMap injK hinj eΓ S (injK k) = (S k).map (eΓ k) := by
  classical
  have hex : ∃ j, injK j = injK k := ⟨k, rfl⟩
  dsimp only [liftStkMap]; rw [dite_eq_left hex]
  have h_eq : ∀ j (hj : injK j = injK k),
      (hj ▸ (S j).map (eΓ j)) = (S k).map (eΓ k) := fun j hj ↦ by cases hinj hj; rfl
  exact h_eq hex.choose hex.choose_spec

private lemma liftStkMap_update {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type} (injK : K → K') (hinj : Function.Injective injK)
    (eΓ : ∀ k, Γ k ≃ Γ' (injK k)) (S : ∀ k, List (Γ k)) (k : K) (u : List (Γ k)) :
    Function.update (liftStkMap injK hinj eΓ S) (injK k) (u.map (eΓ k)) =
      liftStkMap injK hinj eΓ (Function.update S k u) := by
  classical
  funext k'; by_cases hk : k' = injK k
  · subst hk; rw [Function.update_self, liftStkMap_apply, Function.update_self]
  · rw [Function.update_of_ne hk]
    by_cases hex : ∃ j, injK j = k'
    · rcases hex with ⟨j, rfl⟩
      have hjk : j ≠ k := fun h ↦ hk (h ▸ rfl)
      rw [liftStkMap_apply, liftStkMap_apply, Function.update_of_ne hjk]
    · dsimp only [liftStkMap]; rw [dite_eq_right hex, dite_eq_right hex]

private lemma liftStkMap_of_not_mem {K K' : Type}
    {Γ : K → Type} {Γ' : K' → Type} (injK : K → K') (hinj : Function.Injective injK)
    (eΓ : ∀ k, Γ k ≃ Γ' (injK k)) (S : ∀ k, List (Γ k)) {k' : K'} (hn : ∀ k, injK k ≠ k') :
    liftStkMap injK hinj eΓ S k' = [] := by
  classical
  have hne : ¬∃ k, injK k = k' := fun ⟨k, hk⟩ ↦ hn k hk
  dsimp only [liftStkMap]; rw [dite_eq_right hne]

private lemma liftStkMap_single {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type} (injK : K → K') (hinj : Function.Injective injK)
    (eΓ : ∀ k, Γ k ≃ Γ' (injK k)) (k₀ : K) (L₀ : List (Γ k₀)) :
    liftStkMap injK hinj eΓ
        (fun k ↦ @dite (List (Γ k)) (k = k₀) ((inferInstance : DecidableEq K) k k₀)
          (fun h ↦ h ▸ L₀) (fun _ ↦ [])) =
      fun k' ↦ @dite (List (Γ' k')) (k' = injK k₀) ((inferInstance : DecidableEq K') k' (injK k₀))
        (fun h ↦ h ▸ L₀.map (eΓ k₀)) (fun _ ↦ []) := by
  classical
  funext k'
  by_cases hk : k' = injK k₀
  · subst hk; rw [liftStkMap_apply]; simp
  · rw [dite_eq_right hk]
    by_cases hex : ∃ j, injK j = k'
    · rcases hex with ⟨j, rfl⟩
      have hjk : j ≠ k₀ := fun h ↦ hk (h ▸ rfl)
      rw [liftStkMap_apply, dite_eq_right hjk, List.map_nil]
    · exact liftStkMap_of_not_mem injK hinj eΓ _ fun j hj ↦ hex ⟨j, hj⟩

private noncomputable def BaseOracleMachine.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    {Od : List Bool → Bool} {Of : List Bool → List Bool} {isFunc : Bool}
    (G₁ : BaseOracleMachine ea eb f Od Of isFunc)
    (G₂ : BaseOracleMachine eb ec g Od Of isFunc) :
    BaseOracleMachine ea ec (g ∘ f) Od Of isFunc := by
  let _ := G₁.KDecEq; let _ := G₂.KDecEq; let _ := G₁.KFin; let _ := G₂.KFin
  let _ := G₁.ΛFin; let _ := G₂.ΛFin; let _ := G₁.σFin; let _ := G₂.σFin
  let _ := G₁.Γk₀Fin; let _ := G₂.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ G₂.inA
  let K' := (G₁.K ⊕ G₂.K) ⊕ Fin 3
  let Γ' : K' → Type := fun
    | .inl (.inl k) => G₁.Γ k | .inl (.inr k) => G₂.Γ k | .inr 0 => βΓ | .inr 1 | .inr 2 => Bool
  let ka' : Option K' := if isFunc then some (.inr 2) else none
  let injK₁ : G₁.K → K' := fun k ↦
    if k = G₁.kq then .inr 1 else if G₁.ka = some k then .inr 2 else .inl (.inl k)
  let injK₂ : G₂.K → K' := fun k ↦
    if k = G₂.kq then .inr 1 else if G₂.ka = some k then .inr 2 else .inl (.inr k)
  have hinj_aux : ∀ {A B : Type} [DecidableEq A] (q : A) (a : Option A) (inj : A → B)
      (_ : Function.Injective inj) (b₁ b₂ : B) (_ : b₁ ≠ b₂) (_ : ∀ x, b₁ ≠ inj x)
      (_ : ∀ x, b₂ ≠ inj x),
      Function.Injective (fun k ↦ if k = q then b₁ else if a = some k then b₂ else inj k) := by
    intro A B _ q a inj hinj b₁ b₂ hb hb₁ hb₂ x y hxy
    dsimp only at hxy
    split_ifs at hxy with hx1 hy1 hx2 hy2 hx3 hy3
    · exact hx1.trans hy1.symm
    · exact (hb (by exact hxy)).elim
    · exact (hb₁ y hxy).elim
    · exact (hb hxy.symm).elim
    · exact Option.some.inj (by simp_all)
    · exact (hb₂ y hxy).elim
    · exact (hb₁ x hxy.symm).elim
    · exact (hb₂ x hxy.symm).elim
    · exact hinj hxy
  have hinj₁ : Function.Injective injK₁ :=
    hinj_aux G₁.kq G₁.ka (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)
      (.inr 1) (.inr 2) (fun h ↦ by cases Sum.inr.inj h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h)
  have hinj₂ : Function.Injective injK₂ :=
    hinj_aux G₂.kq G₂.ka (Sum.inl ∘ Sum.inr) (Sum.inl_injective.comp Sum.inr_injective)
      (.inr 1) (.inr 2) (fun h ↦ by cases Sum.inr.inj h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h)
  let eΓ₁ : ∀ k, G₁.Γ k ≃ Γ' (injK₁ k) := fun k ↦
    if hq : k = G₁.kq then
      (Equiv.cast (by rw [hq])).trans (G₁.qA.trans (Equiv.cast (by simp [injK₁, hq, Γ'])))
    else if ha : G₁.ka = some k then
      (G₁.aA k ha).trans (Equiv.cast (by simp [injK₁, hq, ha, Γ']))
    else Equiv.cast (by simp [injK₁, hq, ha, Γ'])
  let eΓ₂ : ∀ k, G₂.Γ k ≃ Γ' (injK₂ k) := fun k ↦
    if hq : k = G₂.kq then
      (Equiv.cast (by rw [hq])).trans (G₂.qA.trans (Equiv.cast (by simp [injK₂, hq, Γ'])))
    else if ha : G₂.ka = some k then
      (G₂.aA k ha).trans (Equiv.cast (by simp [injK₂, hq, ha, Γ']))
    else Equiv.cast (by simp [injK₂, hq, ha, Γ'])
  let _ : Fintype (Γ' (injK₁ G₁.k₀)) := Fintype.ofEquiv _ (eΓ₁ G₁.k₀)
  let _ : Fintype (Γ' (injK₂ G₂.k₀)) := Fintype.ofEquiv _ (eΓ₂ G₂.k₀)
  let σ' := G₁.σ × G₂.σ × Option βΓ × Option (Γ' (injK₂ G₂.k₀))
  let v₀ : σ' := (G₁.v₀, G₂.v₀, none, none)
  let Λ' := (G₁.Λ ⊕ G₂.Λ) ⊕ Bool
  let injΛ₁ : G₁.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : G₂.Λ → Λ' := Sum.inl ∘ Sum.inr
  let trOut₁ : Γ' (injK₁ G₁.k₁) → βΓ := fun x ↦ G₁.outA ((eΓ₁ G₁.k₁).symm x)
  let trIn₂ : βΓ → Γ' (injK₂ G₂.k₀) := fun b ↦ eΓ₂ G₂.k₀ (G₂.inA.symm b)
  let m' : Λ' → BaseOracleStmt Γ' Λ' σ' (.inr 1) ka' := fun
    | .inl (.inl l) =>
      (G₁.m l).lift injK₁ eΓ₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2))
    | .inr false =>
      bTransfer (injK₁ G₁.k₁) (.inr 0) trOut₁
        (fun s ↦ s.2.2.1) (fun s o ↦ (s.1, s.2.1, o, s.2.2.2))
        (.inr false) (some (.inr true)) (sampleOpt βΓ)
    | .inr true =>
      bTransfer (.inr 0) (injK₂ G₂.k₀) trIn₂
        (fun s ↦ s.2.2.2) (fun s o ↦ (s.1, s.2.1, s.2.2.1, o))
        (.inr true) (some (injΛ₂ G₂.main)) (sampleOpt (Γ' (injK₂ G₂.k₀)))
    | .inl (.inr l) =>
      (G₂.m l).lift injK₂ eΓ₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
  have hka_eq : ka'.isSome = isFunc := by cases isFunc <;> rfl
  have hkq_ne : ka' ≠ some (.inr 1) := by
    cases isFunc <;> simp only [ka', Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.some.injEq]
    intro h; exact absurd (Sum.inr.inj h) (by decide)
  let aA' : ∀ k, ka' = some k → Γ' k ≃ Bool := fun k hk ↦
    Equiv.cast (by
      have hk2 : k = .inr 2 := by
        cases isFunc
        · simp [ka'] at hk
        · exact (Option.some.inj (by simpa [ka'] using hk)).symm
      subst hk2; rfl)
  have hka₁ : ka' = G₁.ka.map injK₁ := by
    cases h : G₁.ka with
    | none =>
      have h' : isFunc = false := by rw [← G₁.hka, h]; rfl
      simp [ka', h']
    | some k =>
      have h' : isFunc = true := by rw [← G₁.hka, h]; rfl
      have hne : k ≠ G₁.kq := fun hq ↦ G₁.hkq_ne_ka (by rw [h, hq])
      simp [ka', injK₁, h, h', hne]
  have hka₂ : ka' = G₂.ka.map injK₂ := by
    cases h : G₂.ka with
    | none =>
      have h' : isFunc = false := by rw [← G₂.hka, h]; rfl
      simp [ka', h']
    | some k =>
      have h' : isFunc = true := by rw [← G₂.hka, h]; rfl
      have hne : k ≠ G₂.kq := fun hq ↦ G₂.hkq_ne_ka (by rw [h, hq])
      simp [ka', injK₂, h, h', hne]
  have hq₁ : ∀ S, (liftStkMap injK₁ hinj₁ eΓ₁ S (.inr 1)).map (Equiv.refl Bool) =
      (S G₁.kq).map G₁.qA := fun S ↦ by
    have h1 : injK₁ G₁.kq = .inr 1 := by simp [injK₁]
    have h_eq : ∀ (k' : K') (hk' : injK₁ G₁.kq = k'),
        (liftStkMap injK₁ hinj₁ eΓ₁ S k').map (Equiv.cast (by rw [← hk', h1])) =
          (S G₁.kq).map G₁.qA := fun k' hk' ↦ by
      subst hk'; rw [liftStkMap_apply]; simp [eΓ₁]
    exact h_eq (.inr 1) h1
  have hq₂ : ∀ S, (liftStkMap injK₂ hinj₂ eΓ₂ S (.inr 1)).map (Equiv.refl Bool) =
      (S G₂.kq).map G₂.qA := fun S ↦ by
    have h1 : injK₂ G₂.kq = .inr 1 := by simp [injK₂]
    have h_eq : ∀ (k' : K') (hk' : injK₂ G₂.kq = k'),
        (liftStkMap injK₂ hinj₂ eΓ₂ S k').map (Equiv.cast (by rw [← hk', h1])) =
          (S G₂.kq).map G₂.qA := fun k' hk' ↦ by
      subst hk'; rw [liftStkMap_apply]; simp [eΓ₂]
    exact h_eq (.inr 1) h1
  have haA₁ : ∀ k (hk : G₁.ka = some k) (hk' : ka' = some (injK₁ k)) (b : Bool),
      (aA' (injK₁ k) hk').symm b = eΓ₁ k ((G₁.aA k hk).symm b) := fun k hk hk' b ↦ by
    have hne : k ≠ G₁.kq := fun hq ↦ G₁.hkq_ne_ka (by rw [hk, hq])
    have heq : injK₁ k = .inr 2 := by simp [injK₁, hne, hk]
    have h_eq : ∀ (k' : K') (h₁ : k' = .inr 2) (h₂ : ka' = some k') (b : Bool),
        (aA' k' h₂).symm b = Equiv.cast (by subst h₁; rfl) b := by
      rintro k' rfl h₂ b; rfl
    rw [h_eq (injK₁ k) heq hk' b]
    dsimp only [eΓ₁]; rw [dite_eq_right hne, dite_eq_left hk]
    simp [Equiv.cast_apply]
  have haA₂ : ∀ k (hk : G₂.ka = some k) (hk' : ka' = some (injK₂ k)) (b : Bool),
      (aA' (injK₂ k) hk').symm b = eΓ₂ k ((G₂.aA k hk).symm b) := fun k hk hk' b ↦ by
    have hne : k ≠ G₂.kq := fun hq ↦ G₂.hkq_ne_ka (by rw [hk, hq])
    have heq : injK₂ k = .inr 2 := by simp [injK₂, hne, hk]
    have h_eq : ∀ (k' : K') (h₁ : k' = .inr 2) (h₂ : ka' = some k') (b : Bool),
        (aA' k' h₂).symm b = Equiv.cast (by subst h₁; rfl) b := by
      rintro k' rfl h₂ b; rfl
    rw [h_eq (injK₂ k) heq hk' b]
    dsimp only [eΓ₂]; rw [dite_eq_right hne, dite_eq_left hk]
    simp [Equiv.cast_apply]
  have hne₁ : injK₁ G₁.k₁ ≠ .inr 0 := by dsimp only [injK₁]; split_ifs <;> intro h <;> cases h
  have hne₂ : (.inr 0 : K') ≠ injK₂ G₂.k₀ := by
    dsimp only [injK₂]; split_ifs <;> intro h <;> cases h
  let B₁ := G₁.outB
  let pTime : Polynomial ℕ := G₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + G₂.time.comp B₁
  refine
    { K := K', k₀ := injK₁ G₁.k₀, k₁ := injK₂ G₂.k₁, kq := .inr 1, ka := ka', hka := hka_eq,
      hkq_ne_ka := hkq_ne, Γ := Γ', qA := Equiv.refl Bool, aA := aA',
      Λ := Λ', main := injΛ₁ G₁.main, v₀ := v₀, m := m',
      inA := (eΓ₁ G₁.k₀).symm.trans G₁.inA, outA := (eΓ₂ G₂.k₁).symm.trans G₂.outA,
      time := pTime, outB := G₂.outB.comp B₁, len_out := fun a ↦ ?_, run := fun a ↦ ?_ }
  · exact (G₂.len_out (f a)).trans
      (by rw [Polynomial.eval_comp]; exact G₂.outB.monotone_eval_nat (G₁.len_out a))
  · let in₁ := (ea a).map G₁.inA.invFun; let mid := eb (f a)
    let out₁ := mid.map G₁.outA.invFun; let in₂ := mid.map G₂.inA.invFun
    let out₂ := (ec (g (f a))).map G₂.outA.invFun
    let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
    have h0₁ : liftStkMap injK₁ hinj₁ eΓ₁ (fun _ ↦ []) = emptyStk := by
      funext k'; by_cases hex : ∃ k, injK₁ k = k'
      · rcases hex with ⟨k, rfl⟩; rw [liftStkMap_apply, List.map_nil]
      · exact liftStkMap_of_not_mem injK₁ hinj₁ eΓ₁ _ fun k hk ↦ hex ⟨k, hk⟩
    have h0₂ : liftStkMap injK₂ hinj₂ eΓ₂ (fun _ ↦ []) = emptyStk := by
      funext k'; by_cases hex : ∃ k, injK₂ k = k'
      · rcases hex with ⟨k, rfl⟩; rw [liftStkMap_apply, List.map_nil]
      · exact liftStkMap_of_not_mem injK₂ hinj₂ eΓ₂ _ fun k hk ↦ hex ⟨k, hk⟩
    rcases G₁.run a with ⟨s₁, hs₁, hr₁⟩
    have hp₁ := BaseOracleStmt.iterate_lift Od Of G₁.qA (Equiv.refl Bool) G₁.aA aA' injK₁ eΓ₁
      injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2))
      (fun v ↦ (v, G₂.v₀, none, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (liftStkMap injK₁ hinj₁ eΓ₁) (liftStkMap_apply injK₁ hinj₁ eΓ₁)
      (liftStkMap_update injK₁ hinj₁ eΓ₁) hq₁ hka₁ haA₁ G₁.m m' (fun _ ↦ rfl) s₁ hr₁
    have hinit₁ : liftStkMap injK₁ hinj₁ eΓ₁
        (fun k ↦ @dite (List (G₁.Γ k)) (k = G₁.k₀) (G₁.KDecEq k G₁.k₀)
          (fun h ↦ h ▸ in₁) (fun _ ↦ [])) =
        fun k' ↦ @dite (List (Γ' k')) (k' = injK₁ G₁.k₀)
          ((inferInstance : DecidableEq K') k' (injK₁ G₁.k₀))
          (fun h ↦ h ▸ in₁.map (eΓ₁ G₁.k₀)) (fun _ ↦ []) :=
      liftStkMap_single injK₁ hinj₁ eΓ₁ G₁.k₀ in₁
    have hhalt₁ : liftStkMap injK₁ hinj₁ eΓ₁
        (fun k ↦ @dite (List (G₁.Γ k)) (k = G₁.k₁) (G₁.KDecEq k G₁.k₁)
          (fun h ↦ h ▸ out₁) (fun _ ↦ [])) =
        Function.update (Function.update emptyStk (injK₁ G₁.k₁) (out₁.map (eΓ₁ G₁.k₁)))
          (.inr 0) [] := by
      rw [liftStkMap_single injK₁ hinj₁ eΓ₁ G₁.k₁ out₁]
      funext k'; by_cases h0 : k' = .inr 0
      · subst h0; rw [Function.update_self]; simp [hne₁.symm]
      · rw [Function.update_of_ne h0]
        by_cases h1 : k' = injK₁ G₁.k₁
        · subst h1; simp
        · simp [h1, emptyStk]
    dsimp only [liftGCfg] at hp₁; rw [hinit₁, hhalt₁] at hp₁
    have hp_rev₁ := exists_iterate_bTransfer Od Of (Equiv.refl Bool) aA' m' (injK₁ G₁.k₁) (.inr 0)
      hne₁ trOut₁ (fun s ↦ s.2.2.1) (fun s o ↦ (s.1, s.2.1, o, s.2.2.2)) v₀
      (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ)
      sampleOpt_isSome rfl emptyStk (out₁.map (eΓ₁ G₁.k₁)) []
    have hout₁_map : (out₁.map (eΓ₁ G₁.k₁)).reverse.map trOut₁ ++ [] = mid.reverse := by
      simp [out₁, trOut₁, ← List.map_reverse, Equiv.invFun_as_coe, Function.comp_def]
    rw [hout₁_map] at hp_rev₁
    have hstk_mid :
        Function.update (Function.update emptyStk (injK₁ G₁.k₁) []) (.inr 0) mid.reverse =
        Function.update (Function.update emptyStk (.inr 0) mid.reverse) (injK₂ G₂.k₀) [] := by
      funext j; by_cases h0 : j = .inr 0
      · subst h0; simp [hne₂]
      · by_cases h2 : j = injK₂ G₂.k₀
        · subst h2; by_cases h1 : injK₂ G₂.k₀ = injK₁ G₁.k₁ <;> simp [h0, emptyStk]
        · by_cases h1 : j = injK₁ G₁.k₁ <;> simp [h0, h2, emptyStk]
    rw [hstk_mid] at hp_rev₁
    have hp_rev₂ := exists_iterate_bTransfer Od Of (Equiv.refl Bool) aA' m' (.inr 0)
      (injK₂ G₂.k₀) hne₂ trIn₂ (fun s ↦ s.2.2.2) (fun s o ↦ (s.1, s.2.1, s.2.2.1, o)) v₀
      (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ G₂.main))
      (sampleOpt (Γ' (injK₂ G₂.k₀))) sampleOpt_isSome rfl emptyStk
      (mid.reverse : List (Γ' (.inr 0))) []
    have hmid_map : mid.reverse.reverse.map trIn₂ ++ [] = in₂.map (eΓ₂ G₂.k₀) := by
      simp [in₂, trIn₂, Function.comp_def]
    rw [hmid_map] at hp_rev₂
    have hinit₂ :
        Function.update (Function.update emptyStk (.inr 0) []) (injK₂ G₂.k₀)
          (in₂.map (eΓ₂ G₂.k₀)) =
        liftStkMap injK₂ hinj₂ eΓ₂
          (fun k ↦ @dite (List (G₂.Γ k)) (k = G₂.k₀) (G₂.KDecEq k G₂.k₀)
            (fun h ↦ h ▸ in₂) (fun _ ↦ [])) := by
      rw [liftStkMap_single injK₂ hinj₂ eΓ₂ G₂.k₀ in₂]
      funext k'; by_cases h2 : k' = injK₂ G₂.k₀
      · subst h2; simp
      · by_cases h0 : k' = .inr 0
        · subst h0; simp [h2, emptyStk]
        · simp [h2, emptyStk]
    rw [hinit₂] at hp_rev₂
    rcases G₂.run (f a) with ⟨s₂, hs₂, hr₂⟩
    have hp₂ := BaseOracleStmt.iterate_lift Od Of G₂.qA (Equiv.refl Bool) G₂.aA aA' injK₂ eΓ₂
      injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
      (fun v ↦ (G₁.v₀, v, none, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (liftStkMap injK₂ hinj₂ eΓ₂) (liftStkMap_apply injK₂ hinj₂ eΓ₂)
      (liftStkMap_update injK₂ hinj₂ eΓ₂) hq₂ hka₂ haA₂ G₂.m m' (fun _ ↦ rfl) s₂ hr₂
    have hhalt₂ : liftStkMap injK₂ hinj₂ eΓ₂
        (fun k ↦ @dite (List (G₂.Γ k)) (k = G₂.k₁) (G₂.KDecEq k G₂.k₁)
          (fun h ↦ h ▸ out₂) (fun _ ↦ [])) =
        fun k' ↦ @dite (List (Γ' k')) (k' = injK₂ G₂.k₁)
          ((inferInstance : DecidableEq K') k' (injK₂ G₂.k₁))
          (fun h ↦ h ▸ (ec (g (f a))).map ((eΓ₂ G₂.k₁).symm.trans G₂.outA).invFun)
          (fun _ ↦ []) := by
      rw [liftStkMap_single injK₂ hinj₂ eΓ₂ G₂.k₁ out₂]
      funext k'; split_ifs with h'
      · subst h'; simp [out₂, Function.comp_def]
      · rfl
    dsimp only [liftGCfg] at hp₂; rw [hhalt₂] at hp₂
    have hinit_final :
        (fun k' ↦ @dite (List (Γ' k')) (k' = injK₁ G₁.k₀)
          ((inferInstance : DecidableEq K') k' (injK₁ G₁.k₀))
          (fun h ↦ h ▸ in₁.map (eΓ₁ G₁.k₀)) (fun _ ↦ [])) =
        (fun k' ↦ @dite (List (Γ' k')) (k' = injK₁ G₁.k₀)
          ((inferInstance : DecidableEq K') k' (injK₁ G₁.k₀))
          (fun h ↦ h ▸ (ea a).map ((eΓ₁ G₁.k₀).symm.trans G₁.inA).invFun) (fun _ ↦ [])) := by
      funext k'; split_ifs with h'
      · subst h'; simp [in₁, Function.comp_def]
      · rfl
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans ⟨s₁, hs₁, hp₁⟩ hp_rev₁)
      hp_rev₂) ⟨s₂, hs₂, hp₂⟩ with ⟨s, hs, hev⟩
    have hmid_len : mid.length ≤ B₁.eval (ea a).length := G₁.len_out a
    have ht2 : G₂.time.eval (eb (f a)).length ≤ (G₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact G₂.time.monotone_eval_nat hmid_len
    have hlen_out1 : (out₁.map (eΓ₁ G₁.k₁)).length = mid.length := by simp [out₁]
    have hlen_rev : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, ?_⟩
    · simp only [pTime, hlen_out1, hlen_rev, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C]; omega
    · simpa [hinit_final] using hev

end Turing
