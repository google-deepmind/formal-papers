module

public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin

import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Uniform Finite-Stack Micro-Step Compilation for `Turing.FinTM2`

Compiles any finite multi-stack Turing machine (`Turing.FinTM2`) into a uniform finite-alphabet
single-operation micro-machine (`Computability.MicroOp`, `Computability.microStep`,
`Computability.MicroCompiled`) in which every stack holds symbols from a single fixed finite type
`Fin C`, each micro-step performs at most one elementary stack or control operation (increasing any
stack length by at most `1`), and halted configurations (`none`) are sticky fixed points.

## Main declarations

- **Micro-machine semantics**: `Computability.MicroOp`, `Computability.MicroCfg`,
  `Computability.microStepCtrl`, `Computability.microStepStk`, `Computability.microReadHead`,
  `Computability.microStep`, `Computability.iterate_microStep_none`,
  `Computability.length_microStepStk_le`, `Computability.length_iterate_microStep_le`.
- **Statement decomposition & compilation**: `Computability.StmtPos`, `Computability.stmtDepth`,
  `Computability.compilePos`, `Computability.MicroCompiled`, `Computability.compileFinTM2`,
  `Computability.MicroCompiled.simulate_outputsInTime`.

## References

* Johan van Benthem, Balder ten Cate, Raoul Koudijs, *Local Dependence and Guarding*,
  arXiv:2206.06046 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open Turing StateTransition

/-! ### Section 1: Uniform Finite-Stack Micro-Machine Semantics -/

/-- Atomic single-stack micro-instruction of a uniform finite-stack machine. -/
inductive MicroOp (K PC σ Sym : Type) where
  /-- Push `f v` onto stack `k` and jump to `next`. -/
  | push (k : K) (f : σ → Sym) (next : PC)
  /-- Peek the top of stack `k`, update internal state via `f`, and jump to `next`. -/
  | peek (k : K) (f : σ → Option Sym → σ) (next : PC)
  /-- Pop the top of stack `k`, update internal state via `f`, and jump to `next`. -/
  | pop (k : K) (f : σ → Option Sym → σ) (next : PC)
  /-- Update internal state via `a` and jump to `next`. -/
  | load (a : σ → σ) (next : PC)
  /-- Branch on `c v` to `nextT` or `nextF`. -/
  | branch (c : σ → Bool) (nextT nextF : PC)
  /-- Computed jump to `l v`. -/
  | goto (l : σ → PC)
  /-- Enter the sticky halted control state `none`. -/
  | halt

/-- Configuration of a micro-machine: optional active micro-PC (`none` = halted), internal state,
and uniform-alphabet stacks. -/
abbrev MicroCfg (K PC σ Sym : Type) : Type := Option PC × σ × (K → List Sym)

/-- Control-state transition of `prog` given `(opc, v)` and the observed head symbol `hSym`. -/
def microStepCtrl {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym) :
    Option PC → σ → Option Sym → Option PC × σ
  | none, v, _ => (none, v)
  | some pc, v, hSym =>
    match prog pc with
    | .push _ _ next => (some next, v)
    | .peek _ f next => (some next, f v hSym)
    | .pop _ f next => (some next, f v hSym)
    | .load a next => (some next, a v)
    | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
    | .goto l => (some (l v), v)
    | .halt => (none, v)

/-- Definitional unfolding of `Computability.microStepCtrl`. -/
lemma microStepCtrl_def {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (v : σ) (hSym : Option Sym) :
    microStepCtrl prog opc v hSym =
      match opc with
      | none => (none, v)
      | some pc =>
        match prog pc with
        | .push _ _ next => (some next, v)
        | .peek _ f next => (some next, f v hSym)
        | .pop _ f next => (some next, f v hSym)
        | .load a next => (some next, a v)
        | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
        | .goto l => (some (l v), v)
        | .halt => (none, v) := by cases opc <;> rfl

/-- Stack-contents transition of `prog` on stack `k` given `(opc, v)` and current stack `L`. -/
def microStepStk {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (k : K) : Option PC → σ → List Sym → List Sym
  | none, _, L => L
  | some pc, v, L =>
    match prog pc with
    | .push k' f _ => if k' = k then f v :: L else L
    | .pop k' _ _ => if k' = k then L.tail else L
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L

/-- Definitional unfolding of `Computability.microStepStk`. -/
lemma microStepStk_def {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    microStepStk prog k opc v L =
      match opc with
      | none => L
      | some pc =>
        match prog pc with
        | .push k' f _ => if k' = k then f v :: L else L
        | .pop k' _ _ => if k' = k then L.tail else L
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L := by cases opc <;> rfl

/-- Head symbol read by `prog` at active micro-PC `opc` from stacks `S` (`none` if the instruction
reads no stack). -/
def microReadHead {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) : Option Sym :=
  match opc with
  | none => none
  | some pc =>
    match prog pc with
    | .peek k _ _ | .pop k _ _ => (S k).head?
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none

/-- Definitional unfolding of `Computability.microReadHead`. -/
lemma microReadHead_def {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) :
    microReadHead prog opc S =
      match opc with
      | none => none
      | some pc =>
        match prog pc with
        | .peek k _ _ | .pop k _ _ => (S k).head?
        | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none := rfl

/-- Single deterministic micro-step of `prog` (halted configurations are sticky fixed points). -/
def microStep {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (cfg : MicroCfg K PC σ Sym) : MicroCfg K PC σ Sym :=
  let ctrl := microStepCtrl prog cfg.1 cfg.2.1 (microReadHead prog cfg.1 cfg.2.2)
  (ctrl.1, ctrl.2, fun k ↦ microStepStk prog k cfg.1 cfg.2.1 (cfg.2.2 k))

/-- Definitional unfolding of `Computability.microStep`. -/
lemma microStep_def {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (cfg : MicroCfg K PC σ Sym) :
    microStep prog cfg =
      let ctrl := microStepCtrl prog cfg.1 cfg.2.1 (microReadHead prog cfg.1 cfg.2.2)
      (ctrl.1, ctrl.2, fun k ↦ microStepStk prog k cfg.1 cfg.2.1 (cfg.2.2 k)) := rfl

/-- Halted configurations are fixed points of `microStep`. -/
@[simp, grind =] theorem microStep_none {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (v : σ) (S : K → List Sym) :
    microStep prog (none, v, S) = (none, v, S) := rfl

/-- Halted configurations remain fixed under arbitrary iteration of `microStep`. -/
@[simp, grind =] theorem iterate_microStep_none {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (v : σ) (S : K → List Sym) (t : ℕ) :
    (microStep prog)^[t] (none, v, S) = (none, v, S) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, microStep_none, ih]

/-- A single micro-step increases the length of any stack by at most `1`. -/
theorem length_microStepStk_le {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    (microStepStk prog k opc v L).length ≤ L.length + 1 := by
  cases opc with
  | none => simp [microStepStk]
  | some pc =>
    dsimp only [microStepStk]
    cases hpc : prog pc with
    | push k' f _ => by_cases h : k' = k <;> simp [h]
    | pop k' _ _ =>
      by_cases h : k' = k
      · simp [h]; have := List.length_tail (l := L); omega
      · simp [h]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp

/-- Iterating `microStep` for `t` steps increases every stack's length by at most `t`. -/
theorem length_iterate_microStep_le {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (cfg : MicroCfg K PC σ Sym) (t : ℕ) (k : K) :
    (((microStep prog)^[t] cfg).2.2 k).length ≤ (cfg.2.2 k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (length_microStepStk_le prog k _ _ _).trans (by omega)

/-! ### Section 2: Statement Decomposition into Atomic Micro-Instructions -/

/-- Positions (sub-statement addresses) inside a `Turing.TM2.Stmt` syntax tree. -/
inductive StmtPos {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Type
  /-- The root of the statement `q`. -/
  | here (q : TM2.Stmt Γ Λ σ) : StmtPos q
  /-- A position inside the continuation of `TM2.Stmt.push`. -/
  | push {k f q} : StmtPos q → StmtPos (.push k f q)
  /-- A position inside the continuation of `TM2.Stmt.peek`. -/
  | peek {k f q} : StmtPos q → StmtPos (.peek k f q)
  /-- A position inside the continuation of `TM2.Stmt.pop`. -/
  | pop {k f q} : StmtPos q → StmtPos (.pop k f q)
  /-- A position inside the continuation of `TM2.Stmt.load`. -/
  | load {a q} : StmtPos q → StmtPos (.load a q)
  /-- A position inside the true arm of `TM2.Stmt.branch`. -/
  | branchL {c q₁ q₂} : StmtPos q₁ → StmtPos (.branch c q₁ q₂)
  /-- A position inside the false arm of `TM2.Stmt.branch`. -/
  | branchR {c q₁ q₂} : StmtPos q₂ → StmtPos (.branch c q₁ q₂)

/-- Every `TM2.Stmt` has finitely many sub-statement positions. -/
noncomputable instance instFintypeStmtPos {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : Fintype (StmtPos q) := by
  induction q with
  | push k f q ih =>
    let e : StmtPos (.push k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .push p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .push p
        left_inv := fun | .here _ => rfl | .push _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | peek k f q ih =>
    let e : StmtPos (.peek k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .peek p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .peek p
        left_inv := fun | .here _ => rfl | .peek _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | pop k f q ih =>
    let e : StmtPos (.pop k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .pop p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .pop p
        left_inv := fun | .here _ => rfl | .pop _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | load a q ih =>
    let e : StmtPos (.load a q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .load p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .load p
        left_inv := fun | .here _ => rfl | .load _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | branch c q₁ q₂ ih₁ ih₂ =>
    let e : StmtPos (.branch c q₁ q₂) ≃ Unit ⊕ (StmtPos q₁ ⊕ StmtPos q₂) :=
      { toFun := fun
          | .here _ => .inl ()
          | .branchL p => .inr (.inl p)
          | .branchR p => .inr (.inr p)
        invFun := fun
          | .inl () => .here _
          | .inr (.inl p) => .branchL p
          | .inr (.inr p) => .branchR p
        left_inv := fun | .here _ => rfl | .branchL _ => rfl | .branchR _ => rfl
        right_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
    exact Fintype.ofEquiv _ e.symm
  | goto l =>
    let e : StmtPos (.goto (Γ := Γ) l) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm
  | halt =>
    let e : StmtPos (TM2.Stmt.halt (Γ := Γ) (Λ := Λ) (σ := σ)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm

/-- Maximum micro-step depth (longest root-to-leaf path) of a `Turing.TM2.Stmt`. -/
def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ | .halt => 1

/-- Definitional unfolding of `Computability.stmtDepth`. -/
lemma stmtDepth_def {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    stmtDepth q =
      match q with
      | .push _ _ q' | .peek _ _ q' | .pop _ _ q' | .load _ q' => stmtDepth q' + 1
      | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
      | .goto _ | .halt => 1 := by cases q <;> rfl

/-- Every `TM2.Stmt` has `stmtDepth` at least `1`. -/
lemma one_le_stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ stmtDepth q := by cases q <;> simp [stmtDepth]

/-- Compiles a sub-statement position `p : StmtPos q` into a single `MicroOp`. -/
def compilePos {K Λ σ Sym PC : Type} (entry : Λ → PC) :
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) → (StmtPos q → PC) → StmtPos q → MicroOp K PC σ Sym
  | .push k f q, emb, .here _ => .push k f (emb (.push (.here q)))
  | .push _ _ q, emb, .push p => compilePos entry q (emb ∘ .push) p
  | .peek k f q, emb, .here _ => .peek k f (emb (.peek (.here q)))
  | .peek _ _ q, emb, .peek p => compilePos entry q (emb ∘ .peek) p
  | .pop k f q, emb, .here _ => .pop k f (emb (.pop (.here q)))
  | .pop _ _ q, emb, .pop p => compilePos entry q (emb ∘ .pop) p
  | .load a q, emb, .here _ => .load a (emb (.load (.here q)))
  | .load _ q, emb, .load p => compilePos entry q (emb ∘ .load) p
  | .branch c q₁ q₂, emb, .here _ =>
      .branch c (emb (.branchL (.here q₁))) (emb (.branchR (.here q₂)))
  | .branch _ q₁ _, emb, .branchL p => compilePos entry q₁ (emb ∘ .branchL) p
  | .branch _ _ q₂, emb, .branchR p => compilePos entry q₂ (emb ∘ .branchR) p
  | .goto l, _, .here _ => .goto (entry ∘ l)
  | .halt, _, .here _ => .halt

private lemma microStep_compilePos {K Λ σ Sym PC : Type} [DecidableEq K]
    (entry : Λ → PC) (prog : PC → MicroOp K PC σ Sym)
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : StmtPos q → PC)
    (hprog : ∀ p, prog (emb p) = compilePos entry q emb p)
    (v : σ) (S : K → List Sym) :
    ∃ d, 1 ≤ d ∧ d ≤ stmtDepth q ∧
      (microStep prog)^[d] (some (emb (.here q)), v, S) =
        let res := TM2.stepAux q v S
        (res.l.map entry, res.var, res.stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    have h0 : microStep prog (some (emb (.here (.push k f q))), v, S) =
        (some (emb (.push (.here q))), v, Function.update S k (f v :: S k)) := by
      simp only [microStep, microStepCtrl, hprog (.here _), compilePos]
      congr 1; congr 1; funext k'
      simp only [microStepStk, hprog (.here _), compilePos]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (Function.update S k (f v :: S k))
      with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | peek k f q ih =>
    have h0 : microStep prog (some (emb (.here (.peek k f q))), v, S) =
        (some (emb (.peek (.here q))), f v (S k).head?, S) := by
      simp [microStep, microStepCtrl, microReadHead, microStepStk, hprog (.here _), compilePos]
    rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | pop k f q ih =>
    have h0 : microStep prog (some (emb (.here (.pop k f q))), v, S) =
        (some (emb (.pop (.here q))), f v (S k).head?, Function.update S k (S k).tail) := by
      simp only [microStep, microStepCtrl, microReadHead, hprog (.here _), compilePos]
      congr 1; congr 1; funext k'
      simp only [microStepStk, hprog (.here _), compilePos]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
      (Function.update S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | load a q ih =>
    have h0 : microStep prog (some (emb (.here (.load a q))), v, S) =
        (some (emb (.load (.here q))), a v, S) := by
      simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos]
    rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchR (.here q₂))), v, S) := by
        simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, hcv]
      rcases ih₂ (emb ∘ .branchR) (fun p ↦ hprog (.branchR p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchL (.here q₁))), v, S) := by
        simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, hcv]
      rcases ih₁ (emb ∘ .branchL) (fun p ↦ hprog (.branchL p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
  | goto l =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, TM2.stepAux]
  | halt =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, TM2.stepAux]

/-! ### Section 3: Uniform-Alphabet Normalization and `compileFinTM2` -/

section UniformNormalization

/-- Total syntactic count of `.push` sub-statements occurring inside a `TM2.Stmt`. -/
def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushCount q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => stmtPushCount q₁ + stmtPushCount q₂
  | .goto _ | .halt => 0

/-- Evaluates the `i`-th syntactic `.push` site of `q` at internal state `s` on stack `k`. -/
def stmtPushLookup {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (stmtPushCount q) → σ → Option (Γ k)
  | .push k' f q, i, s =>
    Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ stmtPushLookup k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => stmtPushLookup k q i s
  | .branch _ q₁ q₂, i, s =>
    Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ stmtPushLookup k q₁ j s) (fun j ↦ stmtPushLookup k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

/-- Finite syntactic alphabet indexing initial `k₀` symbols and all `(label, pushSite, state)`
pushable tokens of a `FinTM2`. -/
abbrev RawSym (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (stmtPushCount (tm.m l)) × tm.σ)

/-- Finite-type instance for `RawSym tm`. -/
instance instFintypeRawSym (tm : FinTM2) : Fintype (RawSym tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

/-- Decodes a uniform symbol `RawSym tm` into the typed stack alphabet `Option (tm.Γ k)`. -/
def evalRawSym (tm : FinTM2) (k : tm.K) : RawSym tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; stmtPushLookup k (tm.m l) idx s

/-- Translates a `TM2.Stmt` over heterogeneous alphabets `Γ` into a statement over the uniform
`Fin C` stack alphabet. -/
def compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (stmtPushCount q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
  | .push k _ q, mkC =>
    .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (compileStmtUni eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtUni eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtUni eK eΛ eσ ev q mkC)
  | .load a q, mkC =>
    .load (fun sv ↦ eσ (a (eσ.symm sv))) (compileStmtUni eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC =>
    .branch (fun sv ↦ c (eσ.symm sv))
      (compileStmtUni eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (compileStmtUni eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
  | .halt, _ => .halt

/-- Projects a uniform `Fin`-indexed `TM2.Cfg` back to the heterogeneous `TM2.Cfg Γ Λ σ`. -/
def decodeUniCfg {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (u : TM2.Cfg (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : TM2.Cfg Γ Λ σ :=
  ⟨u.l.map eΛ.symm, eσ.symm u.var, fun k ↦ (u.stk (eK k)).filterMap (ev k)⟩

end UniformNormalization

private lemma stepAux_compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (stmtPushCount q) × σ → Fin C)
    (hmk : ∀ (i : Fin (stmtPushCount q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = stmtPushLookup k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S).stk (eK k) →
      (ev k c).isSome) ∧
    decodeUniCfg eK eΛ eσ ev (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [stmtPushLookup] using hmk (Fin.last (stmtPushCount q)) (eσ.symm v) k
    have hS' : ∀ k' c,
        c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (stmtPushCount q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (stmtPushCount q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          stmtPushLookup k' q j s := fun j s k' ↦ by
      simpa [stmtPushLookup] using hmk j.castSucc s k'
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [htail]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [compileStmtUni, TM2.stepAux]
    cases hc : c (eσ.symm v)
    · dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.natAdd (stmtPushCount q₁) j) s k'
    · dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.castAdd (stmtPushCount q₂) j) s k'
  | goto _ | halt => exact ⟨hS, by simp [compileStmtUni, TM2.stepAux, decodeUniCfg]⟩

/-- Bundled uniform finite-stack micro-machine compiled from a `Turing.FinTM2`. -/
structure MicroCompiled (tm : FinTM2) where
  /-- Number of stacks (`Fin nK`). -/
  nK : ℕ
  /-- Number of active micro-PCs (`Fin nPC`). -/
  nPC : ℕ
  /-- Number of internal states (`Fin nσ`). -/
  nσ : ℕ
  /-- Size of the uniform symbol alphabet (`Fin C`). -/
  C : ℕ
  /-- Stack index equivalence `tm.K ≃ Fin nK`. -/
  eK : tm.K ≃ Fin nK
  /-- Evaluation of uniform symbols into each stack's original alphabet. -/
  ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)
  /-- Injection of input-stack symbols `tm.Γ tm.k₀` into `Fin C`. -/
  inSym : tm.Γ tm.k₀ → Fin C
  /-- `ev tm.k₀` inverts `inSym`. -/
  inSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a
  /-- `inSym` is injective. -/
  inSym_injective : Function.Injective inSym
  /-- Initial active micro-PC corresponding to `tm.main`. -/
  pcMain : Fin nPC
  /-- Initial internal state corresponding to `tm.initialState`. -/
  vInit : Fin nσ
  /-- Micro-instruction table. -/
  prog : Fin nPC → MicroOp (Fin nK) (Fin nPC) (Fin nσ) (Fin C)
  /-- Upper bound on the number of micro-steps per macro-step of `tm`. -/
  maxDepth : ℕ
  /-- `maxDepth` is strictly positive. -/
  maxDepth_pos : 0 < maxDepth
  /-- Simulation soundness: if `tm` outputs `L'` from `L` in at most `T` macro-steps, then after
  `maxDepth * T` micro-steps from `initMicro L`, the micro-machine is halted and the top of stack
  `eK tm.k₁` evaluates under `ev tm.k₁` to `L'.head?`. -/
  simulate_outputsInTime :
    ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
      TM2OutputsInTime tm L (some L') T →
        let initCfg : MicroCfg (Fin nK) (Fin nPC) (Fin nσ) (Fin C) :=
          (some pcMain, vInit, fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
        let res := (microStep prog)^[maxDepth * T] initCfg
        res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?

/-- Initial micro-machine configuration for input list `L : List (tm.Γ tm.k₀)`. -/
def MicroCompiled.initMicro {tm : FinTM2} (M : MicroCompiled tm) (L : List (tm.Γ tm.k₀)) :
    MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
  (some M.pcMain, M.vInit, fun k ↦ if k = M.eK tm.k₀ then L.map M.inSym else [])

/-- Definitional unfolding of `Computability.MicroCompiled.initMicro`. -/
lemma MicroCompiled.initMicro_def {tm : FinTM2} (M : MicroCompiled tm) (L : List (tm.Γ tm.k₀)) :
    M.initMicro L =
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK tm.k₀ then L.map M.inSym else []) := rfl

private lemma compileFinTM2_sim {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
    {T : ℕ} (hout : TM2OutputsInTime tm L (some L') T) :
    let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
    let _ := tm.σFin; let _ := tm.Γk₀Fin
    let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
    let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
    let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
    let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
    let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
    let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
    let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
    let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
      fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
        (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
    let PC := Σ l : Fin nΛ, StmtPos (mUni l)
    let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
    let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
    let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      fun pc ↦
        let node := ePC.symm pc
        compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
    let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
    let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
    let initCfg : MicroCfg (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      (some (entry (eΛ tm.main)), eσ tm.initialState,
        fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
    let res := (microStep prog)^[maxDepth * T] initCfg
    res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head? := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (Finset.mem_univ l)
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a := fun a ↦ by simp [ev, inSym, evalRawSym]
  have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S : Fin nK → List (Fin C)),
      (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
      (flip bind tm.step)^[s] (some (decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩)) =
        some (haltList tm L') →
      ∃ d ≤ maxDepth * s,
        let res := (microStep prog)^[d] (ol.map entry, v, S)
        res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
          (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := by
    intro s; induction s with
    | zero =>
      intro ol v S hS h0
      have hcfg : decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := Option.some.inj h0
      cases ol with
      | none =>
        refine ⟨0, Nat.zero_le _, rfl, hS, ?_⟩
        simpa [decodeUniCfg, haltList] using
          congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
      | some l =>
        have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
        simp [decodeUniCfg, haltList] at hl
    | succ s ih =>
      intro ol v S hS hst
      cases ol with
      | none =>
        rw [Function.iterate_succ_apply] at hst
        have hs0 : flip bind tm.step (some (decodeUniCfg eK eΛ eσ ev ⟨none, v, S⟩)) = none := rfl
        rw [hs0, iterate_bind_none] at hst; cases hst
      | some l =>
        have hmk : ∀ (i : Fin (stmtPushCount (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
            ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = stmtPushLookup k (tm.m (eΛ.symm l)) i st :=
          fun _ _ _ ↦ by simp [ev, evalRawSym]
        have ⟨hinv, hdec⟩ := stepAux_compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
        have hs1 : tm.step (decodeUniCfg eK eΛ eσ ev ⟨some l, v, S⟩) =
            some (decodeUniCfg eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
          change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
            (fun k ↦ (S (eK k)).filterMap (ev k))) = _
          exact congrArg some hdec.symm
        rw [iterate_bind_some_step tm.step s hs1] at hst
        have hprog_l : ∀ p : StmtPos (mUni l),
            prog (ePC ⟨l, p⟩) = compilePos entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
          dsimp only [prog]; rw [Equiv.symm_apply_apply]
        obtain ⟨d₁, _, hd₁, hmicro₁⟩ := microStep_compilePos entry prog (mUni l)
          (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
        set nxt := TM2.stepAux (mUni l) v S
        obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
        refine ⟨d₁ + d₂, ?_, ?_⟩
        · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
          rw [Nat.mul_succ]; omega
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (microStep prog)^[d₁] (Option.map entry (some l), v, S) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          dsimp only; rw [hmicro₁']; exact hres
  let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map inSym else []
  have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
    dsimp only [initS] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [ite_eq_left rfl] at hc
      rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
    · rw [ite_eq_right (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
      initList tm L := by
    refine cfg_ext (by simp [decodeUniCfg, initList]) (by simp [decodeUniCfg, initList]) fun k ↦ ?_
    dsimp only [decodeUniCfg, initS]
    by_cases hk : k = tm.k₀
    · subst hk; rw [ite_eq_left rfl, List.filterMap_map]
      have hflt : L.filterMap (ev tm.k₀ ∘ inSym) = L := by
        have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ inSym) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
        exact hgo L
      rw [hflt]; simp [initList]
    · rw [ite_eq_right (eK.injective.ne hk), List.filterMap_nil]; simp [initList, hk]
  have hout_eq : (flip bind tm.step)^[hout.steps]
      (some (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
      some (haltList tm L') := by
    rw [hinit_dec]; exact hout.evals_in_steps
  obtain ⟨d, hd, hpc_none, hres_inv, hres_flt⟩ :=
    hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
  change ((microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).1 = none
    at hpc_none
  change ∀ (k : tm.K), ∀ c ∈ ((microStep prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK k), (ev k c).isSome = true
    at hres_inv
  change (((microStep prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁) =
    L' at hres_flt
  have hdT : d ≤ maxDepth * T := hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m)
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hdT
  dsimp only
  have hres_eq :
      (microStep prog)^[maxDepth * T] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) =
        (microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) := by
    rw [hrem, Nat.add_comm d rem, Function.iterate_add_apply]
    rcases hr : (microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)
      with ⟨opc, v, S⟩
    rw [hr] at hpc_none; dsimp only at hpc_none; subst hpc_none
    exact iterate_microStep_none prog v S rem
  rw [hres_eq]
  refine ⟨hpc_none, ?_⟩
  rw [← hres_flt]
  rcases hSk : ((microStep prog)^[d]
      (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
  · simp
  · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
    rcases hev : ev tm.k₁ c with _ | x
    · rw [hev] at hc; cases hc
    · simp only [List.head?_cons, Option.bind_some, List.filterMap_cons_some hev]
      exact hev

/-- Compiles any `tm : Turing.FinTM2` into a uniform finite-stack `MicroCompiled tm`. -/
noncomputable def compileFinTM2 (tm : FinTM2) : MicroCompiled tm :=
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (Finset.mem_univ l)
  have hDepth_pos : 0 < maxDepth := by
    have h1 := one_le_stmtDepth (mUni (eΛ tm.main))
    have h2 := hDepth_ge (eΛ tm.main); omega
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  { nK := nK, nPC := Fintype.card PC, nσ := nσ, C := C, eK := eK, ev := ev,
    inSym := inSym,
    inSym_ev := fun a ↦ by simp [ev, inSym, evalRawSym],
    inSym_injective := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
    pcMain := entry (eΛ tm.main), vInit := eσ tm.initialState, prog := prog,
    maxDepth := maxDepth, maxDepth_pos := hDepth_pos,
    simulate_outputsInTime := fun hout ↦ by exact compileFinTM2_sim hout }

end Computability
