/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Encodable.Basic
public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage

/-!
# First-Order Arithmetic Syntax, Semantics, and Gödel Coding

This module develops well-scoped first-order arithmetic over the signature `{0, S, +, *, ≤}`
(`ArithTerm`, `ArithFormula`, `ArithSentence`), evaluation in the standard model `ℕ`
(`ArithTerm.eval`, `ArithFormula.Holds`, `ArithSentence.TrueInNat`), and explicit injective Gödel
numbering (`encodeTerm`, `encodeFormula`, `godelCode`) with fuel-bounded total decoders
(`ofNatTerm`, `ofNatFormula`) under standard Lean axioms.

## Main definitions

- `PaperLib.Logic.Arithmetic.ArithTerm`, `PaperLib.Logic.Arithmetic.ArithFormula`,
  `PaperLib.Logic.Arithmetic.ArithSentence`: well-scoped first-order arithmetic terms, formulas,
  and closed sentences.
- `PaperLib.Logic.Arithmetic.ArithTerm.eval`, `PaperLib.Logic.Arithmetic.ArithFormula.Holds`,
  `PaperLib.Logic.Arithmetic.ArithSentence.TrueInNat`: standard-model semantics in `ℕ`.
- `PaperLib.Logic.Arithmetic.encodeTerm`, `PaperLib.Logic.Arithmetic.encodeFormula`,
  `PaperLib.Logic.Arithmetic.godelCode`: injective Gödel coding into `ℕ`.

## Main results

- `PaperLib.Logic.Arithmetic.ArithFormula.holds_subst`: simultaneous substitution lemma.
- `PaperLib.Logic.Arithmetic.encodeTerm_injective`,
  `PaperLib.Logic.Arithmetic.encodeFormula_injective`,
  `PaperLib.Logic.Arithmetic.godelCode_injective`: injectivity of Gödel coding.

## References

- R. Kaye, *Models of Peano Arithmetic*, Oxford Logic Guides **15**, Clarendon Press, Oxford,
  1991, ISBN 978-0-19-853213-2.
- P. Hájek and P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in Mathematical
  Logic, Springer-Verlag, Berlin, 1993, doi:10.1007/978-3-662-22156-3.
- G. S. Boolos, J. P. Burgess, and R. C. Jeffrey, *Computability and Logic*, 5th ed., Cambridge
  University Press, 2007, doi:10.1017/CBO9780511804076.
* W. Ackermann (1937), Die Widerspruchsfreiheit der allgemeinen Mengenlehre, Math. Ann. 114,
  305-315 — Ackermann bit-coding of hereditarily finite sets missing from
  AckermannUniformEncoding.lean.
* P. Elias (1975), Universal codeword sets and representations of the integers, IEEE Trans.
  Inform. Theory 21(2), 194-203 — Elias gamma and delta prefix codes missing from
  AckermannUniformEncoding.lean.
* K. Gödel (1931), Über formal unentscheidbare Sätze der Principia Mathematica und verwandter
  Systeme I, Monatsh. Math. Phys. 38, 173-198.
* Related mechanization: Coq: R. O'Connor (2005), Essential Incompleteness of Arithmetic
  Verified by Coq, TPHOLs 2005 (related formalization of representability and Gödel's first
  incompleteness theorem)
* Related mechanization: Isabelle/HOL: L. C. Paulson (2015), A Mechanised Proof of Gödel's
  Incompleteness Theorems Using Nominal Isabelle, J. Autom. Reasoning 55 / AFP
  HereditarilyFinite & Incompleteness.
* Angshul Majumdar, *Universal NP-Hardness of Clustering under General Utilities*,
  arXiv:2603.00210 (2026) (source licensed under CC BY 4.0).

## Tags

first-order arithmetic, Gödel numbering, standard model, substitution
-/

public section

namespace PaperLib.Logic.Arithmetic

/-! ### 1. Well-Scoped Terms and Formulas of First-Order Arithmetic -/

/-- Well-scoped first-order arithmetic terms in `n` free variables (`Fin n`). -/
inductive ArithTerm : ℕ → Type
  | var {n : ℕ} : Fin n → ArithTerm n
  | zero {n : ℕ} : ArithTerm n
  | succ {n : ℕ} : ArithTerm n → ArithTerm n
  | add {n : ℕ} : ArithTerm n → ArithTerm n → ArithTerm n
  | mul {n : ℕ} : ArithTerm n → ArithTerm n → ArithTerm n
  deriving DecidableEq, Repr

namespace ArithTerm

/-- Standard numeral `S^k(0)` in `n` free variables. -/
@[expose]
def numeral {n : ℕ} : ℕ → ArithTerm n
  | 0 => .zero
  | k + 1 => .succ (numeral k)

/-- Numeral `0` is `ArithTerm.zero`. -/
theorem numeral_zero {n : ℕ} : numeral (n := n) 0 = .zero := rfl

/-- Numeral `k + 1` is `.succ (numeral k)`. -/
theorem numeral_succ {n : ℕ} (k : ℕ) : numeral (n := n) (k + 1) = .succ (numeral k) := rfl

/-- Variable renaming along `ρ : Fin m → Fin n`. -/
@[expose]
def rename {m n : ℕ} (ρ : Fin m → Fin n) : ArithTerm m → ArithTerm n
  | .var i => .var (ρ i)
  | .zero => .zero
  | .succ t => .succ (rename ρ t)
  | .add t₁ t₂ => .add (rename ρ t₁) (rename ρ t₂)
  | .mul t₁ t₂ => .mul (rename ρ t₁) (rename ρ t₂)

@[simp]
theorem rename_var {m n : ℕ} (ρ : Fin m → Fin n) (i : Fin m) : (var i).rename ρ = .var (ρ i) := rfl

@[simp]
theorem rename_zero {m n : ℕ} (ρ : Fin m → Fin n) : (zero : ArithTerm m).rename ρ = .zero := rfl

@[simp]
theorem rename_succ {m n : ℕ} (ρ : Fin m → Fin n) (t : ArithTerm m) :
    (succ t).rename ρ = .succ (t.rename ρ) := rfl

@[simp]
theorem rename_add {m n : ℕ} (ρ : Fin m → Fin n) (t₁ t₂ : ArithTerm m) :
    (add t₁ t₂).rename ρ = .add (t₁.rename ρ) (t₂.rename ρ) := rfl

@[simp]
theorem rename_mul {m n : ℕ} (ρ : Fin m → Fin n) (t₁ t₂ : ArithTerm m) :
    (mul t₁ t₂).rename ρ = .mul (t₁.rename ρ) (t₂.rename ρ) := rfl

/-- Shift all free variables of a term up by one (`Fin n → Fin (n + 1)`). -/
@[expose]
def weaken {n : ℕ} (t : ArithTerm n) : ArithTerm (n + 1) :=
  t.rename Fin.succ

/-- `weaken` is variable renaming along `Fin.succ`. -/
theorem weaken_eq_rename {n : ℕ} (t : ArithTerm n) : t.weaken = t.rename Fin.succ := rfl

@[simp]
theorem weaken_var {n : ℕ} (i : Fin n) : (var i).weaken = .var i.succ := rfl

@[simp]
theorem weaken_zero {n : ℕ} : (zero : ArithTerm n).weaken = .zero := rfl

@[simp]
theorem weaken_succ {n : ℕ} (t : ArithTerm n) : (succ t).weaken = .succ t.weaken := rfl

@[simp]
theorem weaken_add {n : ℕ} (t₁ t₂ : ArithTerm n) :
    (add t₁ t₂).weaken = .add t₁.weaken t₂.weaken := rfl

@[simp]
theorem weaken_mul {n : ℕ} (t₁ t₂ : ArithTerm n) :
    (mul t₁ t₂).weaken = .mul t₁.weaken t₂.weaken := rfl

/-- Simultaneous term substitution along `σ : Fin m → ArithTerm n`. -/
@[expose]
def subst {m n : ℕ} (σ : Fin m → ArithTerm n) : ArithTerm m → ArithTerm n
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (subst σ t)
  | .add t₁ t₂ => .add (subst σ t₁) (subst σ t₂)
  | .mul t₁ t₂ => .mul (subst σ t₁) (subst σ t₂)

@[simp]
theorem subst_var {m n : ℕ} (σ : Fin m → ArithTerm n) (i : Fin m) : (var i).subst σ = σ i := rfl

@[simp]
theorem subst_zero {m n : ℕ} (σ : Fin m → ArithTerm n) :
    (zero : ArithTerm m).subst σ = .zero := rfl

@[simp]
theorem subst_succ {m n : ℕ} (σ : Fin m → ArithTerm n) (t : ArithTerm m) :
    (succ t).subst σ = .succ (t.subst σ) := rfl

@[simp]
theorem subst_add {m n : ℕ} (σ : Fin m → ArithTerm n) (t₁ t₂ : ArithTerm m) :
    (add t₁ t₂).subst σ = .add (t₁.subst σ) (t₂.subst σ) := rfl

@[simp]
theorem subst_mul {m n : ℕ} (σ : Fin m → ArithTerm n) (t₁ t₂ : ArithTerm m) :
    (mul t₁ t₂).subst σ = .mul (t₁.subst σ) (t₂.subst σ) := rfl

/-- Lift a substitution `σ : Fin m → ArithTerm n` under a quantifier binder. -/
@[expose]
def liftSubst {m n : ℕ} (σ : Fin m → ArithTerm n) : Fin (m + 1) → ArithTerm (n + 1) :=
  Fin.cases (.var 0) (fun i ↦ (σ i).weaken)

@[simp]
theorem liftSubst_zero {m n : ℕ} (σ : Fin m → ArithTerm n) : liftSubst σ 0 = .var 0 := rfl

@[simp]
theorem liftSubst_succ {m n : ℕ} (σ : Fin m → ArithTerm n) (i : Fin m) :
    liftSubst σ i.succ = (σ i).weaken := rfl

/-- Substitute `t : ArithTerm n` for variable `0 : Fin (n + 1)`. -/
@[expose]
def subst0 {n : ℕ} (s : ArithTerm (n + 1)) (t : ArithTerm n) : ArithTerm n :=
  s.subst (Fin.cases t ArithTerm.var)

/-- Single-variable term substitution `subst0` expressed via `subst`. -/
theorem subst0_eq_subst {n : ℕ} (s : ArithTerm (n + 1)) (t : ArithTerm n) :
    s.subst0 t = s.subst (Fin.cases t ArithTerm.var) := rfl

/-- Substitute closed numerals for all free variables of a term. -/
@[expose]
def substNumeral {n : ℕ} (env : Fin n → ℕ) (t : ArithTerm n) : ArithTerm 0 :=
  t.subst (fun i ↦ numeral (env i))

/-- Numeral term substitution `substNumeral` expressed via `subst`. -/
theorem substNumeral_eq_subst {n : ℕ} (env : Fin n → ℕ) (t : ArithTerm n) :
    t.substNumeral env = t.subst (fun i ↦ numeral (env i)) := rfl

@[simp]
theorem substNumeral_var {n : ℕ} (env : Fin n → ℕ) (i : Fin n) :
    (var i).substNumeral env = numeral (env i) := rfl

@[simp]
theorem substNumeral_zero_term {n : ℕ} (env : Fin n → ℕ) :
    (zero : ArithTerm n).substNumeral env = .zero := rfl

@[simp]
theorem substNumeral_succ {n : ℕ} (env : Fin n → ℕ) (t : ArithTerm n) :
    (succ t).substNumeral env = .succ (t.substNumeral env) := rfl

@[simp]
theorem substNumeral_add {n : ℕ} (env : Fin n → ℕ) (t₁ t₂ : ArithTerm n) :
    (add t₁ t₂).substNumeral env = .add (t₁.substNumeral env) (t₂.substNumeral env) := rfl

@[simp]
theorem substNumeral_mul {n : ℕ} (env : Fin n → ℕ) (t₁ t₂ : ArithTerm n) :
    (mul t₁ t₂).substNumeral env = .mul (t₁.substNumeral env) (t₂.substNumeral env) := rfl

/-- Evaluate a term in `ℕ` under variable assignment `env : Fin n → ℕ`. -/
@[expose]
def eval {n : ℕ} (env : Fin n → ℕ) : ArithTerm n → ℕ
  | .var i => env i
  | .zero => 0
  | .succ t => eval env t + 1
  | .add t₁ t₂ => eval env t₁ + eval env t₂
  | .mul t₁ t₂ => eval env t₁ * eval env t₂

@[simp]
theorem eval_var {n : ℕ} (env : Fin n → ℕ) (i : Fin n) : (var i).eval env = env i := rfl

@[simp]
theorem eval_zero {n : ℕ} (env : Fin n → ℕ) : (zero : ArithTerm n).eval env = 0 := rfl

@[simp]
theorem eval_succ {n : ℕ} (env : Fin n → ℕ) (t : ArithTerm n) :
    (succ t).eval env = t.eval env + 1 := rfl

@[simp]
theorem eval_add {n : ℕ} (env : Fin n → ℕ) (t₁ t₂ : ArithTerm n) :
    (add t₁ t₂).eval env = t₁.eval env + t₂.eval env := rfl

@[simp]
theorem eval_mul {n : ℕ} (env : Fin n → ℕ) (t₁ t₂ : ArithTerm n) :
    (mul t₁ t₂).eval env = t₁.eval env * t₂.eval env := rfl

/-- Evaluating numeral `k` under any assignment returns `k`. -/
@[simp]
theorem eval_numeral {n : ℕ} (env : Fin n → ℕ) (k : ℕ) :
    (numeral k).eval env = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, ih]

/-- Renaming a closed numeral leaves it unchanged. -/
@[simp]
theorem rename_numeral {m n : ℕ} (ρ : Fin m → Fin n) (k : ℕ) :
    (numeral k).rename ρ = numeral k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, ih]

/-- Weakening a closed numeral leaves it unchanged. -/
@[simp]
theorem weaken_numeral {n : ℕ} (k : ℕ) :
    (numeral k : ArithTerm n).weaken = numeral k :=
  rename_numeral Fin.succ k

/-- Substituting into a closed numeral leaves it unchanged. -/
@[simp]
theorem subst_numeral {m n : ℕ} (σ : Fin m → ArithTerm n) (k : ℕ) :
    (numeral k).subst σ = numeral k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, ih]

@[simp]
theorem substNumeral_numeral {n : ℕ} (env : Fin n → ℕ) (k : ℕ) :
    (numeral k : ArithTerm n).substNumeral env = numeral k :=
  subst_numeral _ k

/-- Evaluation commutes with variable renaming. -/
theorem eval_rename {m n : ℕ} (env : Fin n → ℕ) (ρ : Fin m → Fin n) (t : ArithTerm m) :
    (t.rename ρ).eval env = t.eval (env ∘ ρ) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Evaluating a weakened term ignores variable `0`. -/
@[simp]
theorem eval_weaken {n : ℕ} (x : ℕ) (env : Fin n → ℕ) (t : ArithTerm n) :
    t.weaken.eval (Fin.cases x env) = t.eval env := by
  rw [weaken, eval_rename]
  rfl

/-- Evaluation commutes with simultaneous term substitution. -/
theorem eval_subst {m n : ℕ} (env : Fin n → ℕ) (σ : Fin m → ArithTerm n) (t : ArithTerm m) :
    (t.subst σ).eval env = t.eval (fun i ↦ (σ i).eval env) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Variable renaming is a special case of simultaneous substitution. -/
theorem rename_eq_subst {m n : ℕ} (ρ : Fin m → Fin n) (t : ArithTerm m) :
    t.rename ρ = t.subst (fun i ↦ .var (ρ i)) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Identity substitution leaves any term unchanged. -/
theorem subst_id {n : ℕ} (t : ArithTerm n) : t.subst ArithTerm.var = t := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Composition law for simultaneous term substitution. -/
theorem subst_comp {l m n : ℕ} (σ : Fin l → ArithTerm m) (τ : Fin m → ArithTerm n)
    (t : ArithTerm l) :
    (t.subst σ).subst τ = t.subst (fun i ↦ (σ i).subst τ) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Substituting a lifted substitution into a weakened term commutes with weakening. -/
@[simp]
theorem weaken_subst_liftSubst {m n : ℕ} (σ : Fin m → ArithTerm n) (t : ArithTerm m) :
    t.weaken.subst (liftSubst σ) = (t.subst σ).weaken := by
  rw [weaken, weaken, rename_eq_subst, rename_eq_subst, subst_comp, subst_comp]
  congr 1
  funext i
  simp [weaken, rename_eq_subst]

/-- Substituting for variable `0` after weakening leaves any term unchanged. -/
@[simp]
theorem weaken_subst0 {n : ℕ} (u t : ArithTerm n) :
    u.weaken.subst (Fin.cases t ArithTerm.var) = u := by
  rw [weaken, rename_eq_subst, subst_comp]
  have h : (fun i : Fin n ↦ (ArithTerm.var i.succ).subst (Fin.cases t ArithTerm.var)) =
      ArithTerm.var := funext fun _ ↦ rfl
  rw [h]
  exact subst_id u

/-- Compile `ArithTerm n` to a term of the canonical ordered arithmetic language
`FirstOrder.Language.arithmetic`, mapping variable `i : Fin n` to `i.rev`. -/
@[expose]
def toFirstOrder {n : ℕ} :
    ArithTerm n → _root_.FirstOrder.Language.arithmetic.Term (Empty ⊕ Fin n)
  | .var i => .var (.inr i.rev)
  | .zero => 0
  | .succ t => t.toFirstOrder + 1
  | .add t₁ t₂ => t₁.toFirstOrder + t₂.toFirstOrder
  | .mul t₁ t₂ => t₁.toFirstOrder * t₂.toFirstOrder

@[simp]
theorem toFirstOrder_var {n : ℕ} (i : Fin n) :
    (var i).toFirstOrder = .var (.inr i.rev) := rfl

@[simp]
theorem toFirstOrder_zero {n : ℕ} :
    (zero : ArithTerm n).toFirstOrder = 0 := rfl

@[simp]
theorem toFirstOrder_succ {n : ℕ} (t : ArithTerm n) :
    (succ t).toFirstOrder = t.toFirstOrder + 1 := rfl

@[simp]
theorem toFirstOrder_add {n : ℕ} (t₁ t₂ : ArithTerm n) :
    (add t₁ t₂).toFirstOrder = t₁.toFirstOrder + t₂.toFirstOrder := rfl

@[simp]
theorem toFirstOrder_mul {n : ℕ} (t₁ t₂ : ArithTerm n) :
    (mul t₁ t₂).toFirstOrder = t₁.toFirstOrder * t₂.toFirstOrder := rfl

/-- Compiling a numeral `numeral k` yields the canonical numeral cast `k` in
`FirstOrder.Language.arithmetic.Term`. -/
@[simp]
theorem toFirstOrder_numeral {n : ℕ} (k : ℕ) :
    (numeral (n := n) k).toFirstOrder =
      (k : _root_.FirstOrder.Language.arithmetic.Term (Empty ⊕ Fin n)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, ih]

/-- Compiling a weakened term `t.weaken` relabels variables along `Fin.castSucc`. -/
@[simp]
theorem toFirstOrder_weaken {n : ℕ} (t : ArithTerm n) :
    t.weaken.toFirstOrder = t.toFirstOrder.relabel (Sum.map id Fin.castSucc) := by
  induction t with
  | var i =>
    simp only [weaken_var, toFirstOrder_var, _root_.FirstOrder.Language.Term.relabel,
      Sum.map_inr, Fin.rev_succ]
  | zero =>
    simp only [weaken_zero, toFirstOrder_zero, _root_.FirstOrder.Arithmetic.zero_def,
      _root_.FirstOrder.Language.Constants.term, _root_.FirstOrder.Language.Term.relabel]
    congr 1; exact Subsingleton.elim _ _
  | succ t ih =>
    simp only [weaken_succ, toFirstOrder_succ, _root_.FirstOrder.Arithmetic.add_def,
      _root_.FirstOrder.Arithmetic.one_def, _root_.FirstOrder.Language.Functions.apply₂,
      _root_.FirstOrder.Language.Constants.term, _root_.FirstOrder.Language.Term.relabel, ih]
    congr 1; funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases (by dsimp; congr 1; exact Subsingleton.elim _ _)
      (fun k ↦ Fin.elim0 k) j) i
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [weaken_add, toFirstOrder_add, _root_.FirstOrder.Arithmetic.add_def,
      _root_.FirstOrder.Language.Functions.apply₂, _root_.FirstOrder.Language.Term.relabel,
      ih₁, ih₂]
    congr 1; funext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [weaken_mul, toFirstOrder_mul, _root_.FirstOrder.Arithmetic.mul_def,
      _root_.FirstOrder.Language.Functions.apply₂, _root_.FirstOrder.Language.Term.relabel,
      ih₁, ih₂]
    congr 1; funext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i

/-- Realizing `t.toFirstOrder` in `ℕ` evaluates `t` with variables ordered via `env ∘ Fin.rev`. -/
theorem realize_toFirstOrder {n : ℕ} (env : Fin n → ℕ) (t : ArithTerm n) :
    t.toFirstOrder.realize (Sum.elim Empty.elim (env ∘ Fin.rev)) = t.eval env := by
  induction t with
  | var i =>
    simp only [toFirstOrder_var, _root_.FirstOrder.Language.Term.realize_var, Sum.elim_inr,
      Function.comp_apply, Fin.rev_rev, eval_var]
  | zero => simp only [toFirstOrder_zero, _root_.FirstOrder.Arithmetic.realize_zero, eval_zero]
  | succ t ih =>
    simp only [toFirstOrder_succ, _root_.FirstOrder.Arithmetic.realize_add,
      _root_.FirstOrder.Arithmetic.realize_one, eval_succ, ih]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [toFirstOrder_add, _root_.FirstOrder.Arithmetic.realize_add, eval_add, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [toFirstOrder_mul, _root_.FirstOrder.Arithmetic.realize_mul, eval_mul, ih₁, ih₂]

end ArithTerm

/-- Well-scoped first-order arithmetic formulas in `n` free variables (`Fin n`). -/
inductive ArithFormula : ℕ → Type
  | eq {n : ℕ} : ArithTerm n → ArithTerm n → ArithFormula n
  | le {n : ℕ} : ArithTerm n → ArithTerm n → ArithFormula n
  | bot {n : ℕ} : ArithFormula n
  | imp {n : ℕ} : ArithFormula n → ArithFormula n → ArithFormula n
  | all {n : ℕ} : ArithFormula (n + 1) → ArithFormula n
  deriving DecidableEq, Repr

/-- A closed first-order arithmetic sentence (`0` free variables). -/
abbrev ArithSentence : Type := ArithFormula 0

namespace ArithFormula

/-- Negation `¬φ` defined as `φ → ⊥`. -/
@[expose]
def neg {n : ℕ} (φ : ArithFormula n) : ArithFormula n :=
  ArithFormula.imp φ ArithFormula.bot

/-- Negation `φ.neg` as implication `φ → ⊥`. -/
theorem neg_eq_imp {n : ℕ} (φ : ArithFormula n) : φ.neg = φ.imp .bot := rfl

/-- Classical disjunction `φ ∨ ψ` defined as `¬φ → ψ`. -/
@[expose]
def disj {n : ℕ} (φ ψ : ArithFormula n) : ArithFormula n :=
  ArithFormula.imp φ.neg ψ

/-- Disjunction `φ.disj ψ` as `φ.neg → ψ`. -/
theorem disj_eq_imp {n : ℕ} (φ ψ : ArithFormula n) : φ.disj ψ = φ.neg.imp ψ := rfl

/-- Classical conjunction `φ ∧ ψ` defined as `¬(φ → ¬ψ)`. -/
@[expose]
def conj {n : ℕ} (φ ψ : ArithFormula n) : ArithFormula n :=
  (ArithFormula.imp φ ψ.neg).neg

/-- Conjunction `φ.conj ψ` as `(φ → ψ.neg).neg`. -/
theorem conj_eq_neg_imp {n : ℕ} (φ ψ : ArithFormula n) : φ.conj ψ = (φ.imp ψ.neg).neg := rfl

/-- Bi-implication `φ ↔ ψ`. -/
@[expose]
def iff {n : ℕ} (φ ψ : ArithFormula n) : ArithFormula n :=
  (φ.imp ψ).conj (ψ.imp φ)

/-- Bi-implication `φ.iff ψ` as conjunction of mutual implications. -/
theorem iff_eq_conj {n : ℕ} (φ ψ : ArithFormula n) :
    φ.iff ψ = (φ.imp ψ).conj (ψ.imp φ) := rfl

/-- Existential quantification `∃ x, φ(x)` defined as `¬∀ x, ¬φ(x)`. -/
@[expose]
def ex {n : ℕ} (φ : ArithFormula (n + 1)) : ArithFormula n :=
  (ArithFormula.all φ.neg).neg

/-- Existential `φ.ex` as `(∀ x, φ.neg).neg`. -/
theorem ex_eq_neg_all {n : ℕ} (φ : ArithFormula (n + 1)) : φ.ex = (ArithFormula.all φ.neg).neg :=
    rfl

/-- Strict inequality `t₁ < t₂` defined as `S(t₁) ≤ t₂`. -/
@[expose]
def lt {n : ℕ} (t₁ t₂ : ArithTerm n) : ArithFormula n :=
  ArithFormula.le (.succ t₁) t₂

/-- Strict inequality `lt t₁ t₂` as `S(t₁) ≤ t₂`. -/
theorem lt_eq_le_succ {n : ℕ} (t₁ t₂ : ArithTerm n) : lt t₁ t₂ = .le (.succ t₁) t₂ := rfl

/-- Bounded universal quantification `∀ x ≤ bound, φ(x)`. -/
@[expose]
def bAll {n : ℕ} (bound : ArithTerm n) (φ : ArithFormula (n + 1)) : ArithFormula n :=
  ArithFormula.all ((ArithFormula.le (.var 0) bound.weaken).imp φ)

/-- Bounded universal `bAll bound φ` as `∀ x, (x ≤ bound.weaken → φ)`. -/
theorem bAll_eq_all_imp {n : ℕ} (bound : ArithTerm n) (φ : ArithFormula (n + 1)) :
    bAll bound φ = .all ((ArithFormula.le (.var 0) bound.weaken).imp φ) := rfl

/-- Bounded existential quantification `∃ x ≤ bound, φ(x)`. -/
@[expose]
def bEx {n : ℕ} (bound : ArithTerm n) (φ : ArithFormula (n + 1)) : ArithFormula n :=
  (bAll bound φ.neg).neg

/-- Bounded existential `bEx bound φ` as `(bAll bound φ.neg).neg`. -/
theorem bEx_eq_neg_bAll {n : ℕ} (bound : ArithTerm n) (φ : ArithFormula (n + 1)) :
    bEx bound φ = (bAll bound φ.neg).neg := rfl

/-- Simultaneous term substitution on formulas. -/
@[expose]
def subst {m n : ℕ} (σ : Fin m → ArithTerm n) : ArithFormula m → ArithFormula n
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .bot => .bot
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .all φ => .all (φ.subst (ArithTerm.liftSubst σ))

@[simp]
theorem subst_eq {m n : ℕ} (σ : Fin m → ArithTerm n) (t₁ t₂ : ArithTerm m) :
    (ArithFormula.eq t₁ t₂).subst σ = .eq (t₁.subst σ) (t₂.subst σ) := rfl

@[simp]
theorem subst_le {m n : ℕ} (σ : Fin m → ArithTerm n) (t₁ t₂ : ArithTerm m) :
    (ArithFormula.le t₁ t₂).subst σ = .le (t₁.subst σ) (t₂.subst σ) := rfl

@[simp]
theorem subst_bot {m n : ℕ} (σ : Fin m → ArithTerm n) :
    (ArithFormula.bot : ArithFormula m).subst σ = .bot := rfl

@[simp]
theorem subst_imp {m n : ℕ} (σ : Fin m → ArithTerm n) (φ ψ : ArithFormula m) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

@[simp]
theorem subst_all {m n : ℕ} (σ : Fin m → ArithTerm n) (φ : ArithFormula (m + 1)) :
    (ArithFormula.all φ).subst σ = .all (φ.subst (ArithTerm.liftSubst σ)) := rfl

@[simp]
theorem subst_neg {m n : ℕ} (σ : Fin m → ArithTerm n) (φ : ArithFormula m) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl

@[simp]
theorem subst_disj {m n : ℕ} (σ : Fin m → ArithTerm n) (φ ψ : ArithFormula m) :
    (φ.disj ψ).subst σ = (φ.subst σ).disj (ψ.subst σ) := rfl

@[simp]
theorem subst_conj {m n : ℕ} (σ : Fin m → ArithTerm n) (φ ψ : ArithFormula m) :
    (φ.conj ψ).subst σ = (φ.subst σ).conj (ψ.subst σ) := rfl

@[simp]
theorem subst_iff {m n : ℕ} (σ : Fin m → ArithTerm n) (φ ψ : ArithFormula m) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

@[simp]
theorem subst_ex {m n : ℕ} (σ : Fin m → ArithTerm n) (φ : ArithFormula (m + 1)) :
    φ.ex.subst σ = (φ.subst (ArithTerm.liftSubst σ)).ex := rfl

@[simp]
theorem subst_lt {m n : ℕ} (σ : Fin m → ArithTerm n) (t₁ t₂ : ArithTerm m) :
    (lt t₁ t₂).subst σ = lt (t₁.subst σ) (t₂.subst σ) := rfl

@[simp]
theorem subst_bAll {m n : ℕ} (σ : Fin m → ArithTerm n) (bound : ArithTerm m)
    (φ : ArithFormula (m + 1)) :
    (bAll bound φ).subst σ = bAll (bound.subst σ) (φ.subst (ArithTerm.liftSubst σ)) := by
  simp [bAll]

@[simp]
theorem subst_bEx {m n : ℕ} (σ : Fin m → ArithTerm n) (bound : ArithTerm m)
    (φ : ArithFormula (m + 1)) :
    (bEx bound φ).subst σ = bEx (bound.subst σ) (φ.subst (ArithTerm.liftSubst σ)) := by
  simp [bEx]

/-- Shift all free variables of `φ : ArithFormula n` up by one (`ArithFormula (n + 1)`). -/
@[expose]
def weaken {n : ℕ} (φ : ArithFormula n) : ArithFormula (n + 1) :=
  φ.subst (fun i ↦ .var i.succ)

/-- Formula weakening `weaken` expressed via `subst`. -/
theorem weaken_eq_subst {n : ℕ} (φ : ArithFormula n) :
    φ.weaken = φ.subst (fun i ↦ .var i.succ) := rfl

/-- Embed a closed sentence `χ : ArithSentence` into `ArithFormula n`. -/
@[expose]
def ofSentence {n : ℕ} (χ : ArithSentence) : ArithFormula n :=
  χ.subst Fin.elim0

/-- Closed-sentence embedding `ofSentence` expressed via `subst`. -/
theorem ofSentence_eq_subst {n : ℕ} (χ : ArithSentence) :
    ofSentence (n := n) χ = χ.subst Fin.elim0 := rfl

/-- Substitute `t : ArithTerm n` for bound variable `0` in `φ : ArithFormula (n + 1)`. -/
@[expose]
def subst0 {n : ℕ} (φ : ArithFormula (n + 1)) (t : ArithTerm n) : ArithFormula n :=
  φ.subst (Fin.cases t ArithTerm.var)

/-- Bound-variable substitution `subst0` expressed via `subst`. -/
theorem subst0_eq_subst {n : ℕ} (φ : ArithFormula (n + 1)) (t : ArithTerm n) :
    φ.subst0 t = φ.subst (Fin.cases t ArithTerm.var) := rfl

/-- Instantiate a unary formula `φ : ArithFormula 1` with numeral `a`. -/
@[expose]
def inst1 (φ : ArithFormula 1) (a : ℕ) : ArithSentence :=
  φ.subst (fun _ ↦ .numeral a)

/-- Unary numeral instantiation `inst1` expressed via `subst`. -/
theorem inst1_eq_subst (φ : ArithFormula 1) (a : ℕ) :
    φ.inst1 a = φ.subst (fun _ ↦ .numeral a) := rfl

/-- Instantiate a binary formula `φ : ArithFormula 2` with numerals `a` and `b`. -/
@[expose]
def inst2 (φ : ArithFormula 2) (a b : ℕ) : ArithSentence :=
  φ.subst (Fin.cases (.numeral a) (fun _ ↦ .numeral b))

/-- Binary numeral instantiation `inst2` expressed via `subst`. -/
theorem inst2_eq_subst (φ : ArithFormula 2) (a b : ℕ) :
    φ.inst2 a b = φ.subst (Fin.cases (.numeral a) (fun _ ↦ .numeral b)) := rfl

/-- Instantiate the first variable of `φ : ArithFormula 2` with numeral `e`, leaving unary. -/
@[expose]
def instParam (φ : ArithFormula 2) (e : ℕ) : ArithFormula 1 :=
  φ.subst (Fin.cases (.numeral e) (fun _ ↦ .var 0))

/-- Partial numeral instantiation `instParam` expressed via `subst`. -/
theorem instParam_eq_subst (φ : ArithFormula 2) (e : ℕ) :
    φ.instParam e = φ.subst (Fin.cases (.numeral e) (fun _ ↦ .var 0)) := rfl

/-- Substitute closed numerals for all free variables of `φ : ArithFormula n`. -/
@[expose]
def substNumeral {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula n) : ArithSentence :=
  φ.subst (fun i ↦ .numeral (env i))

/-- Numeral formula substitution `substNumeral` expressed via `subst`. -/
theorem substNumeral_eq_subst {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula n) :
    φ.substNumeral env = φ.subst (fun i ↦ .numeral (env i)) := rfl

/-- Satisfaction of `φ : ArithFormula n` in the standard model `ℕ` under `env : Fin n → ℕ`. -/
@[expose]
def Holds : ∀ {n : ℕ}, (Fin n → ℕ) → ArithFormula n → Prop
  | _, env, .eq t₁ t₂ => t₁.eval env = t₂.eval env
  | _, env, .le t₁ t₂ => t₁.eval env ≤ t₂.eval env
  | _, _, .bot => False
  | _, env, .imp φ ψ => Holds env φ → Holds env ψ
  | _, env, .all φ => ∀ x : ℕ, Holds (Fin.cases x env) φ

@[simp]
theorem holds_eq {n : ℕ} (env : Fin n → ℕ) (t₁ t₂ : ArithTerm n) :
    (ArithFormula.eq t₁ t₂).Holds env ↔ t₁.eval env = t₂.eval env := Iff.rfl

@[simp]
theorem holds_le {n : ℕ} (env : Fin n → ℕ) (t₁ t₂ : ArithTerm n) :
    (ArithFormula.le t₁ t₂).Holds env ↔ t₁.eval env ≤ t₂.eval env := Iff.rfl

@[simp]
theorem holds_bot {n : ℕ} (env : Fin n → ℕ) :
    (ArithFormula.bot : ArithFormula n).Holds env ↔ False := Iff.rfl

@[simp]
theorem holds_imp {n : ℕ} (env : Fin n → ℕ) (φ ψ : ArithFormula n) :
    (φ.imp ψ).Holds env ↔ (φ.Holds env → ψ.Holds env) := Iff.rfl

/-- Satisfaction of `ArithFormula.all φ` in `ℕ` (non-`@[simp]` per quantifier rule). -/
theorem holds_all {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula (n + 1)) :
    (ArithFormula.all φ).Holds env ↔ ∀ x : ℕ, φ.Holds (Fin.cases x env) := Iff.rfl

end ArithFormula

/-- Standard-model truth `ℕ ⊨ φ` of a closed arithmetic sentence `φ`. -/
@[expose]
def ArithSentence.TrueInNat (φ : ArithSentence) : Prop :=
  φ.Holds Fin.elim0

/-- Characterization of `TrueInNat` via empty-environment `Holds`. -/
theorem ArithSentence.trueInNat_iff_holds (φ : ArithSentence) :
    φ.TrueInNat ↔ φ.Holds Fin.elim0 := Iff.rfl

namespace ArithFormula

private lemma liftSubst_comp {l m n : ℕ} (σ : Fin l → ArithTerm m) (τ : Fin m → ArithTerm n) :
    (fun i : Fin (l + 1) ↦ (ArithTerm.liftSubst σ i).subst (ArithTerm.liftSubst τ)) =
      ArithTerm.liftSubst (fun i ↦ (σ i).subst τ) := by
  funext i
  refine Fin.cases rfl (fun j ↦ ?_) i
  simp

/-- Composition law for simultaneous term substitution on formulas. -/
theorem subst_comp {l m n : ℕ} (σ : Fin l → ArithTerm m) (τ : Fin m → ArithTerm n)
    (φ : ArithFormula l) :
    (φ.subst σ).subst τ = φ.subst (fun i ↦ (σ i).subst τ) := by
  induction φ generalizing m n with
  | eq t₁ t₂ => simp [ArithTerm.subst_comp]
  | le t₁ t₂ => simp [ArithTerm.subst_comp]
  | bot => rfl
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | all φ ih => simp [ih, liftSubst_comp]

/-- Identity substitution leaves any formula unchanged. -/
theorem subst_id {n : ℕ} (φ : ArithFormula n) : φ.subst ArithTerm.var = φ := by
  induction φ with
  | eq t₁ t₂ => simp [ArithTerm.subst_id]
  | le t₁ t₂ => simp [ArithTerm.subst_id]
  | bot => rfl
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | @all m φ ih =>
    simp only [subst_all]
    have hlift : ArithTerm.liftSubst (ArithTerm.var : Fin m → ArithTerm m) = ArithTerm.var := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hlift, ih]

/-- Substituting for variable `0` after weakening leaves any formula unchanged. -/
@[simp]
theorem weaken_subst0 {n : ℕ} (φ : ArithFormula n) (t : ArithTerm n) :
    φ.weaken.subst0 t = φ := by
  rw [weaken, subst0, subst_comp]
  have h : (fun i : Fin n ↦ (ArithTerm.var i.succ).subst (Fin.cases t ArithTerm.var)) =
      ArithTerm.var := funext fun _ ↦ rfl
  rw [h]
  exact subst_id φ

/-- Instantiating a parameterized binary formula with `a` equals `inst2`. -/
@[simp]
theorem inst1_instParam (φ : ArithFormula 2) (e a : ℕ) :
    (φ.instParam e).inst1 a = φ.inst2 e a := by
  rw [instParam, inst1, inst2, subst_comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  simp

/-- Numeral substitution after `subst0 (.numeral k)` extends the assignment by `k`. -/
theorem substNumeral_subst0 {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula (n + 1)) (k : ℕ) :
    (φ.subst0 (.numeral k)).substNumeral env = φ.substNumeral (Fin.cases k env) := by
  rw [subst0, substNumeral, subst_comp, substNumeral]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  simp

/-- Numeral substitution on a closed sentence is the identity. -/
theorem substNumeral_zero (env : Fin 0 → ℕ) (φ : ArithSentence) :
    φ.substNumeral env = φ := by
  have h : (fun i : Fin 0 ↦ ArithTerm.numeral (env i)) = ArithTerm.var :=
    funext fun i ↦ Fin.elim0 i
  rw [substNumeral, h, subst_id]

/-- Simultaneous substitution lemma for standard-model satisfaction `Holds`. -/
theorem holds_subst {m n : ℕ} (env : Fin n → ℕ) (σ : Fin m → ArithTerm n) (φ : ArithFormula m) :
    (φ.subst σ).Holds env ↔ φ.Holds (fun i ↦ (σ i).eval env) := by
  induction φ generalizing n with
  | eq t₁ t₂ => simp [ArithTerm.eval_subst]
  | le t₁ t₂ => simp [ArithTerm.eval_subst]
  | bot => rfl
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | @all k φ ih =>
    simp only [subst_all, holds_all]
    refine forall_congr' fun x ↦ ?_
    rw [ih]
    have hfun :
        (fun i : Fin (k + 1) ↦ (ArithTerm.liftSubst σ i).eval (Fin.cases x env)) =
          Fin.cases x (fun i ↦ (σ i).eval env) := by
      funext i
      exact Fin.cases rfl (fun j ↦ by simp) i
    rw [hfun]

/-- Satisfaction of `φ.neg` is classical negation of `φ.Holds`. -/
@[simp]
theorem holds_neg {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula n) :
    φ.neg.Holds env ↔ ¬φ.Holds env := Iff.rfl

/-- Satisfaction of `φ.disj ψ` is disjunction. -/
@[simp]
theorem holds_disj {n : ℕ} (env : Fin n → ℕ) (φ ψ : ArithFormula n) :
    (φ.disj ψ).Holds env ↔ (φ.Holds env ∨ ψ.Holds env) := by
  simp only [disj, holds_imp, holds_neg]
  tauto

/-- Satisfaction of `φ.conj ψ` is conjunction. -/
@[simp]
theorem holds_conj {n : ℕ} (env : Fin n → ℕ) (φ ψ : ArithFormula n) :
    (φ.conj ψ).Holds env ↔ (φ.Holds env ∧ ψ.Holds env) := by
  simp only [conj, holds_imp, holds_neg]
  tauto

/-- Satisfaction of `φ.iff ψ` is equivalence. -/
@[simp]
theorem holds_iff {n : ℕ} (env : Fin n → ℕ) (φ ψ : ArithFormula n) :
    (φ.iff ψ).Holds env ↔ (φ.Holds env ↔ ψ.Holds env) := by
  simp only [iff, holds_conj, holds_imp]
  tauto

/-- Satisfaction of `φ.ex` is existential quantification over `ℕ` (not `@[simp]` per quantifier
rule). -/
theorem holds_ex {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula (n + 1)) :
    φ.ex.Holds env ↔ ∃ x : ℕ, φ.Holds (Fin.cases x env) := by
  simp only [ex, holds_all, holds_neg, Classical.not_forall, Classical.not_not]

/-- Satisfaction of `lt t₁ t₂` is strict inequality `<` in `ℕ`. -/
@[simp]
theorem holds_lt {n : ℕ} (env : Fin n → ℕ) (t₁ t₂ : ArithTerm n) :
    (lt t₁ t₂).Holds env ↔ t₁.eval env < t₂.eval env := by
  simp only [lt, holds_le, ArithTerm.eval_succ]
  omega

/-- Satisfaction of `bAll bound φ` is bounded universal quantification in `ℕ`. -/
theorem holds_bAll {n : ℕ} (env : Fin n → ℕ) (bound : ArithTerm n) (φ : ArithFormula (n + 1)) :
    (bAll bound φ).Holds env ↔ ∀ x ≤ bound.eval env, φ.Holds (Fin.cases x env) := by
  simp [bAll, holds_all]

/-- Satisfaction of `bEx bound φ` is bounded existential quantification in `ℕ`. -/
theorem holds_bEx {n : ℕ} (env : Fin n → ℕ) (bound : ArithTerm n) (φ : ArithFormula (n + 1)) :
    (bEx bound φ).Holds env ↔ ∃ x ≤ bound.eval env, φ.Holds (Fin.cases x env) := by
  simp only [bEx, holds_neg, holds_bAll, Classical.not_forall, Classical.not_not, exists_prop]

/-- Satisfaction of a weakened formula ignores variable `0`. -/
@[simp]
theorem holds_weaken {n : ℕ} (x : ℕ) (env : Fin n → ℕ) (φ : ArithFormula n) :
    φ.weaken.Holds (Fin.cases x env) ↔ φ.Holds env := by
  rw [weaken, holds_subst]
  rfl

/-- Satisfaction of `φ.subst0 t` evaluates `t` into variable `0`. -/
@[simp]
theorem holds_subst0 {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula (n + 1)) (t : ArithTerm n) :
    (φ.subst0 t).Holds env ↔ φ.Holds (Fin.cases (t.eval env) env) := by
  rw [subst0, holds_subst]
  have hfun :
      (fun i : Fin (n + 1) ↦
        ((Fin.cases t ArithTerm.var : Fin (n + 1) → ArithTerm n) i).eval env) =
        Fin.cases (t.eval env) env := by
    funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hfun]

/-- Standard-model truth of `φ.inst1 a`. -/
@[simp]
theorem trueInNat_inst1 (φ : ArithFormula 1) (a : ℕ) :
    (φ.inst1 a).TrueInNat ↔ φ.Holds (fun _ ↦ a) := by
  simp [ArithSentence.TrueInNat, inst1, holds_subst]

/-- Standard-model truth of `φ.inst2 a b`. -/
@[simp]
theorem trueInNat_inst2 (φ : ArithFormula 2) (a b : ℕ) :
    (φ.inst2 a b).TrueInNat ↔ φ.Holds (Fin.cases a (fun _ ↦ b)) := by
  rw [ArithSentence.TrueInNat, inst2, holds_subst]
  have hfun :
      (fun i : Fin 2 ↦
        ((Fin.cases (.numeral a) (fun _ ↦ .numeral b) : Fin 2 → ArithTerm 0) i).eval Fin.elim0) =
      Fin.cases a (fun _ ↦ b) := by
    funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  rw [hfun]

/-- Standard-model truth of `φ.substNumeral env`. -/
@[simp]
theorem trueInNat_substNumeral {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula n) :
    (φ.substNumeral env).TrueInNat ↔ φ.Holds env := by
  simp [ArithSentence.TrueInNat, substNumeral, holds_subst]

/-- Embedding a closed sentence at arity `0` is the identity. -/
@[simp]
theorem ofSentence_zero (χ : ArithSentence) :
    ofSentence (n := 0) χ = χ := by
  have h : (Fin.elim0 : Fin 0 → ArithTerm 0) = ArithTerm.var := funext fun i ↦ Fin.elim0 i
  rw [ofSentence, h, subst_id]

/-- Weakening an embedded closed sentence shifts to `ofSentence` at `n + 1`. -/
@[simp]
theorem weaken_ofSentence {n : ℕ} (χ : ArithSentence) :
    (ofSentence (n := n) χ).weaken = ofSentence (n := n + 1) χ := by
  rw [ofSentence, weaken, subst_comp, ofSentence]
  congr 1; funext i; exact Fin.elim0 i

/-- Satisfaction of an embedded closed sentence coincides with `TrueInNat`. -/
@[simp]
theorem holds_ofSentence {n : ℕ} (env : Fin n → ℕ) (χ : ArithSentence) :
    (ofSentence χ).Holds env ↔ χ.TrueInNat := by
  rw [ofSentence, holds_subst, ArithSentence.TrueInNat]
  have h : (fun i : Fin 0 ↦ (Fin.elim0 i : ArithTerm n).eval env) = Fin.elim0 :=
    funext fun i ↦ Fin.elim0 i
  rw [h]

/-- Compile `ArithFormula n` to a bounded formula of `FirstOrder.Language.arithmetic`,
mapping variable `i : Fin n` to `i.rev`. -/
@[expose]
def toFirstOrder : ∀ {n : ℕ}, ArithFormula n →
    _root_.FirstOrder.Language.arithmetic.BoundedFormula Empty n
  | _, .eq t₁ t₂ => t₁.toFirstOrder.bdEqual t₂.toFirstOrder
  | _, .le t₁ t₂ => _root_.FirstOrder.Language.Term.le t₁.toFirstOrder t₂.toFirstOrder
  | _, .bot => ⊥
  | _, .imp φ ψ => φ.toFirstOrder.imp ψ.toFirstOrder
  | _, .all φ => φ.toFirstOrder.all

@[simp]
theorem toFirstOrder_eq {n : ℕ} (t₁ t₂ : ArithTerm n) :
    (ArithFormula.eq t₁ t₂).toFirstOrder = t₁.toFirstOrder.bdEqual t₂.toFirstOrder := rfl

@[simp]
theorem toFirstOrder_le {n : ℕ} (t₁ t₂ : ArithTerm n) :
    (ArithFormula.le t₁ t₂).toFirstOrder =
      _root_.FirstOrder.Language.Term.le t₁.toFirstOrder t₂.toFirstOrder := rfl

@[simp]
theorem toFirstOrder_bot {n : ℕ} :
    (ArithFormula.bot : ArithFormula n).toFirstOrder = ⊥ := rfl

@[simp]
theorem toFirstOrder_imp {n : ℕ} (φ ψ : ArithFormula n) :
    (φ.imp ψ).toFirstOrder = φ.toFirstOrder.imp ψ.toFirstOrder := rfl

@[simp]
theorem toFirstOrder_all {n : ℕ} (φ : ArithFormula (n + 1)) :
    (ArithFormula.all φ).toFirstOrder = φ.toFirstOrder.all := rfl

@[simp]
theorem toFirstOrder_neg {n : ℕ} (φ : ArithFormula n) :
    φ.neg.toFirstOrder = φ.toFirstOrder.not := rfl

@[simp]
theorem toFirstOrder_disj {n : ℕ} (φ ψ : ArithFormula n) :
    (φ.disj ψ).toFirstOrder = (φ.toFirstOrder ⊔ ψ.toFirstOrder) := rfl

@[simp]
theorem toFirstOrder_conj {n : ℕ} (φ ψ : ArithFormula n) :
    (φ.conj ψ).toFirstOrder = (φ.toFirstOrder ⊓ ψ.toFirstOrder) := rfl

@[simp]
theorem toFirstOrder_ex {n : ℕ} (φ : ArithFormula (n + 1)) :
    φ.ex.toFirstOrder = φ.toFirstOrder.ex := rfl

private lemma fin_cases_comp_rev {α : Type*} {n : ℕ} (env : Fin n → α) (x : α) :
    Fin.cases x env ∘ Fin.rev = Fin.snoc (env ∘ Fin.rev) x := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.rev_last]
  · simp [Fin.rev_castSucc]

/-- Satisfaction of `φ : ArithFormula n` in `ℕ` coincides with realization of `φ.toFirstOrder` in
`FirstOrder.Language.arithmetic`. -/
theorem realize_toFirstOrder {n : ℕ} (env : Fin n → ℕ) (φ : ArithFormula n) :
    φ.toFirstOrder.Realize Empty.elim (env ∘ Fin.rev) ↔ φ.Holds env := by
  induction φ with
  | eq t₁ t₂ =>
    simp only [toFirstOrder_eq, _root_.FirstOrder.Language.BoundedFormula.realize_bdEqual,
      ArithTerm.realize_toFirstOrder, holds_eq]
  | le t₁ t₂ =>
    simp only [toFirstOrder_le, _root_.FirstOrder.Language.Term.realize_le,
      ArithTerm.realize_toFirstOrder, holds_le]
  | bot =>
    simp only [toFirstOrder_bot, _root_.FirstOrder.Language.BoundedFormula.realize_bot, holds_bot]
  | imp φ ψ ih₁ ih₂ =>
    simp only [toFirstOrder_imp, _root_.FirstOrder.Language.BoundedFormula.realize_imp, holds_imp,
      ih₁, ih₂]
  | all φ ih =>
    simp only [toFirstOrder_all, _root_.FirstOrder.Language.BoundedFormula.realize_all, holds_all]
    exact forall_congr' fun x ↦ by rw [← fin_cases_comp_rev env x]; exact ih (Fin.cases x env)

end ArithFormula

/-- Standard-model truth `φ.TrueInNat` coincides with `ℕ ⊨ φ.toFirstOrder` in
`FirstOrder.Language.arithmetic`. -/
theorem ArithSentence.realize_toFirstOrder_iff_trueInNat (φ : ArithSentence) :
    ℕ ⊨ φ.toFirstOrder ↔ φ.TrueInNat := by
  rw [ArithSentence.trueInNat_iff_holds]
  dsimp only [_root_.FirstOrder.Language.Sentence.Realize,
    _root_.FirstOrder.Language.Formula.Realize]
  convert ArithFormula.realize_toFirstOrder Fin.elim0 φ

/-! ### 2. Explicit Injective Gödel Numbering and Total Decoders -/

/-- Explicit Gödel number of an arithmetic term `t : ArithTerm n` (independent of `n`). -/
@[expose]
def encodeTerm {n : ℕ} : ArithTerm n → ℕ
  | .var i => Nat.pair 0 i.val
  | .zero => Nat.pair 1 0
  | .succ t => Nat.pair 2 (encodeTerm t)
  | .add t₁ t₂ => Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))
  | .mul t₁ t₂ => Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))

@[simp]
theorem encodeTerm_var {n : ℕ} (i : Fin n) : encodeTerm (ArithTerm.var i) = Nat.pair 0 i.val := rfl

@[simp]
theorem encodeTerm_zero {n : ℕ} : encodeTerm (ArithTerm.zero : ArithTerm n) = Nat.pair 1 0 := rfl

@[simp]
theorem encodeTerm_succ {n : ℕ} (t : ArithTerm n) :
    encodeTerm t.succ = Nat.pair 2 (encodeTerm t) := rfl

@[simp]
theorem encodeTerm_add {n : ℕ} (t₁ t₂ : ArithTerm n) :
    encodeTerm (t₁.add t₂) = Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) := rfl

@[simp]
theorem encodeTerm_mul {n : ℕ} (t₁ t₂ : ArithTerm n) :
    encodeTerm (t₁.mul t₂) = Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) := rfl

/-- Fuel-bounded total decoder for `encodeTerm`. -/
@[expose]
def decodeTermAux : ℕ → ∀ (n : ℕ), ℕ → ArithTerm n
  | 0, _, _ => .zero
  | fuel + 1, n, k =>
    let tag := k.unpair.1
    let pay := k.unpair.2
    if tag = 0 then
      if h : pay < n then .var ⟨pay, h⟩ else .zero
    else if tag = 1 then .zero
    else if tag = 2 then .succ (decodeTermAux fuel n pay)
    else if tag = 3 then .add (decodeTermAux fuel n pay.unpair.1)
      (decodeTermAux fuel n pay.unpair.2)
    else if tag = 4 then .mul (decodeTermAux fuel n pay.unpair.1)
      (decodeTermAux fuel n pay.unpair.2)
    else .zero

/-- Step equation for `decodeTermAux` at positive fuel. -/
theorem decodeTermAux_succ (fuel n k : ℕ) :
    decodeTermAux (fuel + 1) n k =
      let tag := k.unpair.1
      let pay := k.unpair.2
      if tag = 0 then
        if h : pay < n then .var ⟨pay, h⟩ else .zero
      else if tag = 1 then .zero
      else if tag = 2 then .succ (decodeTermAux fuel n pay)
      else if tag = 3 then .add (decodeTermAux fuel n pay.unpair.1)
        (decodeTermAux fuel n pay.unpair.2)
      else if tag = 4 then .mul (decodeTermAux fuel n pay.unpair.1)
        (decodeTermAux fuel n pay.unpair.2)
      else .zero := rfl

/-- Total natural-number decoder for `ArithTerm n`. -/
@[expose]
def ofNatTerm (n k : ℕ) : ArithTerm n :=
  decodeTermAux (k + 1) n k

/-- Characterization of `ofNatTerm` via `decodeTermAux`. -/
theorem ofNatTerm_eq_decodeTermAux (n k : ℕ) : ofNatTerm n k = decodeTermAux (k + 1) n k := rfl

/-- Strict growth of `Nat.pair tag pay` in `pay` whenever `1 ≤ tag`. -/
theorem lt_pair_of_pos_left {tag pay : ℕ} (htag : 1 ≤ tag) : pay < Nat.pair tag pay := by
  unfold Nat.pair
  split_ifs with h
  · have : 1 * pay ≤ pay * pay := Nat.mul_le_mul_right pay (by omega)
    omega
  · have : 1 ≤ tag * tag := Nat.mul_le_mul htag htag
    omega

private lemma decodeTermAux_encodeTerm {n : ℕ} (t : ArithTerm n) :
    ∀ (fuel : ℕ), encodeTerm t < fuel → decodeTermAux fuel n (encodeTerm t) = t := by
  induction t with
  | var i =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · simp [decodeTermAux, i.isLt]
  | zero =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · simp [decodeTermAux]
  | succ t ih =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · have hlt : encodeTerm t < encodeTerm t.succ :=
        lt_pair_of_pos_left (tag := 2) (pay := encodeTerm t) (by decide)
      have hsub : decodeTermAux fuel n (encodeTerm t) = t := ih fuel (by omega)
      simp [decodeTermAux, hsub]
  | add t₁ t₂ ih₁ ih₂ =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · have hlt : Nat.pair (encodeTerm t₁) (encodeTerm t₂) < encodeTerm (t₁.add t₂) :=
        lt_pair_of_pos_left (tag := 3) (pay := Nat.pair (encodeTerm t₁) (encodeTerm t₂)) (by decide)
      have h₁ : encodeTerm t₁ ≤ Nat.pair (encodeTerm t₁) (encodeTerm t₂) := Nat.left_le_pair _ _
      have h₂ : encodeTerm t₂ ≤ Nat.pair (encodeTerm t₁) (encodeTerm t₂) := Nat.right_le_pair _ _
      have hs₁ : decodeTermAux fuel n (encodeTerm t₁) = t₁ := ih₁ fuel (by omega)
      have hs₂ : decodeTermAux fuel n (encodeTerm t₂) = t₂ := ih₂ fuel (by omega)
      simp [decodeTermAux, hs₁, hs₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · have hlt : Nat.pair (encodeTerm t₁) (encodeTerm t₂) < encodeTerm (t₁.mul t₂) :=
        lt_pair_of_pos_left (tag := 4) (pay := Nat.pair (encodeTerm t₁) (encodeTerm t₂)) (by decide)
      have h₁ : encodeTerm t₁ ≤ Nat.pair (encodeTerm t₁) (encodeTerm t₂) := Nat.left_le_pair _ _
      have h₂ : encodeTerm t₂ ≤ Nat.pair (encodeTerm t₁) (encodeTerm t₂) := Nat.right_le_pair _ _
      have hs₁ : decodeTermAux fuel n (encodeTerm t₁) = t₁ := ih₁ fuel (by omega)
      have hs₂ : decodeTermAux fuel n (encodeTerm t₂) = t₂ := ih₂ fuel (by omega)
      simp [decodeTermAux, hs₁, hs₂]

/-- Left inverse property `ofNatTerm n (encodeTerm t) = t`. -/
@[simp]
theorem ofNatTerm_encodeTerm {n : ℕ} (t : ArithTerm n) :
    ofNatTerm n (encodeTerm t) = t :=
  decodeTermAux_encodeTerm t _ (Nat.lt_succ_self _)

/-- Injectivity of `encodeTerm` at fixed variable arity `n`. -/
theorem encodeTerm_injective (n : ℕ) : Function.Injective (encodeTerm (n := n)) :=
  Function.LeftInverse.injective ofNatTerm_encodeTerm

/-- Explicit Gödel number of an arithmetic formula `φ : ArithFormula n` (independent of `n`). -/
@[expose]
def encodeFormula : ∀ {n : ℕ}, ArithFormula n → ℕ
  | _, .eq t₁ t₂ => Nat.pair 0 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))
  | _, .le t₁ t₂ => Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))
  | _, .bot => Nat.pair 2 0
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | _, .all φ => Nat.pair 4 (encodeFormula φ)

@[simp]
theorem encodeFormula_eq {n : ℕ} (t₁ t₂ : ArithTerm n) :
    encodeFormula (ArithFormula.eq t₁ t₂) =
      Nat.pair 0 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) := rfl

@[simp]
theorem encodeFormula_le {n : ℕ} (t₁ t₂ : ArithTerm n) :
    encodeFormula (ArithFormula.le t₁ t₂) =
      Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) := rfl

@[simp]
theorem encodeFormula_bot {n : ℕ} :
    encodeFormula (ArithFormula.bot : ArithFormula n) = Nat.pair 2 0 := rfl

@[simp]
theorem encodeFormula_imp {n : ℕ} (φ ψ : ArithFormula n) :
    encodeFormula (φ.imp ψ) = Nat.pair 3 (Nat.pair (encodeFormula φ) (encodeFormula ψ)) := rfl

@[simp]
theorem encodeFormula_all {n : ℕ} (φ : ArithFormula (n + 1)) :
    encodeFormula (ArithFormula.all φ) = Nat.pair 4 (encodeFormula φ) := rfl

/-- Gödel number `⌈φ⌉` of a closed arithmetic sentence `φ`. -/
abbrev godelCode (φ : ArithSentence) : ℕ :=
  encodeFormula φ

/-- `godelCode` agrees with `encodeFormula` at arity `0`. -/
theorem godelCode_eq_encodeFormula (φ : ArithSentence) : godelCode φ = encodeFormula φ := rfl

/-- Fuel-bounded total decoder for `encodeFormula`. -/
@[expose]
def decodeFormulaAux : ℕ → ∀ (n : ℕ), ℕ → ArithFormula n
  | 0, _, _ => .bot
  | fuel + 1, n, k =>
    let tag := k.unpair.1
    let pay := k.unpair.2
    if tag = 0 then .eq (ofNatTerm n pay.unpair.1) (ofNatTerm n pay.unpair.2)
    else if tag = 1 then .le (ofNatTerm n pay.unpair.1) (ofNatTerm n pay.unpair.2)
    else if tag = 2 then .bot
    else if tag = 3 then
      .imp (decodeFormulaAux fuel n pay.unpair.1) (decodeFormulaAux fuel n pay.unpair.2)
    else if tag = 4 then .all (decodeFormulaAux fuel (n + 1) pay)
    else .bot

/-- Step equation for `decodeFormulaAux` at positive fuel. -/
theorem decodeFormulaAux_succ (fuel n k : ℕ) :
    decodeFormulaAux (fuel + 1) n k =
      let tag := k.unpair.1
      let pay := k.unpair.2
      if tag = 0 then .eq (ofNatTerm n pay.unpair.1) (ofNatTerm n pay.unpair.2)
      else if tag = 1 then .le (ofNatTerm n pay.unpair.1) (ofNatTerm n pay.unpair.2)
      else if tag = 2 then .bot
      else if tag = 3 then
        .imp (decodeFormulaAux fuel n pay.unpair.1) (decodeFormulaAux fuel n pay.unpair.2)
      else if tag = 4 then .all (decodeFormulaAux fuel (n + 1) pay)
      else .bot := rfl

/-- Total natural-number decoder for `ArithFormula n`. -/
@[expose]
def ofNatFormula (n k : ℕ) : ArithFormula n :=
  decodeFormulaAux (k + 1) n k

/-- Characterization of `ofNatFormula` via `decodeFormulaAux`. -/
theorem ofNatFormula_eq_decodeFormulaAux (n k : ℕ) :
    ofNatFormula n k = decodeFormulaAux (k + 1) n k := rfl

private lemma decodeFormulaAux_encodeFormula :
    ∀ {n : ℕ} (φ : ArithFormula n) (fuel : ℕ),
      encodeFormula φ < fuel → decodeFormulaAux fuel n (encodeFormula φ) = φ := by
  intro n φ
  induction φ with
  | eq t₁ t₂ =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · simp [decodeFormulaAux]
  | le t₁ t₂ =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · simp [decodeFormulaAux]
  | bot =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · simp [decodeFormulaAux]
  | imp φ ψ ih₁ ih₂ =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · have hlt : Nat.pair (encodeFormula φ) (encodeFormula ψ) < encodeFormula (φ.imp ψ) :=
        lt_pair_of_pos_left (by decide)
      have h₁ : encodeFormula φ ≤ Nat.pair (encodeFormula φ) (encodeFormula ψ) :=
        Nat.left_le_pair _ _
      have h₂ : encodeFormula ψ ≤ Nat.pair (encodeFormula φ) (encodeFormula ψ) :=
        Nat.right_le_pair _ _
      have hs₁ : decodeFormulaAux fuel _ (encodeFormula φ) = φ := ih₁ fuel (by omega)
      have hs₂ : decodeFormulaAux fuel _ (encodeFormula ψ) = ψ := ih₂ fuel (by omega)
      simp [decodeFormulaAux, hs₁, hs₂]
  | all φ ih =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    · have hlt : encodeFormula φ < encodeFormula φ.all :=
        lt_pair_of_pos_left (by decide)
      have hs : decodeFormulaAux fuel _ (encodeFormula φ) = φ := ih fuel (by omega)
      simp [decodeFormulaAux, hs]

/-- Left inverse property `ofNatFormula n (encodeFormula φ) = φ`. -/
@[simp]
theorem ofNatFormula_encodeFormula {n : ℕ} (φ : ArithFormula n) :
    ofNatFormula n (encodeFormula φ) = φ :=
  decodeFormulaAux_encodeFormula φ _ (Nat.lt_succ_self _)

/-- Injectivity of `encodeFormula` at fixed variable arity `n`. -/
theorem encodeFormula_injective (n : ℕ) : Function.Injective (encodeFormula (n := n)) :=
  Function.LeftInverse.injective ofNatFormula_encodeFormula

/-- Injectivity of closed-sentence Gödel coding `godelCode`. -/
theorem godelCode_injective : Function.Injective godelCode :=
  encodeFormula_injective 0

instance instEncodableArithTerm (n : ℕ) : Encodable (ArithTerm n) where
  encode := encodeTerm
  decode k := if encodeTerm (ofNatTerm n k) = k then some (ofNatTerm n k) else none
  encodek t := by simp

instance instEncodableArithFormula (n : ℕ) : Encodable (ArithFormula n) where
  encode := encodeFormula
  decode k := if encodeFormula (ofNatFormula n k) = k then some (ofNatFormula n k) else none
  encodek φ := by simp

end PaperLib.Logic.Arithmetic
