module

public import Mathlib.SetTheory.ZFC.Basic

/-!
# First-Order Set Syntax, Restricted Negation-Free Formulas, and Constructive ZF Axioms

This module defines well-scoped De Bruijn syntax (`Forcing.SetTerm P n`, `Forcing.SetFormula P n`)
for first-order set theory in signature `{≈, ∈}` with parameters `p : P`, bounded quantifiers
(`bex`, `ball`), substitution (`subst`), closing (`close`), parameter functoriality (`map`),
syntactic predicates (`IsNegFree`, `IsRestricted`), classical ground truth (`HoldsZF`, `HoldsZF0`,
`HoldsZFClosed`), and standard constructive $\mathrm{IZF}$ sentences and axiom schemas alongside
the comprehension paradox sentence (`comprehensionParadoxSentence`) and ground verification of
`infinitySentence` on `ZFSet.omega`.

## Main declarations

- `Forcing.SetTerm`, `Forcing.SetTerm.shift`, `Forcing.SetTerm.subst`,
  `Forcing.SetTerm.liftSubst`, `Forcing.SetTerm.map`, `Forcing.SetTerm.eval`,
  `Forcing.SetTerm.paramOfZero`.
- `Forcing.SetFormula`, `Forcing.SetFormula.biimp`, `Forcing.SetFormula.bex`,
  `Forcing.SetFormula.ball`, `Forcing.SetFormula.size`, `Forcing.SetFormula.negCount`,
  `Forcing.SetFormula.unneg`, `Forcing.SetFormula.negPow`, `Forcing.SetFormula.subst`,
  `Forcing.SetFormula.inst`, `Forcing.SetFormula.inst1`, `Forcing.SetFormula.close`,
  `Forcing.SetFormula.close_subst`, `Forcing.SetFormula.map`.
- `Forcing.SetFormula.IsNegFree`, `Forcing.SetFormula.IsRestricted`.
- `Forcing.SetFormula.HoldsZF`, `Forcing.SetFormula.HoldsZF0`,
  `Forcing.SetFormula.HoldsZFClosed`.
- `Forcing.SetFormula.extensionalitySentence`, `Forcing.SetFormula.extensionalityBidirSentence`,
  `Forcing.SetFormula.pairingSentence`, `Forcing.SetFormula.unionSentence`,
  `Forcing.SetFormula.powersetSentence`, `Forcing.SetFormula.separationAxiom`,
  `Forcing.SetFormula.collectionAxiom`, `Forcing.SetFormula.emptySetSentence`,
  `Forcing.SetFormula.infinitySentence`, `Forcing.SetFormula.inductionAxiom`,
  `Forcing.SetFormula.comprehensionParadoxSentence`,
  `Forcing.SetFormula.holdsZF0_infinitySentence`.

## References

* Aldo Figallo-Orellano, Juan Sebastián Slagter, *Paraconsistent models of Zermelo-Fraenkel set
  theory*, arXiv:2210.08070 (2022) (source licensed under CC0 1.0).
-/

universe u v w

@[expose] public section

open Function

namespace Forcing

/-! ### Well-Scoped Set Terms -/

/-- Well-scoped first-order set terms in `n` bound variables with parameter type `P`. -/
inductive SetTerm (P : Type u) : ℕ → Type u where
  /-- De Bruijn bound variable `0 ≤ i < n`. -/
  | bvar {n : ℕ} : Fin n → SetTerm P n
  /-- Ground parameter `p : P`. -/
  | param {n : ℕ} : P → SetTerm P n
  deriving DecidableEq

namespace SetTerm

section Basic

variable {P : Type u} {Q : Type v} {R : Type w}

/-- Shift a term from context `n` to context `n + 1` (weakening by one outer binder). -/
def shift {n : ℕ} : SetTerm P n → SetTerm P (n + 1)
  | .bvar i => .bvar i.succ
  | .param p => .param p

/-- Substitute terms `σ : Fin n → SetTerm P m` into a term in context `n`. -/
def subst {n m : ℕ} (σ : Fin n → SetTerm P m) : SetTerm P n → SetTerm P m
  | .bvar i => σ i
  | .param p => .param p

/-- Lift a substitution `σ : Fin n → SetTerm P m` under one binder. -/
def liftSubst {n m : ℕ} (σ : Fin n → SetTerm P m) : Fin (n + 1) → SetTerm P (m + 1) :=
  Fin.cases (.bvar 0) (fun i ↦ (σ i).shift)

/-- Evaluate a term under a bound-variable assignment `ρ : Fin n → α` and parameter map
`ι : P → α`. -/
def eval {α : Type w} {n : ℕ} (ρ : Fin n → α) (ι : P → α) : SetTerm P n → α
  | .bvar i => ρ i
  | .param p => ι p

/-- Functorial parameter map `P → Q` on set terms. -/
def map (f : P → Q) {n : ℕ} : SetTerm P n → SetTerm Q n
  | .bvar i => .bvar i
  | .param p => .param (f p)

/-- Extract the underlying parameter from a closed term `t : SetTerm P 0`. -/
def paramOfZero : SetTerm P 0 → P
  | .bvar i => Fin.elim0 i
  | .param p => p

@[simp] theorem shift_bvar {n : ℕ} (i : Fin n) : (bvar i : SetTerm P n).shift = .bvar i.succ := rfl

@[simp] theorem shift_param {n : ℕ} (p : P) : (param p : SetTerm P n).shift = .param p := rfl

@[simp] theorem subst_bvar {n m : ℕ} (σ : Fin n → SetTerm P m) (i : Fin n) :
    (bvar i : SetTerm P n).subst σ = σ i := rfl

@[simp] theorem subst_param {n m : ℕ} (σ : Fin n → SetTerm P m) (p : P) :
    (param p : SetTerm P n).subst σ = .param p := rfl

@[simp] theorem eval_bvar {α : Type w} {n : ℕ} (ρ : Fin n → α) (ι : P → α) (i : Fin n) :
    (bvar i : SetTerm P n).eval ρ ι = ρ i := rfl

@[simp] theorem eval_param {α : Type w} {n : ℕ} (ρ : Fin n → α) (ι : P → α) (p : P) :
    (param p : SetTerm P n).eval ρ ι = ι p := rfl

@[simp] theorem map_bvar (f : P → Q) {n : ℕ} (i : Fin n) :
    (bvar i : SetTerm P n).map f = .bvar i := rfl

@[simp] theorem map_param (f : P → Q) {n : ℕ} (p : P) :
    (param p : SetTerm P n).map f = .param (f p) := rfl

@[simp] theorem paramOfZero_param (p : P) : paramOfZero (.param p) = p := rfl

@[simp] theorem param_paramOfZero : ∀ t : SetTerm P 0, SetTerm.param (paramOfZero t) = t
  | .bvar i => Fin.elim0 i
  | .param _ => rfl

@[simp] theorem liftSubst_zero {n m : ℕ} (σ : Fin n → SetTerm P m) :
    liftSubst σ 0 = .bvar 0 := rfl

@[simp] theorem liftSubst_succ {n m : ℕ} (σ : Fin n → SetTerm P m) (i : Fin n) :
    liftSubst σ i.succ = (σ i).shift := rfl

@[simp] theorem subst_id {n : ℕ} : ∀ t : SetTerm P n, t.subst .bvar = t
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem subst_subst {n m k : ℕ} (τ : Fin m → SetTerm P k) (σ : Fin n → SetTerm P m) :
    ∀ t : SetTerm P n, (t.subst σ).subst τ = t.subst (fun i ↦ (σ i).subst τ)
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem subst_shift_liftSubst {n m : ℕ} (σ : Fin n → SetTerm P m) :
    ∀ t : SetTerm P n, t.shift.subst (liftSubst σ) = (t.subst σ).shift
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem eval_shift {α : Type w} {n : ℕ} (a : α) (ρ : Fin n → α) (ι : P → α) :
    ∀ t : SetTerm P n, t.shift.eval (Fin.cases a ρ) ι = t.eval ρ ι
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem eval_subst {α : Type w} {n m : ℕ} (σ : Fin n → SetTerm P m) (ρ : Fin m → α)
    (ι : P → α) : ∀ t : SetTerm P n, (t.subst σ).eval ρ ι = t.eval (fun i ↦ (σ i).eval ρ ι) ι
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem map_shift (f : P → Q) {n : ℕ} :
    ∀ t : SetTerm P n, (t.shift).map f = (t.map f).shift
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem map_subst (f : P → Q) {n m : ℕ} (σ : Fin n → SetTerm P m) :
    ∀ t : SetTerm P n, (t.subst σ).map f = (t.map f).subst (fun i ↦ (σ i).map f)
  | .bvar _ => rfl
  | .param _ => rfl

theorem map_liftSubst (f : P → Q) {n m : ℕ} (σ : Fin n → SetTerm P m) :
    (fun i : Fin (n + 1) ↦ (liftSubst σ i).map f) = liftSubst (fun i ↦ (σ i).map f) := by
  funext i
  exact Fin.cases rfl (fun j ↦ map_shift f (σ j)) i

@[simp] theorem paramOfZero_map (f : P → Q) :
    ∀ t : SetTerm P 0, (t.map f).paramOfZero = f t.paramOfZero
  | .bvar i => Fin.elim0 i
  | .param _ => rfl

@[simp] theorem map_id {n : ℕ} : ∀ t : SetTerm P n, t.map id = t
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem map_comp (g : Q → R) (f : P → Q) {n : ℕ} :
    ∀ t : SetTerm P n, (t.map f).map g = t.map (g ∘ f)
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem eval_map {α : Type w} {n : ℕ} (f : P → Q) (ρ : Fin n → α) (ι : Q → α) :
    ∀ t : SetTerm P n, (t.map f).eval ρ ι = t.eval ρ (ι ∘ f)
  | .bvar _ => rfl
  | .param _ => rfl

end Basic

end SetTerm

/-! ### Well-Scoped First-Order Set Formulas -/

/-- Well-scoped first-order set formulas with `n` free De Bruijn variables and parameters
in `P`, in signature `{≈, ∈}` over `{∧, ∨, →, ¬, ∃, ∀}`. -/
inductive SetFormula (P : Type u) : ℕ → Type u where
  /-- Atomic equality `t₁ ≈ t₂`. -/
  | eq {n : ℕ} : SetTerm P n → SetTerm P n → SetFormula P n
  /-- Atomic membership `t₁ ∈ t₂`. -/
  | mem {n : ℕ} : SetTerm P n → SetTerm P n → SetFormula P n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} : SetFormula P n → SetFormula P n → SetFormula P n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} : SetFormula P n → SetFormula P n → SetFormula P n
  /-- Implication `φ → ψ`. -/
  | imp {n : ℕ} : SetFormula P n → SetFormula P n → SetFormula P n
  /-- Negation `¬φ`. -/
  | neg {n : ℕ} : SetFormula P n → SetFormula P n
  /-- Existential quantification `∃ x, φ(x)`. -/
  | ex {n : ℕ} : SetFormula P (n + 1) → SetFormula P n
  /-- Universal quantification `∀ x, φ(x)`. -/
  | all {n : ℕ} : SetFormula P (n + 1) → SetFormula P n

namespace SetFormula

section Operations

variable {P : Type u} {Q : Type v} {R : Type w}

/-- Syntactic bi-implication `(φ → ψ) ∧ (ψ → φ)`. -/
def biimp {n : ℕ} (φ ψ : SetFormula P n) : SetFormula P n :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Bounded existential quantifier `∃ y ∈ t, φ(y)`. -/
def bex {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) : SetFormula P n :=
  .ex (.and (.mem (.bvar 0) t.shift) φ)

/-- Bounded universal quantifier `∀ y ∈ t, φ(y)`. -/
def ball {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) : SetFormula P n :=
  .all (.imp (.mem (.bvar 0) t.shift) φ)

/-- Iterated outer negation `¬^k φ`. -/
@[simp] def negPow {n : ℕ} : ℕ → SetFormula P n → SetFormula P n
  | 0, φ => φ
  | k + 1, φ => .neg (negPow k φ)

theorem biimp_def {n : ℕ} (φ ψ : SetFormula P n) :
    biimp φ ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

theorem bex_def {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) :
    bex t φ = .ex (.and (.mem (.bvar 0) t.shift) φ) := rfl

theorem ball_def {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) :
    ball t φ = .all (.imp (.mem (.bvar 0) t.shift) φ) := rfl

/-- Number of leading outer negation constructors. -/
@[simp] def negCount {n : ℕ} : SetFormula P n → ℕ
  | .neg φ => φ.negCount + 1
  | _ => 0

/-- Strip all leading outer negation constructors. -/
@[simp] def unneg {n : ℕ} : SetFormula P n → SetFormula P n
  | .neg φ => φ.unneg
  | φ => φ

theorem unneg_ne_neg {n : ℕ} : ∀ φ ψ : SetFormula P n, φ.unneg ≠ .neg ψ
  | .neg φ, ψ => unneg_ne_neg φ ψ
  | .eq _ _, _ | .mem _ _, _ | .and _ _, _ | .or _ _, _ | .imp _ _, _ | .ex _, _ | .all _, _ =>
    fun h ↦ by cases h

theorem negPow_unneg {n : ℕ} : ∀ φ : SetFormula P n, negPow φ.negCount φ.unneg = φ
  | .neg φ => by simp [negPow_unneg φ]
  | .eq _ _ | .mem _ _ | .and _ _ | .or _ _ | .imp _ _ | .ex _ | .all _ => rfl

/-- Syntactic AST size used for well-founded recursion over closed formulas under instantiation.
-/
@[simp] def size {n : ℕ} : SetFormula P n → ℕ
  | .eq _ _ => 1
  | .mem _ _ => 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1
  | .neg φ => φ.size + 1
  | .ex φ => φ.size + 1
  | .all φ => φ.size + 1

theorem size_pos {n : ℕ} : ∀ φ : SetFormula P n, 0 < φ.size
  | .eq _ _ | .mem _ _ => by simp
  | .and _ _ | .or _ _ | .imp _ _ | .neg _ | .ex _ | .all _ => by simp

theorem size_unneg_le {n : ℕ} : ∀ φ : SetFormula P n, φ.unneg.size ≤ φ.size
  | .neg φ => (size_unneg_le φ).trans (Nat.le_succ _)
  | .eq _ _ | .mem _ _ | .and _ _ | .or _ _ | .imp _ _ | .ex _ | .all _ => le_rfl

/-- Substitute `σ : Fin n → SetTerm P m` simultaneously for the free variables of `φ`. -/
def subst {n m : ℕ} (σ : Fin n → SetTerm P m) : SetFormula P n → SetFormula P m
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .mem t₁ t₂ => .mem (t₁.subst σ) (t₂.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .ex φ => .ex (φ.subst (SetTerm.liftSubst σ))
  | .all φ => .all (φ.subst (SetTerm.liftSubst σ))

@[simp] theorem subst_eq {n m : ℕ} (σ : Fin n → SetTerm P m) (t₁ t₂ : SetTerm P n) :
    (SetFormula.eq t₁ t₂).subst σ = .eq (t₁.subst σ) (t₂.subst σ) := rfl

@[simp] theorem subst_mem {n m : ℕ} (σ : Fin n → SetTerm P m) (t₁ t₂ : SetTerm P n) :
    (SetFormula.mem t₁ t₂).subst σ = .mem (t₁.subst σ) (t₂.subst σ) := rfl

@[simp] theorem subst_and {n m : ℕ} (σ : Fin n → SetTerm P m) (φ ψ : SetFormula P n) :
    (SetFormula.and φ ψ).subst σ = .and (φ.subst σ) (ψ.subst σ) := rfl

@[simp] theorem subst_or {n m : ℕ} (σ : Fin n → SetTerm P m) (φ ψ : SetFormula P n) :
    (SetFormula.or φ ψ).subst σ = .or (φ.subst σ) (ψ.subst σ) := rfl

@[simp] theorem subst_imp {n m : ℕ} (σ : Fin n → SetTerm P m) (φ ψ : SetFormula P n) :
    (SetFormula.imp φ ψ).subst σ = .imp (φ.subst σ) (ψ.subst σ) := rfl

@[simp] theorem subst_neg {n m : ℕ} (σ : Fin n → SetTerm P m) (φ : SetFormula P n) :
    (SetFormula.neg φ).subst σ = .neg (φ.subst σ) := rfl

@[simp] theorem subst_ex {n m : ℕ} (σ : Fin n → SetTerm P m) (φ : SetFormula P (n + 1)) :
    (SetFormula.ex φ).subst σ = .ex (φ.subst (SetTerm.liftSubst σ)) := rfl

@[simp] theorem subst_all {n m : ℕ} (σ : Fin n → SetTerm P m) (φ : SetFormula P (n + 1)) :
    (SetFormula.all φ).subst σ = .all (φ.subst (SetTerm.liftSubst σ)) := rfl

/-- Instantiate the innermost bound variable `0` of `φ : SetFormula P (n + 1)` with `t`. -/
def inst {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) : SetFormula P n :=
  φ.subst (Fin.cases t SetTerm.bvar)

/-- Definitional unfolding of `SetFormula.inst`. -/
theorem inst_def {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) :
    φ.inst t = φ.subst (Fin.cases t SetTerm.bvar) := rfl

/-- Instantiate the single free variable of `φ : SetFormula P 1` with ground parameter `p : P`. -/
def inst1 (p : P) (φ : SetFormula P 1) : SetFormula P 0 :=
  φ.inst (.param p)

/-- Definitional unfolding of `SetFormula.inst1`. -/
theorem inst1_def (p : P) (φ : SetFormula P 1) :
    φ.inst1 p = φ.inst (.param p) := rfl

/-- Close an `n`-variable formula `φ : SetFormula P n` by assigning parameters `ρ : Fin n → P`. -/
def close {n : ℕ} (ρ : Fin n → P) (φ : SetFormula P n) : SetFormula P 0 :=
  φ.subst (fun i ↦ .param (ρ i))

/-- Definitional unfolding of `SetFormula.close`. -/
theorem close_def {n : ℕ} (ρ : Fin n → P) (φ : SetFormula P n) :
    φ.close ρ = φ.subst (fun i ↦ .param (ρ i)) := rfl

/-- Functorial parameter map `P → Q` on formulas. -/
def map (f : P → Q) {n : ℕ} : SetFormula P n → SetFormula Q n
  | .eq t₁ t₂ => .eq (t₁.map f) (t₂.map f)
  | .mem t₁ t₂ => .mem (t₁.map f) (t₂.map f)
  | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .or φ ψ => .or (φ.map f) (ψ.map f)
  | .imp φ ψ => .imp (φ.map f) (ψ.map f)
  | .neg φ => .neg (φ.map f)
  | .ex φ => .ex (φ.map f)
  | .all φ => .all (φ.map f)

@[simp] theorem map_eq (f : P → Q) {n : ℕ} (t₁ t₂ : SetTerm P n) :
    (SetFormula.eq t₁ t₂).map f = .eq (t₁.map f) (t₂.map f) := rfl

@[simp] theorem map_mem (f : P → Q) {n : ℕ} (t₁ t₂ : SetTerm P n) :
    (SetFormula.mem t₁ t₂).map f = .mem (t₁.map f) (t₂.map f) := rfl

@[simp] theorem map_and (f : P → Q) {n : ℕ} (φ ψ : SetFormula P n) :
    (SetFormula.and φ ψ).map f = .and (φ.map f) (ψ.map f) := rfl

@[simp] theorem map_or (f : P → Q) {n : ℕ} (φ ψ : SetFormula P n) :
    (SetFormula.or φ ψ).map f = .or (φ.map f) (ψ.map f) := rfl

@[simp] theorem map_imp (f : P → Q) {n : ℕ} (φ ψ : SetFormula P n) :
    (SetFormula.imp φ ψ).map f = .imp (φ.map f) (ψ.map f) := rfl

@[simp] theorem map_neg (f : P → Q) {n : ℕ} (φ : SetFormula P n) :
    (SetFormula.neg φ).map f = .neg (φ.map f) := rfl

@[simp] theorem map_ex (f : P → Q) {n : ℕ} (φ : SetFormula P (n + 1)) :
    (SetFormula.ex φ).map f = .ex (φ.map f) := rfl

@[simp] theorem map_all (f : P → Q) {n : ℕ} (φ : SetFormula P (n + 1)) :
    (SetFormula.all φ).map f = .all (φ.map f) := rfl

@[simp] theorem subst_biimp {n m : ℕ} (σ : Fin n → SetTerm P m) (φ ψ : SetFormula P n) :
    (biimp φ ψ).subst σ = biimp (φ.subst σ) (ψ.subst σ) := rfl

@[simp] theorem subst_bex {n m : ℕ} (σ : Fin n → SetTerm P m) (t : SetTerm P n)
    (φ : SetFormula P (n + 1)) :
    (bex t φ).subst σ = bex (t.subst σ) (φ.subst (SetTerm.liftSubst σ)) := by
  simp [bex_def]

@[simp] theorem subst_ball {n m : ℕ} (σ : Fin n → SetTerm P m) (t : SetTerm P n)
    (φ : SetFormula P (n + 1)) :
    (ball t φ).subst σ = ball (t.subst σ) (φ.subst (SetTerm.liftSubst σ)) := by
  simp [ball_def]

@[simp] theorem size_subst {n m : ℕ} (σ : Fin n → SetTerm P m) :
    ∀ φ : SetFormula P n, (φ.subst σ).size = φ.size
  | .eq _ _ | .mem _ _ => rfl
  | .and φ ψ | .or φ ψ | .imp φ ψ => by simp [size_subst σ φ, size_subst σ ψ]
  | .neg φ => by simp [size_subst σ φ]
  | .ex φ | .all φ => by simp [size_subst (SetTerm.liftSubst σ) φ]

@[simp] theorem size_inst {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) :
    (φ.inst t).size = φ.size :=
  size_subst _ φ

@[simp] theorem size_inst1 (p : P) (φ : SetFormula P 1) : (φ.inst1 p).size = φ.size :=
  size_inst _ φ

@[simp] theorem size_close {n : ℕ} (ρ : Fin n → P) (φ : SetFormula P n) :
    (φ.close ρ).size = φ.size :=
  size_subst _ φ

@[simp] theorem size_map (f : P → Q) {n : ℕ} :
    ∀ φ : SetFormula P n, (φ.map f).size = φ.size
  | .eq _ _ | .mem _ _ => rfl
  | .and φ ψ | .or φ ψ | .imp φ ψ => by simp [size_map f φ, size_map f ψ]
  | .neg φ | .ex φ | .all φ => by simp [size_map f φ]

private lemma liftSubst_comp {n m k : ℕ} (τ : Fin m → SetTerm P k) (σ : Fin n → SetTerm P m) :
    (fun i : Fin (n + 1) ↦ (SetTerm.liftSubst σ i).subst (SetTerm.liftSubst τ)) =
      SetTerm.liftSubst (fun i ↦ (σ i).subst τ) := by
  funext i
  exact Fin.cases rfl (fun j ↦ SetTerm.subst_shift_liftSubst τ (σ j)) i

theorem subst_subst {n m k : ℕ} (τ : Fin m → SetTerm P k) (σ : Fin n → SetTerm P m) :
    ∀ φ : SetFormula P n, (φ.subst σ).subst τ = φ.subst (fun i ↦ (σ i).subst τ)
  | .eq _ _ | .mem _ _ => by simp
  | .and φ ψ => by simp [subst_subst τ σ φ, subst_subst τ σ ψ]
  | .or φ ψ => by simp [subst_subst τ σ φ, subst_subst τ σ ψ]
  | .imp φ ψ => by simp [subst_subst τ σ φ, subst_subst τ σ ψ]
  | .neg φ => by simp [subst_subst τ σ φ]
  | .ex φ => by
      simp only [subst_ex]
      congr 1
      rw [subst_subst (SetTerm.liftSubst τ) (SetTerm.liftSubst σ) φ, liftSubst_comp]
  | .all φ => by
      simp only [subst_all]
      congr 1
      rw [subst_subst (SetTerm.liftSubst τ) (SetTerm.liftSubst σ) φ, liftSubst_comp]

private lemma liftSubst_bvar (n : ℕ) :
    SetTerm.liftSubst (@SetTerm.bvar P n) = @SetTerm.bvar P (n + 1) := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

@[simp] theorem subst_bvar_eq {n : ℕ} : ∀ φ : SetFormula P n, φ.subst SetTerm.bvar = φ
  | .eq _ _ | .mem _ _ => by simp
  | .and φ ψ => by simp [subst_bvar_eq φ, subst_bvar_eq ψ]
  | .or φ ψ => by simp [subst_bvar_eq φ, subst_bvar_eq ψ]
  | .imp φ ψ => by simp [subst_bvar_eq φ, subst_bvar_eq ψ]
  | .neg φ => by simp [subst_bvar_eq φ]
  | .ex φ => by simp only [subst_ex, liftSubst_bvar]; rw [subst_bvar_eq φ]
  | .all φ => by simp only [subst_all, liftSubst_bvar]; rw [subst_bvar_eq φ]

private lemma subst_param_eval {n : ℕ} (ρ : Fin n → P) :
    ∀ t : SetTerm P n,
      t.subst (fun i ↦ (.param (ρ i) : SetTerm P 0)) = (.param (t.eval ρ id) : SetTerm P 0)
  | .bvar _ => rfl
  | .param _ => rfl

@[simp] theorem close_subst {n m : ℕ} (ρ : Fin m → P) (σ : Fin n → SetTerm P m)
    (φ : SetFormula P n) :
    (φ.subst σ).close ρ = φ.close (fun i ↦ (σ i).eval ρ id) := by
  rw [close_def, close_def, subst_subst]
  congr 1
  funext i
  exact subst_param_eval ρ (σ i)

@[simp] theorem inst1_subst_liftSubst {n : ℕ} (p : P) (ρ : Fin n → P) (φ : SetFormula P (n + 1)) :
    (φ.subst (SetTerm.liftSubst (fun i ↦ .param (ρ i)))).inst1 p = φ.close (Fin.cases p ρ) := by
  rw [inst1_def, inst_def, close_def, subst_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

@[simp] theorem close_eq {n : ℕ} (ρ : Fin n → P) (t₁ t₂ : SetTerm P n) :
    (SetFormula.eq t₁ t₂).close ρ = .eq (.param (t₁.eval ρ id)) (.param (t₂.eval ρ id)) := by
  simp [close_def, subst_param_eval]

@[simp] theorem close_mem {n : ℕ} (ρ : Fin n → P) (t₁ t₂ : SetTerm P n) :
    (SetFormula.mem t₁ t₂).close ρ = .mem (.param (t₁.eval ρ id)) (.param (t₂.eval ρ id)) := by
  simp [close_def, subst_param_eval]

@[simp] theorem close_and {n : ℕ} (ρ : Fin n → P) (φ ψ : SetFormula P n) :
    (SetFormula.and φ ψ).close ρ = .and (φ.close ρ) (ψ.close ρ) := rfl

@[simp] theorem close_or {n : ℕ} (ρ : Fin n → P) (φ ψ : SetFormula P n) :
    (SetFormula.or φ ψ).close ρ = .or (φ.close ρ) (ψ.close ρ) := rfl

@[simp] theorem close_imp {n : ℕ} (ρ : Fin n → P) (φ ψ : SetFormula P n) :
    (SetFormula.imp φ ψ).close ρ = .imp (φ.close ρ) (ψ.close ρ) := rfl

@[simp] theorem close_biimp {n : ℕ} (ρ : Fin n → P) (φ ψ : SetFormula P n) :
    (biimp φ ψ).close ρ = biimp (φ.close ρ) (ψ.close ρ) := rfl

@[simp] theorem close_neg {n : ℕ} (ρ : Fin n → P) (φ : SetFormula P n) :
    (SetFormula.neg φ).close ρ = .neg (φ.close ρ) := rfl

@[simp] theorem close_zero (ρ : Fin 0 → P) (φ : SetFormula P 0) : φ.close ρ = φ := by
  have h : (fun i : Fin 0 ↦ SetTerm.param (ρ i)) = SetTerm.bvar := funext fun i ↦ Fin.elim0 i
  rw [close_def, h, subst_bvar_eq]

@[simp] theorem map_biimp (f : P → Q) {n : ℕ} (φ ψ : SetFormula P n) :
    (biimp φ ψ).map f = biimp (φ.map f) (ψ.map f) := rfl

@[simp] theorem map_bex (f : P → Q) {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) :
    (bex t φ).map f = bex (t.map f) (φ.map f) := by
  simp [bex_def]

@[simp] theorem map_ball (f : P → Q) {n : ℕ} (t : SetTerm P n) (φ : SetFormula P (n + 1)) :
    (ball t φ).map f = ball (t.map f) (φ.map f) := by
  simp [ball_def]

@[simp] theorem map_subst (f : P → Q) {n m : ℕ} (σ : Fin n → SetTerm P m) :
    ∀ φ : SetFormula P n, (φ.subst σ).map f = (φ.map f).subst (fun i ↦ (σ i).map f)
  | .eq _ _ | .mem _ _ => by simp
  | .and φ ψ => by simp [map_subst f σ φ, map_subst f σ ψ]
  | .or φ ψ => by simp [map_subst f σ φ, map_subst f σ ψ]
  | .imp φ ψ => by simp [map_subst f σ φ, map_subst f σ ψ]
  | .neg φ => by simp [map_subst f σ φ]
  | .ex φ => by
      simp only [map_ex, subst_ex]
      congr 1
      rw [map_subst f (SetTerm.liftSubst σ) φ, SetTerm.map_liftSubst]
  | .all φ => by
      simp only [map_all, subst_all]
      congr 1
      rw [map_subst f (SetTerm.liftSubst σ) φ, SetTerm.map_liftSubst]

@[simp] theorem map_inst1 (f : P → Q) (p : P) (φ : SetFormula P 1) :
    (φ.inst1 p).map f = (φ.map f).inst1 (f p) := by
  rw [inst1_def, inst1_def, inst_def, inst_def, map_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

@[simp] theorem map_close (f : P → Q) {n : ℕ} (ρ : Fin n → P) (φ : SetFormula P n) :
    (φ.close ρ).map f = (φ.map f).close (f ∘ ρ) := by
  rw [close_def, close_def, map_subst]
  rfl

@[simp] theorem map_id {n : ℕ} : ∀ φ : SetFormula P n, φ.map id = φ
  | .eq _ _ | .mem _ _ => by simp
  | .and φ ψ | .or φ ψ | .imp φ ψ => by simp [map_id φ, map_id ψ]
  | .neg φ | .ex φ | .all φ => by simp [map_id φ]

@[simp] theorem map_comp (g : Q → R) (f : P → Q) {n : ℕ} :
    ∀ φ : SetFormula P n, (φ.map f).map g = φ.map (g ∘ f)
  | .eq _ _ | .mem _ _ => by simp
  | .and φ ψ | .or φ ψ | .imp φ ψ => by simp [map_comp g f φ, map_comp g f ψ]
  | .neg φ | .ex φ | .all φ => by simp [map_comp g f φ]

end Operations

/-! ### Negation-Free and Restricted ($\Delta_0$) Fragments -/

section Fragments

variable {P : Type u} {Q : Type v}

/-- Predicate stating that a formula `φ` contains no negation constructor `.neg`. -/
@[simp] def IsNegFree : ∀ {n : ℕ}, SetFormula P n → Prop
  | _, .eq _ _ => True
  | _, .mem _ _ => True
  | _, .and φ ψ => φ.IsNegFree ∧ ψ.IsNegFree
  | _, .or φ ψ => φ.IsNegFree ∧ ψ.IsNegFree
  | _, .imp φ ψ => φ.IsNegFree ∧ ψ.IsNegFree
  | _, .neg _ => False
  | _, .ex φ => φ.IsNegFree
  | _, .all φ => φ.IsNegFree

@[simp] theorem isNegFree_biimp {n : ℕ} {φ ψ : SetFormula P n} :
    (biimp φ ψ).IsNegFree ↔ φ.IsNegFree ∧ ψ.IsNegFree := by
  simp only [biimp_def, IsNegFree]
  tauto

@[simp] theorem isNegFree_bex {n : ℕ} (t : SetTerm P n) {φ : SetFormula P (n + 1)} :
    (bex t φ).IsNegFree ↔ φ.IsNegFree := by
  simp [bex_def]

@[simp] theorem isNegFree_ball {n : ℕ} (t : SetTerm P n) {φ : SetFormula P (n + 1)} :
    (ball t φ).IsNegFree ↔ φ.IsNegFree := by
  simp [ball_def]

@[simp] theorem isNegFree_subst {n m : ℕ} (σ : Fin n → SetTerm P m) :
    ∀ {φ : SetFormula P n}, (φ.subst σ).IsNegFree ↔ φ.IsNegFree
  | .eq _ _ | .mem _ _ | .neg _ => by simp
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp [isNegFree_subst σ (φ := φ), isNegFree_subst σ (φ := ψ)]
  | .ex φ | .all φ => isNegFree_subst (SetTerm.liftSubst σ) (φ := φ)

@[simp] theorem isNegFree_inst1 (p : P) {φ : SetFormula P 1} :
    (φ.inst1 p).IsNegFree ↔ φ.IsNegFree :=
  isNegFree_subst _

@[simp] theorem isNegFree_close {n : ℕ} (ρ : Fin n → P) {φ : SetFormula P n} :
    (φ.close ρ).IsNegFree ↔ φ.IsNegFree :=
  isNegFree_subst _

@[simp] theorem isNegFree_map (f : P → Q) :
    ∀ {n : ℕ} {φ : SetFormula P n}, (φ.map f).IsNegFree ↔ φ.IsNegFree
  | _, .eq _ _ | _, .mem _ _ | _, .neg _ => by simp
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => by
      simp [isNegFree_map f (φ := φ), isNegFree_map f (φ := ψ)]
  | _, .ex φ | _, .all φ => isNegFree_map f (φ := φ)

/-- A formula is **restricted** ($\Delta_0$) if every quantifier occurs in the bounded form
`bex t ψ` (`∃ y ∈ t, ψ`) or `ball t ψ` (`∀ y ∈ t, ψ`). -/
inductive IsRestricted : ∀ {n : ℕ}, SetFormula P n → Prop
  | eq {n : ℕ} (t₁ t₂ : SetTerm P n) : IsRestricted (.eq t₁ t₂)
  | mem {n : ℕ} (t₁ t₂ : SetTerm P n) : IsRestricted (.mem t₁ t₂)
  | and {n : ℕ} {φ ψ : SetFormula P n} : IsRestricted φ → IsRestricted ψ → IsRestricted (.and φ ψ)
  | or {n : ℕ} {φ ψ : SetFormula P n} : IsRestricted φ → IsRestricted ψ → IsRestricted (.or φ ψ)
  | imp {n : ℕ} {φ ψ : SetFormula P n} : IsRestricted φ → IsRestricted ψ → IsRestricted (.imp φ ψ)
  | neg {n : ℕ} {φ : SetFormula P n} : IsRestricted φ → IsRestricted (.neg φ)
  | bex {n : ℕ} (t : SetTerm P n) {φ : SetFormula P (n + 1)} :
      IsRestricted φ → IsRestricted (bex t φ)
  | ball {n : ℕ} (t : SetTerm P n) {φ : SetFormula P (n + 1)} :
      IsRestricted φ → IsRestricted (ball t φ)

theorem IsRestricted.biimp {n : ℕ} {φ ψ : SetFormula P n} (hφ : φ.IsRestricted)
    (hψ : ψ.IsRestricted) : (biimp φ ψ).IsRestricted :=
  .and (.imp hφ hψ) (.imp hψ hφ)

theorem IsRestricted.subst {n m : ℕ} (σ : Fin n → SetTerm P m) {φ : SetFormula P n}
    (h : φ.IsRestricted) : (φ.subst σ).IsRestricted := by
  induction h generalizing m with
  | eq t₁ t₂ => exact .eq _ _
  | mem t₁ t₂ => exact .mem _ _
  | and _ _ ih₁ ih₂ => exact .and (ih₁ σ) (ih₂ σ)
  | or _ _ ih₁ ih₂ => exact .or (ih₁ σ) (ih₂ σ)
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ σ) (ih₂ σ)
  | neg _ ih => exact .neg (ih σ)
  | bex t _ ih => rw [subst_bex]; exact .bex _ (ih (SetTerm.liftSubst σ))
  | ball t _ ih => rw [subst_ball]; exact .ball _ (ih (SetTerm.liftSubst σ))

theorem IsRestricted.inst1 (p : P) {φ : SetFormula P 1} (h : φ.IsRestricted) :
    (φ.inst1 p).IsRestricted :=
  h.subst _

theorem IsRestricted.close {n : ℕ} (ρ : Fin n → P) {φ : SetFormula P n} (h : φ.IsRestricted) :
    (φ.close ρ).IsRestricted :=
  h.subst _

theorem IsRestricted.map (f : P → Q) {n : ℕ} {φ : SetFormula P n} (h : φ.IsRestricted) :
    (φ.map f).IsRestricted := by
  induction h with
  | eq t₁ t₂ => exact .eq _ _
  | mem t₁ t₂ => exact .mem _ _
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | neg _ ih => exact .neg ih
  | bex t _ ih => rw [map_bex]; exact .bex _ ih
  | ball t _ ih => rw [map_ball]; exact .ball _ ih

/-- Benchmark positive/negative witness: `∃ x ∈ y, x ∈ x` is restricted and negation-free, while
`∃ x, x ∈ x` is negation-free but not restricted. -/
theorem exists_restricted_and_unrestricted_examples :
    let ψ₁ : SetFormula P 1 := bex (.bvar 0) (.mem (.bvar 0) (.bvar 0))
    let ψ₂ : SetFormula P 0 := .ex (.mem (.bvar 0) (.bvar 0))
    ψ₁.IsRestricted ∧ ψ₁.IsNegFree ∧ ¬ ψ₂.IsRestricted ∧ ψ₂.IsNegFree := by
  refine ⟨.bex (.bvar 0) (.mem _ _), by simp, fun h ↦ ?_, by simp⟩
  cases h

end Fragments

/-! ### Classical Ground `ZFSet` Semantics -/

section GroundSemantics

variable {P : Type u} {Q : Type v}

/-- Tarski truth definition for `SetFormula P n` interpreted in `ZFSet.{w}` under bound-variable
assignment `ρ : Fin n → ZFSet.{w}` and parameter interpretation `ι : P → ZFSet.{w}`. -/
def HoldsZF (ι : P → ZFSet.{w}) : ∀ {n : ℕ}, (Fin n → ZFSet.{w}) → SetFormula P n → Prop
  | _, ρ, .eq t₁ t₂ => t₁.eval ρ ι = t₂.eval ρ ι
  | _, ρ, .mem t₁ t₂ => t₁.eval ρ ι ∈ t₂.eval ρ ι
  | _, ρ, .and φ ψ => HoldsZF ι ρ φ ∧ HoldsZF ι ρ ψ
  | _, ρ, .or φ ψ => HoldsZF ι ρ φ ∨ HoldsZF ι ρ ψ
  | _, ρ, .imp φ ψ => HoldsZF ι ρ φ → HoldsZF ι ρ ψ
  | _, ρ, .neg φ => ¬ HoldsZF ι ρ φ
  | _, ρ, .ex φ => ∃ x : ZFSet.{w}, HoldsZF ι (Fin.cases x ρ) φ
  | _, ρ, .all φ => ∀ x : ZFSet.{w}, HoldsZF ι (Fin.cases x ρ) φ

/-- Ground `ZFSet.{w}` truth of a sentence `φ : SetFormula P 0` with parameters interpreted
by `ι : P → ZFSet.{w}`. -/
def HoldsZF0 (ι : P → ZFSet.{w}) (φ : SetFormula P 0) : Prop :=
  HoldsZF ι Fin.elim0 φ

/-- Ground `ZFSet.{u}` truth of a parameter-free sentence `φ : SetFormula PEmpty.{u + 1} 0`. -/
def HoldsZFClosed (φ : SetFormula PEmpty.{u + 1} 0) : Prop :=
  HoldsZF0.{u, u} PEmpty.elim φ

@[simp] theorem holdsZF_eq (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (t₁ t₂ : SetTerm P n) :
    HoldsZF ι ρ (.eq t₁ t₂) ↔ t₁.eval ρ ι = t₂.eval ρ ι := Iff.rfl

@[simp] theorem holdsZF_mem (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (t₁ t₂ : SetTerm P n) :
    HoldsZF ι ρ (.mem t₁ t₂) ↔ t₁.eval ρ ι ∈ t₂.eval ρ ι := Iff.rfl

@[simp] theorem holdsZF_and (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (φ ψ : SetFormula P n) :
    HoldsZF ι ρ (.and φ ψ) ↔ HoldsZF ι ρ φ ∧ HoldsZF ι ρ ψ := Iff.rfl

@[simp] theorem holdsZF_or (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (φ ψ : SetFormula P n) :
    HoldsZF ι ρ (.or φ ψ) ↔ HoldsZF ι ρ φ ∨ HoldsZF ι ρ ψ := Iff.rfl

@[simp] theorem holdsZF_imp (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (φ ψ : SetFormula P n) :
    HoldsZF ι ρ (.imp φ ψ) ↔ (HoldsZF ι ρ φ → HoldsZF ι ρ ψ) := Iff.rfl

@[simp] theorem holdsZF_neg (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (φ : SetFormula P n) :
    HoldsZF ι ρ (.neg φ) ↔ ¬ HoldsZF ι ρ φ := Iff.rfl

@[simp] theorem holdsZF_ex (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (φ : SetFormula P (n + 1)) :
    HoldsZF ι ρ (.ex φ) ↔ ∃ x : ZFSet.{w}, HoldsZF ι (Fin.cases x ρ) φ := Iff.rfl

@[simp] theorem holdsZF_all (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (φ : SetFormula P (n + 1)) :
    HoldsZF ι ρ (.all φ) ↔ ∀ x : ZFSet.{w}, HoldsZF ι (Fin.cases x ρ) φ := Iff.rfl

/-- Definitional unfolding of `HoldsZF0`. -/
theorem holdsZF0_def (ι : P → ZFSet.{w}) (φ : SetFormula P 0) :
    HoldsZF0 ι φ = HoldsZF ι Fin.elim0 φ := rfl

@[grind =] theorem holdsZF0_iff (ι : P → ZFSet.{w}) (φ : SetFormula P 0) :
    HoldsZF0 ι φ ↔ HoldsZF ι Fin.elim0 φ := Iff.rfl

/-- Definitional unfolding of `HoldsZFClosed`. -/
theorem holdsZFClosed_def (φ : SetFormula PEmpty.{u + 1} 0) :
    HoldsZFClosed φ = HoldsZF0.{u, u} PEmpty.elim φ := rfl

@[grind =] theorem holdsZFClosed_iff (φ : SetFormula PEmpty.{u + 1} 0) :
    HoldsZFClosed φ ↔ HoldsZF0.{u, u} PEmpty.elim φ := Iff.rfl

@[simp] theorem holdsZF_biimp (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (φ ψ : SetFormula P n) : HoldsZF ι ρ (biimp φ ψ) ↔ (HoldsZF ι ρ φ ↔ HoldsZF ι ρ ψ) := by
  simp [biimp_def, iff_iff_implies_and_implies]

@[simp] theorem holdsZF_bex (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (t : SetTerm P n) (φ : SetFormula P (n + 1)) :
    HoldsZF ι ρ (bex t φ) ↔ ∃ x ∈ t.eval ρ ι, HoldsZF ι (Fin.cases x ρ) φ := by
  simp [bex_def]

@[simp] theorem holdsZF_ball (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w})
    (t : SetTerm P n) (φ : SetFormula P (n + 1)) :
    HoldsZF ι ρ (ball t φ) ↔ ∀ x ∈ t.eval ρ ι, HoldsZF ι (Fin.cases x ρ) φ := by
  simp [ball_def]

private lemma fin_cases_lift {n m : ℕ} (x : ZFSet.{w}) (σ : Fin n → SetTerm P m)
    (ρ : Fin m → ZFSet.{w}) (ι : P → ZFSet.{w}) :
    Fin.cases x (fun i ↦ (σ i).eval ρ ι) =
      fun j ↦ (SetTerm.liftSubst σ j).eval (Fin.cases x ρ) ι := by
  funext j
  exact Fin.cases rfl (fun k ↦ by simp [SetTerm.liftSubst]) j

theorem holdsZF_subst (ι : P → ZFSet.{w}) {n m : ℕ} (σ : Fin n → SetTerm P m)
    (ρ : Fin m → ZFSet.{w}) :
    ∀ φ : SetFormula P n, HoldsZF ι ρ (φ.subst σ) ↔ HoldsZF ι (fun i ↦ (σ i).eval ρ ι) φ
  | .eq _ _ | .mem _ _ => by simp
  | .and φ ψ => by simp [holdsZF_subst ι σ ρ φ, holdsZF_subst ι σ ρ ψ]
  | .or φ ψ => by simp [holdsZF_subst ι σ ρ φ, holdsZF_subst ι σ ρ ψ]
  | .imp φ ψ => by simp [holdsZF_subst ι σ ρ φ, holdsZF_subst ι σ ρ ψ]
  | .neg φ => by simp [holdsZF_subst ι σ ρ φ]
  | .ex φ => by
      simp only [subst_ex, holdsZF_ex]
      refine exists_congr fun x ↦ ?_
      rw [holdsZF_subst ι (SetTerm.liftSubst σ) (Fin.cases x ρ) φ, ← fin_cases_lift]
  | .all φ => by
      simp only [subst_all, holdsZF_all]
      refine forall_congr' fun x ↦ ?_
      rw [holdsZF_subst ι (SetTerm.liftSubst σ) (Fin.cases x ρ) φ, ← fin_cases_lift]

@[simp] theorem holdsZF0_inst1 (ι : P → ZFSet.{w}) (p : P) (φ : SetFormula P 1) :
    HoldsZF0 ι (φ.inst1 p) ↔ HoldsZF ι ![ι p] φ := by
  rw [holdsZF0_iff, inst1_def, inst_def, holdsZF_subst]
  exact iff_of_eq <| congrArg (fun ρ ↦ HoldsZF ι ρ φ) <| funext fun i ↦ by
    rw [Fin.eq_zero i]; rfl

@[simp] theorem holdsZF_map (f : P → Q) (ι : Q → ZFSet.{w}) {n : ℕ} (ρ : Fin n → ZFSet.{w}) :
    ∀ φ : SetFormula P n, HoldsZF ι ρ (φ.map f) ↔ HoldsZF (ι ∘ f) ρ φ
  | .eq _ _ | .mem _ _ => by simp
  | .and φ ψ => by simp [holdsZF_map f ι ρ φ, holdsZF_map f ι ρ ψ]
  | .or φ ψ => by simp [holdsZF_map f ι ρ φ, holdsZF_map f ι ρ ψ]
  | .imp φ ψ => by simp [holdsZF_map f ι ρ φ, holdsZF_map f ι ρ ψ]
  | .neg φ => by simp [holdsZF_map f ι ρ φ]
  | .ex φ => by
      simp only [map_ex, holdsZF_ex]
      exact exists_congr fun x ↦ holdsZF_map f ι (Fin.cases x ρ) φ
  | .all φ => by
      simp only [map_all, holdsZF_all]
      exact forall_congr' fun x ↦ holdsZF_map f ι (Fin.cases x ρ) φ

theorem holdsZF0_map (f : P → Q) (ι : Q → ZFSet.{w}) (φ : SetFormula P 0) :
    HoldsZF0 ι (φ.map f) ↔ HoldsZF0 (ι ∘ f) φ :=
  holdsZF_map f ι Fin.elim0 φ

theorem holdsZF0_close (ι : P → ZFSet.{w}) {n : ℕ} (ρ : Fin n → P) (φ : SetFormula P n) :
    HoldsZF0 ι (φ.close ρ) ↔ HoldsZF ι (ι ∘ ρ) φ := by
  rw [holdsZF0_iff, close_def]
  exact holdsZF_subst ι _ _ φ

end GroundSemantics

/-! ### Constructive $\mathrm{IZF}$ Axioms and Comprehension Paradox -/

section ZFCAxioms

variable {P : Type u} {Q : Type v}

/-- **Extensionality**: `∀ x ∀ y, (∀ z, z ∈ x ↔ z ∈ y) → x ≈ y`. -/
def extensionalitySentence : SetFormula P 0 :=
  .all (.all (.imp (.all (.biimp (.mem (.bvar 0) (.bvar 2)) (.mem (.bvar 0) (.bvar 1))))
    (.eq (.bvar 1) (.bvar 0))))

/-- **Bidirectional Extensionality**: `∀ x ∀ y, (∀ z, z ∈ x ↔ z ∈ y) ↔ x ≈ y`. -/
def extensionalityBidirSentence : SetFormula P 0 :=
  .all (.all (.biimp (.all (.biimp (.mem (.bvar 0) (.bvar 2)) (.mem (.bvar 0) (.bvar 1))))
    (.eq (.bvar 1) (.bvar 0))))

/-- **Pairing**: `∀ x ∀ y ∃ w ∀ z, z ∈ w ↔ z ≈ x ∨ z ≈ y`. -/
def pairingSentence : SetFormula P 0 :=
  .all (.all (.ex (.all (.biimp (.mem (.bvar 0) (.bvar 1))
    (.or (.eq (.bvar 0) (.bvar 3)) (.eq (.bvar 0) (.bvar 2)))))))

/-- **Union**: `∀ x ∃ w ∀ z, z ∈ w ↔ ∃ y ∈ x, z ∈ y`. -/
def unionSentence : SetFormula P 0 :=
  .all (.ex (.all (.biimp (.mem (.bvar 0) (.bvar 1))
    (bex (.bvar 2) (.mem (.bvar 1) (.bvar 0))))))

/-- **Powerset**: `∀ x ∃ w ∀ z, z ∈ w ↔ ∀ y ∈ z, y ∈ x`. -/
def powersetSentence : SetFormula P 0 :=
  .all (.ex (.all (.biimp (.mem (.bvar 0) (.bvar 1))
    (ball (.bvar 0) (.mem (.bvar 0) (.bvar 3))))))

/-- **Separation** axiom instance for `φ(z) : SetFormula P 1`:
`∀ x ∃ w ∀ z, z ∈ w ↔ z ∈ x ∧ φ(z)`. -/
def separationAxiom (φ : SetFormula P 1) : SetFormula P 0 :=
  .all (.ex (.all (.biimp (.mem (.bvar 0) (.bvar 1))
    (.and (.mem (.bvar 0) (.bvar 2)) (φ.subst (fun _ ↦ .bvar 0))))))

/-- **Collection** axiom instance for `φ(y, z) : SetFormula P 2`:
`∀ x, (∀ y ∈ x, ∃ z, φ(y, z)) → ∃ w, ∀ y ∈ x, ∃ z ∈ w, φ(y, z)`. -/
def collectionAxiom (φ : SetFormula P 2) : SetFormula P 0 :=
  .all (.imp
    (ball (.bvar 0) (.ex (φ.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0)))
    (.ex (ball (.bvar 1) (bex (.bvar 1)
      (φ.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0)))))

/-- **Positive Empty Set** axiom: `∃ x ∀ z, z ∈ x ↔ z ∈ z`. -/
def emptySetSentence : SetFormula P 0 :=
  .ex (.all (.biimp (.mem (.bvar 0) (.bvar 1)) (.mem (.bvar 0) (.bvar 0))))

/-- Negation-free restricted emptiness predicate `E(e) ≡ ∀ w ∈ e, w ∈ w`. -/
def infinityEmptyPred : SetFormula P 1 :=
  ball (.bvar 0) (.mem (.bvar 0) (.bvar 0))

/-- Negation-free restricted successor predicate
`S(y, s) ≡ y ∈ s ∧ (∀ u ∈ y, u ∈ s) ∧ (∀ u ∈ s, u ∈ y ∨ u ≈ y)` (with variable `0 ↦ y`, `1 ↦ s`). -/
def infinitySuccPred : SetFormula P 2 :=
  .and (.mem (.bvar 0) (.bvar 1))
    (.and (ball (.bvar 0) (.mem (.bvar 0) (.bvar 2)))
      (ball (.bvar 1) (.or (.mem (.bvar 0) (.bvar 1)) (.eq (.bvar 0) (.bvar 1)))))

/-- Negation-free restricted body of the Axiom of Infinity (`x = bvar 0`):
`(∃ e ∈ x, E(e)) ∧ ∀ y ∈ x, ∃ s ∈ x, S(y, s)`. -/
def infinityBody : SetFormula P 1 :=
  .and
    (bex (.bvar 0) (infinityEmptyPred.subst fun _ ↦ .bvar 0))
    (ball (.bvar 0) (bex (.bvar 1)
      (infinitySuccPred.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0)))

/-- **Infinity**: `∃ x, (∃ e ∈ x, ∀ w ∈ e, w ∈ w) ∧ ∀ y ∈ x, ∃ s ∈ x, S(y, s)`. -/
def infinitySentence : SetFormula P 0 :=
  .ex infinityBody

/-- **Induction** axiom instance for `φ(x) : SetFormula P 1`:
`(∀ x, (∀ y ∈ x, φ(y)) → φ(x)) → ∀ x, φ(x)`. -/
def inductionAxiom (φ : SetFormula P 1) : SetFormula P 0 :=
  .imp (.all (.imp (ball (.bvar 0) (φ.subst fun _ ↦ .bvar 0)) (φ.subst fun _ ↦ .bvar 0)))
    (.all (φ.subst fun _ ↦ .bvar 0))

/-- Universal comprehension paradox instance: `∃ x ∀ y, y ∈ x`. -/
def comprehensionParadoxSentence : SetFormula P 0 :=
  .ex (.all (.mem (.bvar 0) (.bvar 1)))

theorem extensionalitySentence_def :
    (extensionalitySentence : SetFormula P 0) =
      .all (.all (.imp (.all (.biimp (.mem (.bvar 0) (.bvar 2)) (.mem (.bvar 0) (.bvar 1))))
        (.eq (.bvar 1) (.bvar 0)))) := rfl

theorem extensionalityBidirSentence_def :
    (extensionalityBidirSentence : SetFormula P 0) =
      .all (.all (.biimp (.all (.biimp (.mem (.bvar 0) (.bvar 2)) (.mem (.bvar 0) (.bvar 1))))
        (.eq (.bvar 1) (.bvar 0)))) := rfl

theorem pairingSentence_def :
    (pairingSentence : SetFormula P 0) =
      .all (.all (.ex (.all (.biimp (.mem (.bvar 0) (.bvar 1))
        (.or (.eq (.bvar 0) (.bvar 3)) (.eq (.bvar 0) (.bvar 2))))))) := rfl

theorem unionSentence_def :
    (unionSentence : SetFormula P 0) =
      .all (.ex (.all (.biimp (.mem (.bvar 0) (.bvar 1))
        (bex (.bvar 2) (.mem (.bvar 1) (.bvar 0)))))) := rfl

theorem powersetSentence_def :
    (powersetSentence : SetFormula P 0) =
      .all (.ex (.all (.biimp (.mem (.bvar 0) (.bvar 1))
        (ball (.bvar 0) (.mem (.bvar 0) (.bvar 3)))))) := rfl

theorem separationAxiom_def (φ : SetFormula P 1) :
    separationAxiom φ =
      .all (.ex (.all (.biimp (.mem (.bvar 0) (.bvar 1))
        (.and (.mem (.bvar 0) (.bvar 2)) (φ.subst (fun _ ↦ .bvar 0)))))) := rfl

theorem collectionAxiom_def (φ : SetFormula P 2) :
    collectionAxiom φ =
      .all (.imp
        (ball (.bvar 0) (.ex (φ.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0)))
        (.ex (ball (.bvar 1) (bex (.bvar 1)
          (φ.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0))))) := rfl

theorem emptySetSentence_def :
    (emptySetSentence : SetFormula P 0) =
      .ex (.all (.biimp (.mem (.bvar 0) (.bvar 1)) (.mem (.bvar 0) (.bvar 0)))) := rfl

theorem infinityEmptyPred_def :
    (infinityEmptyPred : SetFormula P 1) = ball (.bvar 0) (.mem (.bvar 0) (.bvar 0)) := rfl

theorem infinitySuccPred_def :
    (infinitySuccPred : SetFormula P 2) =
      .and (.mem (.bvar 0) (.bvar 1))
        (.and (ball (.bvar 0) (.mem (.bvar 0) (.bvar 2)))
          (ball (.bvar 1) (.or (.mem (.bvar 0) (.bvar 1)) (.eq (.bvar 0) (.bvar 1))))) := rfl

theorem infinityBody_def :
    (infinityBody : SetFormula P 1) =
      .and
        (bex (.bvar 0) (infinityEmptyPred.subst fun _ ↦ .bvar 0))
        (ball (.bvar 0) (bex (.bvar 1)
          (infinitySuccPred.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0))) := rfl

theorem infinitySentence_def :
    (infinitySentence : SetFormula P 0) = .ex infinityBody := rfl

theorem inductionAxiom_def (φ : SetFormula P 1) :
    inductionAxiom φ =
      .imp (.all (.imp (ball (.bvar 0) (φ.subst fun _ ↦ .bvar 0)) (φ.subst fun _ ↦ .bvar 0)))
        (.all (φ.subst fun _ ↦ .bvar 0)) := rfl

theorem comprehensionParadoxSentence_def :
    (comprehensionParadoxSentence : SetFormula P 0) =
      .ex (.all (.mem (.bvar 0) (.bvar 1))) := rfl

@[simp] theorem isNegFree_infinityEmptyPred : (infinityEmptyPred : SetFormula P 1).IsNegFree := by
  simp [infinityEmptyPred_def]

@[simp] theorem isNegFree_infinitySuccPred : (infinitySuccPred : SetFormula P 2).IsNegFree := by
  simp [infinitySuccPred_def]

@[simp] theorem isNegFree_infinityBody : (infinityBody : SetFormula P 1).IsNegFree := by
  simp [infinityBody_def]

theorem isRestricted_infinityEmptyPred : (infinityEmptyPred : SetFormula P 1).IsRestricted :=
  .ball _ (.mem _ _)

theorem isRestricted_infinitySuccPred : (infinitySuccPred : SetFormula P 2).IsRestricted :=
  .and (.mem _ _) (.and (.ball _ (.mem _ _)) (.ball _ (.or (.mem _ _) (.eq _ _))))

theorem isRestricted_infinityBody : (infinityBody : SetFormula P 1).IsRestricted := by
  refine .and (.bex _ ?_) (.ball _ (.bex _ ?_))
  · exact isRestricted_infinityEmptyPred.subst _
  · exact isRestricted_infinitySuccPred.subst _

@[simp] theorem map_infinityBody (f : P → Q) :
    (infinityBody : SetFormula P 1).map f = infinityBody := by
  simp only [infinityBody_def, infinityEmptyPred_def, infinitySuccPred_def, map_and, map_bex,
    map_ball, map_subst, map_mem, map_or, map_eq, SetTerm.map_bvar]
  rfl

@[simp] theorem map_infinitySentence (f : P → Q) :
    (infinitySentence : SetFormula P 0).map f = infinitySentence := by
  simp [infinitySentence_def]

theorem holdsZF0_extensionality_iff (ι : P → ZFSet.{w}) :
    HoldsZF0 ι (extensionalitySentence : SetFormula P 0) ↔
      ∀ x y : ZFSet.{w}, (∀ z, z ∈ x ↔ z ∈ y) → x = y := by
  simp only [holdsZF0_iff, extensionalitySentence_def, holdsZF_all, holdsZF_imp, holdsZF_biimp,
    holdsZF_mem, holdsZF_eq, SetTerm.eval_bvar]
  rfl

private lemma fin_two_cases {α : Type*} (f g : Fin 2 → α) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | _
  · exact h0
  · exact h1
  · omega

theorem holdsZF0_collection_iff (ι : P → ZFSet.{w}) (φ : SetFormula P 2) :
    HoldsZF0 ι (collectionAxiom φ) ↔
      ∀ x : ZFSet.{w}, (∀ y ∈ x, ∃ z, HoldsZF ι ![y, z] φ) →
        ∃ w : ZFSet.{w}, ∀ y ∈ x, ∃ z ∈ w, HoldsZF ι ![y, z] φ := by
  simp only [holdsZF0_iff, collectionAxiom_def, holdsZF_all, holdsZF_imp, holdsZF_ball,
    holdsZF_ex, holdsZF_bex, holdsZF_subst, SetTerm.eval_bvar]
  refine forall_congr' fun x ↦ imp_congr
    (forall₂_congr fun y _ ↦ exists_congr fun z ↦ iff_of_eq <|
      congrArg (fun ρ ↦ HoldsZF ι ρ φ) <| fin_two_cases _ _ rfl rfl)
    (exists_congr fun w ↦ forall₂_congr fun y _ ↦ exists_congr fun z ↦ and_congr_right fun _ ↦
      iff_of_eq <| congrArg (fun ρ ↦ HoldsZF ι ρ φ) <| fin_two_cases _ _ rfl rfl)

theorem holdsZF0_induction_iff (ι : P → ZFSet.{w}) (φ : SetFormula P 1) :
    HoldsZF0 ι (inductionAxiom φ) ↔
      (∀ x : ZFSet.{w}, (∀ y ∈ x, HoldsZF ι ![y] φ) → HoldsZF ι ![x] φ) →
        ∀ x : ZFSet.{w}, HoldsZF ι ![x] φ := by
  simp only [holdsZF0_iff, inductionAxiom_def, holdsZF_imp, holdsZF_all, holdsZF_ball,
    holdsZF_subst, SetTerm.eval_bvar]
  refine imp_congr
    (forall_congr' fun x ↦ imp_congr
      (forall₂_congr fun y _ ↦ iff_of_eq <|
        congrArg (fun ρ ↦ HoldsZF ι ρ φ) <| funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
      (iff_of_eq <| congrArg (fun ρ ↦ HoldsZF ι ρ φ) <| funext fun i ↦ by
        rw [Fin.eq_zero i]; rfl))
    (forall_congr' fun x ↦ iff_of_eq <|
      congrArg (fun ρ ↦ HoldsZF ι ρ φ) <| funext fun i ↦ by rw [Fin.eq_zero i]; rfl)

/-- `ZFSet.omega` satisfies the restricted negation-free body `infinityBody` in `ZFSet.{w}`. -/
theorem holdsZF_infinityBody_omega (ι : P → ZFSet.{w}) :
    HoldsZF ι ![ZFSet.omega.{w}] infinityBody := by
  simp only [infinityBody_def, infinityEmptyPred_def, infinitySuccPred_def, holdsZF_and,
    holdsZF_bex, holdsZF_ball, holdsZF_subst, holdsZF_mem, holdsZF_or, holdsZF_eq,
    SetTerm.eval_bvar]
  refine ⟨⟨∅, ZFSet.omega_zero, fun w hw ↦ False.elim (ZFSet.notMem_empty w hw)⟩, fun y hy ↦ ?_⟩
  refine ⟨insert y y, ZFSet.omega_succ hy, ?_, ?_, ?_⟩
  · exact ZFSet.mem_insert y y
  · intro u hu
    exact ZFSet.mem_insert_of_mem y hu
  · intro u hu
    rcases ZFSet.mem_insert_iff.mp hu with rfl | huy
    · exact Or.inr rfl
    · exact Or.inl huy

/-- Ground `ZFSet.{w}` truth of `infinitySentence` via `ZFSet.omega`. -/
theorem holdsZF0_infinitySentence (ι : P → ZFSet.{w}) :
    HoldsZF0 ι (infinitySentence : SetFormula P 0) :=
  ⟨ZFSet.omega.{w}, holdsZF_infinityBody_omega ι⟩

end ZFCAxioms

end SetFormula

end Forcing

end
