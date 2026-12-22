module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Heyting.Regular

import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Order.Fin.Basic

/-!
# Intuitionistic Propositional Syntax, Deductive Calculus, and Lindenbaum–Tarski Completeness

Intuitionistic propositional syntax (`IntFormula`), substitution, Heyting valuation semantics,
intuitionistic and classical Hilbert calculi (`IntProvable`, `ClassicIntProvable`), syntactic
compactness, `Fin 3` separation of excluded middle and double-negation elimination, and
Lindenbaum–Tarski Heyting/Boolean quotient completeness (`IntLindenbaum`, `ClassicLindenbaum`)
over an arbitrary universe-polymorphic propositional variable carrier `P : Type u`.

## Main declarations

- `IntFormula`, `IntFormula.impDepth`, `IntFormula.varList`, `IntFormula.varSet`,
  `IntFormula.ImmediateSubformula`, `IntFormula.IsSubformula`, `IntFormula.map`,
  `IntFormula.mapEquiv`, `IntFormula.bind`.
- `IntFormula.eval`, `HeytingHomClass.map_intFormula_eval`,
  `IntFormula.eval_equiv_heytingAlgebra`, `IntFormula.ModelsTheory`,
  `IntFormula.HeytingEntails`.
- `IntProvable`, `ClassicIntProvable.dneSet`, `ClassicIntProvable`, `IntProvable.insert_iff`,
  `ClassicIntProvable.insert_iff`, `IntProvable.iff_exists_finset_subset`,
  `ClassicIntProvable.iff_exists_finset_subset`.
- `intLindenbaumSetoid`, `IntLindenbaum`, `IntLindenbaum.lift`, `IntLindenbaum.homEquiv`,
  `IntLindenbaum.freeHomEquiv`, `IntProvable.iff_forall_eval_eq_top`,
  `IntProvable.iff_forall_eval_eq_top_ulift`.
- `classicLindenbaumSetoid`, `ClassicLindenbaum`, `ClassicIntProvable.iff_forall_eval_eq_top`.

## References

* Floris van Doorn, *Propositional Calculus in Coq*, arXiv:1503.08744 (2015) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

universe u v w

/-! ### Intuitionistic Propositional Syntax, Syntactic Invariants, Renaming, and Substitution -/

/-- Intuitionistic propositional formulas over `P : Type u` (`var`, `bot`, `and`, `or`, `imp`). -/
inductive IntFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : IntFormula P
  /-- Syntactic falsum constant `⊥`. -/
  | bot : IntFormula P
  /-- Binary intuitionistic conjunction `φ ∧ ψ`. -/
  | and (φ ψ : IntFormula P) : IntFormula P
  /-- Binary intuitionistic disjunction `φ ∨ ψ`. -/
  | or (φ ψ : IntFormula P) : IntFormula P
  /-- Binary intuitionistic implication `φ → ψ`. -/
  | imp (φ ψ : IntFormula P) : IntFormula P
  deriving DecidableEq
namespace IntFormula
section Syntax
variable {P : Type u} {Q : Type v} {R : Type w}
/-- Syntactic verum `⊤ := ⊥ → ⊥`. -/
def top : IntFormula P := imp bot bot

/-- Definitional unfolding of syntactic verum `IntFormula.top`. -/
@[grind =] lemma top_def : (top : IntFormula P) = imp bot bot := rfl

/-- Syntactic intuitionistic negation `¬ φ := φ → ⊥`. -/
def neg (φ : IntFormula P) : IntFormula P := imp φ bot

/-- Definitional unfolding of syntactic negation `IntFormula.neg`. -/
@[grind =] lemma neg_def (φ : IntFormula P) : φ.neg = imp φ bot := rfl

/-- Syntactic negation `IntFormula.neg` is injective. -/
@[simp, grind =] lemma neg_inj {φ ψ : IntFormula P} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩

/-- Syntactic intuitionistic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : IntFormula P) : IntFormula P := and (imp φ ψ) (imp ψ φ)

/-- Definitional unfolding of syntactic bi-implication `IntFormula.biimp`. -/
@[grind =] lemma biimp_def (φ ψ : IntFormula P) : φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := rfl

/-- `IntFormula P` is inhabited by falsum `IntFormula.bot`. -/
instance instInhabited : Inhabited (IntFormula P) := ⟨bot⟩

/-- Falsum `bot` and verum `top` are syntactically distinct formulas. -/
theorem bot_ne_top : (bot : IntFormula P) ≠ top := nofun

/-- Every formula carrier `IntFormula P` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial (IntFormula P) := ⟨⟨bot, top, bot_ne_top⟩⟩

/-- Implication nesting depth (`0` on `var`/`bot`, `max` on `and`/`or`, `max + 1` on `imp`). -/
def impDepth : IntFormula P → ℕ
  | var _ | bot => 0 | and φ ψ | or φ ψ => max φ.impDepth ψ.impDepth
  | imp φ ψ => max φ.impDepth ψ.impDepth + 1

/-- Atomic variables have implication depth `0`. -/
@[simp, grind =] lemma impDepth_var (p : P) : (var p).impDepth = 0 := rfl

/-- Falsum `bot` has implication depth `0`. -/
@[simp, grind =] lemma impDepth_bot : (bot : IntFormula P).impDepth = 0 := rfl

/-- Implication depth of a conjunction is the maximum of the subformula depths. -/
@[simp, grind =] lemma impDepth_and (φ ψ : IntFormula P) :
    (φ.and ψ).impDepth = max φ.impDepth ψ.impDepth := rfl

/-- Implication depth of a disjunction is the maximum of the subformula depths. -/
@[simp, grind =] lemma impDepth_or (φ ψ : IntFormula P) :
    (φ.or ψ).impDepth = max φ.impDepth ψ.impDepth := rfl

/-- Implication depth of an implication is one plus the maximum of the subformula depths. -/
@[simp, grind =] lemma impDepth_imp (φ ψ : IntFormula P) :
    (φ.imp ψ).impDepth = max φ.impDepth ψ.impDepth + 1 := rfl

/-- Syntactic verum `top` has implication depth `1`. -/
@[simp, grind =] lemma impDepth_top : (top : IntFormula P).impDepth = 1 := rfl

/-- Implication depth of `φ.neg` equals `φ.impDepth + 1`. -/
@[simp, grind =] lemma impDepth_neg (φ : IntFormula P) : φ.neg.impDepth = φ.impDepth + 1 := by
  simp [neg_def]

/-- Ordered list of propositional variable occurrences in `φ : IntFormula P`. -/
def varList : IntFormula P → List P
  | var p => [p] | bot => [] | and φ ψ | or φ ψ | imp φ ψ => φ.varList ++ ψ.varList

/-- Variable list of an atomic variable `var p` is `[p]`. -/
@[simp, grind =] lemma varList_var (p : P) : (var p).varList = [p] := rfl

/-- Variable list of falsum `bot` is empty. -/
@[simp, grind =] lemma varList_bot : (bot : IntFormula P).varList = [] := rfl

/-- Variable list of a conjunction concatenates the variable lists of its conjuncts. -/
@[simp, grind =] lemma varList_and (φ ψ : IntFormula P) :
    (φ.and ψ).varList = φ.varList ++ ψ.varList := rfl

/-- Variable list of a disjunction concatenates the variable lists of its disjuncts. -/
@[simp, grind =] lemma varList_or (φ ψ : IntFormula P) :
    (φ.or ψ).varList = φ.varList ++ ψ.varList := rfl

/-- Variable list of an implication concatenates the variable lists of its components. -/
@[simp, grind =] lemma varList_imp (φ ψ : IntFormula P) :
    (φ.imp ψ).varList = φ.varList ++ ψ.varList := rfl

/-- Variable list of syntactic verum `top` is empty. -/
@[simp, grind =] lemma varList_top : (top : IntFormula P).varList = [] := rfl

/-- Variable list of `φ.neg` coincides with `φ.varList`. -/
@[simp, grind =] lemma varList_neg (φ : IntFormula P) : φ.neg.varList = φ.varList := by
  simp [neg_def]

/-- Set of propositional variables occurring in `φ : IntFormula P`. -/
def varSet : IntFormula P → Set P
  | var p => {p} | bot => ∅ | and φ ψ | or φ ψ | imp φ ψ => φ.varSet ∪ ψ.varSet

/-- Variable set of an atomic variable `var p` is `{p}`. -/
@[simp, grind =] lemma varSet_var (p : P) : (var p).varSet = {p} := rfl

/-- Variable set of falsum `bot` is `∅`. -/
@[simp, grind =] lemma varSet_bot : (bot : IntFormula P).varSet = ∅ := rfl

/-- Variable set of a conjunction is the union of the variable sets of its conjuncts. -/
@[simp, grind =] lemma varSet_and (φ ψ : IntFormula P) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Variable set of a disjunction is the union of the variable sets of its disjuncts. -/
@[simp, grind =] lemma varSet_or (φ ψ : IntFormula P) : (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Variable set of an implication is the union of the variable sets of its components. -/
@[simp, grind =] lemma varSet_imp (φ ψ : IntFormula P) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Variable set of syntactic verum `top` is `∅`. -/
@[simp, grind =] lemma varSet_top : (top : IntFormula P).varSet = ∅ := by simp [top_def]

/-- Variable set of `φ.neg` coincides with `φ.varSet`. -/
@[simp, grind =] lemma varSet_neg (φ : IntFormula P) : φ.neg.varSet = φ.varSet := by simp [neg_def]

/-- Variable set of `φ.biimp ψ` is the union `φ.varSet ∪ ψ.varSet`. -/
@[simp, grind =] lemma varSet_biimp (φ ψ : IntFormula P) :
    (φ.biimp ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [biimp_def, Set.union_comm]

/-- A variable `p` occurs in `φ.varList` if and only if `p ∈ φ.varSet`. -/
theorem mem_varList_iff {φ : IntFormula P} {p : P} : p ∈ φ.varList ↔ p ∈ φ.varSet := by
  induction φ <;> simp [*]

/-- Immediate syntactic subformula relation `ImmediateSubformula χ φ`: `χ` is an immediate
constituent of the compound formula `φ`. -/
def ImmediateSubformula (χ : IntFormula P) : IntFormula P → Prop
  | var _ | bot => False
  | and φ ψ | or φ ψ | imp φ ψ => χ = φ ∨ χ = ψ

/-- Definitional unfolding of `IntFormula.ImmediateSubformula`. -/
lemma immediateSubformula_def (χ φ : IntFormula P) :
    ImmediateSubformula χ φ =
      match φ with
      | var _ | bot => False
      | and a b | or a b | imp a b => χ = a ∨ χ = b := by
  cases φ <;> rfl

/-- Atomic variables have no immediate subformulas. -/
@[simp, grind =] lemma immediateSubformula_var (χ : IntFormula P) (p : P) :
    ImmediateSubformula χ (var p) ↔ False := Iff.rfl

/-- Falsum `bot` has no immediate subformulas. -/
@[simp, grind =] lemma immediateSubformula_bot (χ : IntFormula P) :
    ImmediateSubformula χ bot ↔ False := Iff.rfl

/-- Immediate subformulas of `φ.and ψ` are precisely `φ` and `ψ`. -/
@[simp, grind =] lemma immediateSubformula_and (χ φ ψ : IntFormula P) :
    ImmediateSubformula χ (φ.and ψ) ↔ χ = φ ∨ χ = ψ := Iff.rfl

/-- Immediate subformulas of `φ.or ψ` are precisely `φ` and `ψ`. -/
@[simp, grind =] lemma immediateSubformula_or (χ φ ψ : IntFormula P) :
    ImmediateSubformula χ (φ.or ψ) ↔ χ = φ ∨ χ = ψ := Iff.rfl

/-- Immediate subformulas of `φ.imp ψ` are precisely `φ` and `ψ`. -/
@[simp, grind =] lemma immediateSubformula_imp (χ φ ψ : IntFormula P) :
    ImmediateSubformula χ (φ.imp ψ) ↔ χ = φ ∨ χ = ψ := Iff.rfl

/-- Implication depth is monotone along `IntFormula.ImmediateSubformula`. -/
theorem ImmediateSubformula.impDepth_le {χ φ : IntFormula P} (h : ImmediateSubformula χ φ) :
    χ.impDepth ≤ φ.impDepth := by
  cases φ with
  | var _ | bot => exact h.elim
  | and _ _ | or _ _ => rcases h with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  | imp _ _ =>
    rcases h with rfl | rfl
    exacts [(le_max_left _ _).trans (Nat.le_succ _), (le_max_right _ _).trans (Nat.le_succ _)]

/-- Variable sets are monotone along `IntFormula.ImmediateSubformula`. -/
theorem ImmediateSubformula.varSet_subset {χ φ : IntFormula P} (h : ImmediateSubformula χ φ) :
    χ.varSet ⊆ φ.varSet := by
  cases φ with
  | var _ | bot => exact h.elim
  | and _ _ | or _ _ | imp _ _ =>
    rcases h with rfl | rfl; exacts [Set.subset_union_left, Set.subset_union_right]

/-- Reflexive-transitive syntactic subformula relation `IsSubformula χ φ`, defined via Mathlib's
`Relation.ReflTransGen` closure of `IntFormula.ImmediateSubformula`. -/
def IsSubformula : IntFormula P → IntFormula P → Prop :=
  Relation.ReflTransGen ImmediateSubformula

/-- Definitional unfolding of `IntFormula.IsSubformula`. -/
lemma isSubformula_def (χ φ : IntFormula P) :
    IsSubformula χ φ = Relation.ReflTransGen ImmediateSubformula χ φ := rfl

/-- Characterization of `IntFormula.IsSubformula` as `Relation.ReflTransGen ImmediateSubformula`. -/
@[grind =] theorem isSubformula_iff {χ φ : IntFormula P} :
    IsSubformula χ φ ↔ Relation.ReflTransGen ImmediateSubformula χ φ := Iff.rfl

/-- Every formula is a subformula of itself. -/
theorem IsSubformula.refl (φ : IntFormula P) : IsSubformula φ φ := Relation.ReflTransGen.refl

/-- Every immediate subformula is a subformula. -/
theorem IsSubformula.single {χ φ : IntFormula P} (h : ImmediateSubformula χ φ) :
    IsSubformula χ φ := Relation.ReflTransGen.single h

/-- Transitivity of `IntFormula.IsSubformula`. -/
theorem IsSubformula.trans {χ θ φ : IntFormula P} (h₁ : IsSubformula χ θ) (h₂ : IsSubformula θ φ) :
    IsSubformula χ φ := Relation.ReflTransGen.trans h₁ h₂

/-- Subformulas of `φ` are subformulas of `φ.and ψ`. -/
theorem IsSubformula.and_left {χ φ : IntFormula P} (ψ : IntFormula P) (h : IsSubformula χ φ) :
    IsSubformula χ (φ.and ψ) := Relation.ReflTransGen.tail h (Or.inl rfl)

/-- Subformulas of `ψ` are subformulas of `φ.and ψ`. -/
theorem IsSubformula.and_right (φ : IntFormula P) {χ ψ : IntFormula P} (h : IsSubformula χ ψ) :
    IsSubformula χ (φ.and ψ) := Relation.ReflTransGen.tail h (Or.inr rfl)

/-- Subformulas of `φ` are subformulas of `φ.or ψ`. -/
theorem IsSubformula.or_left {χ φ : IntFormula P} (ψ : IntFormula P) (h : IsSubformula χ φ) :
    IsSubformula χ (φ.or ψ) := Relation.ReflTransGen.tail h (Or.inl rfl)

/-- Subformulas of `ψ` are subformulas of `φ.or ψ`. -/
theorem IsSubformula.or_right (φ : IntFormula P) {χ ψ : IntFormula P} (h : IsSubformula χ ψ) :
    IsSubformula χ (φ.or ψ) := Relation.ReflTransGen.tail h (Or.inr rfl)

/-- Subformulas of `φ` are subformulas of `φ.imp ψ`. -/
theorem IsSubformula.imp_left {χ φ : IntFormula P} (ψ : IntFormula P) (h : IsSubformula χ φ) :
    IsSubformula χ (φ.imp ψ) := Relation.ReflTransGen.tail h (Or.inl rfl)

/-- Subformulas of `ψ` are subformulas of `φ.imp ψ`. -/
theorem IsSubformula.imp_right (φ : IntFormula P) {χ ψ : IntFormula P} (h : IsSubformula χ ψ) :
    IsSubformula χ (φ.imp ψ) := Relation.ReflTransGen.tail h (Or.inr rfl)

/-- Implication depth is monotone along `IntFormula.IsSubformula`. -/
theorem IsSubformula.impDepth_le {χ φ : IntFormula P} (h : IsSubformula χ φ) :
    χ.impDepth ≤ φ.impDepth := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.impDepth_le

/-- Variable sets are monotone along `IntFormula.IsSubformula`. -/
theorem IsSubformula.varSet_subset {χ φ : IntFormula P} (h : IsSubformula χ φ) :
    χ.varSet ⊆ φ.varSet := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih => exact ih.trans hstep.varSet_subset

/-- Non-vacuity witness: `IntFormula.bot` is a proper subformula of `IntFormula.top`. -/
theorem exists_isSubformula_ne : ∃ χ φ : IntFormula P, IsSubformula χ φ ∧ χ ≠ φ :=
  ⟨bot, top, .single (Or.inl rfl), bot_ne_top⟩

/-- Non-tautology witness: `IntFormula.top` is not a subformula of `IntFormula.bot`. -/
theorem exists_not_isSubformula : ∃ χ φ : IntFormula P, ¬ IsSubformula χ φ :=
  ⟨top, bot, fun h ↦ by have hle := h.impDepth_le; simp at hle⟩

/-- Functorial variable renaming `f_* : IntFormula P → IntFormula Q` along `f : P → Q`. -/
def map (f : P → Q) : IntFormula P → IntFormula Q
  | var p => var (f p) | bot => bot | and φ ψ => and (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f) | imp φ ψ => imp (φ.map f) (ψ.map f)

/-- Variable renaming maps an atomic variable `var p` to `var (f p)`. -/
@[simp, grind =] lemma map_var (f : P → Q) (p : P) :
    (IntFormula.var p).map f = IntFormula.var (f p) := rfl

/-- Variable renaming fixes falsum `bot`. -/
@[simp, grind =] lemma map_bot (f : P → Q) : (bot : IntFormula P).map f = bot := rfl

/-- Variable renaming commutes with conjunction. -/
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : IntFormula P) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl

/-- Variable renaming commutes with disjunction. -/
@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : IntFormula P) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl

/-- Variable renaming commutes with implication. -/
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : IntFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl

/-- Variable renaming fixes syntactic verum `top`. -/
@[simp, grind =] lemma map_top (f : P → Q) : (top : IntFormula P).map f = top := rfl

/-- Variable renaming commutes with syntactic negation `IntFormula.neg`. -/
@[simp, grind =] lemma map_neg (f : P → Q) (φ : IntFormula P) : φ.neg.map f = (φ.map f).neg := rfl

/-- Variable renaming commutes with syntactic bi-implication `IntFormula.biimp`. -/
@[simp, grind =] lemma map_biimp (f : P → Q) (φ ψ : IntFormula P) :
    (φ.biimp ψ).map f = (φ.map f).biimp (ψ.map f) := rfl

/-- Renaming variables along `id` fixes every formula. -/
@[simp, grind =] theorem map_id (φ : IntFormula P) : φ.map id = φ := by induction φ <;> simp [*]

/-- Variable renaming commutes with function composition. -/
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : IntFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]

/-- Formula bijection `IntFormula P ≃ IntFormula Q` induced by a variable bijection `e : P ≃ Q`. -/
def mapEquiv (e : P ≃ Q) : IntFormula P ≃ IntFormula Q where
  toFun := map e; invFun := map e.symm
  left_inv φ := by rw [← map_comp, e.symm_comp_self, map_id]
  right_inv ψ := by rw [← map_comp, e.self_comp_symm, map_id]

/-- Forward evaluation of `IntFormula.mapEquiv e` on a formula `φ`. -/
@[simp, grind =] lemma mapEquiv_apply (e : P ≃ Q) (φ : IntFormula P) : mapEquiv e φ = φ.map e := rfl

/-- Inverse evaluation of `IntFormula.mapEquiv e` on a formula `ψ`. -/
@[simp, grind =] lemma mapEquiv_symm_apply (e : P ≃ Q) (ψ : IntFormula Q) :
    (mapEquiv e).symm ψ = ψ.map e.symm := rfl

/-- `IntFormula.mapEquiv` sends `Equiv.refl P` to `Equiv.refl (IntFormula P)`. -/
@[simp, grind =] theorem mapEquiv_refl :
    IntFormula.mapEquiv (Equiv.refl P) = Equiv.refl (IntFormula P) :=
  Equiv.ext map_id

/-- `IntFormula.mapEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : P ≃ Q) :
    (IntFormula.mapEquiv e).symm = IntFormula.mapEquiv e.symm := rfl

/-- `IntFormula.mapEquiv` commutes with `Equiv.trans`. -/
@[simp, grind =] theorem mapEquiv_trans (e₁ : P ≃ Q) (e₂ : Q ≃ R) :
    (IntFormula.mapEquiv e₁).trans (IntFormula.mapEquiv e₂) = IntFormula.mapEquiv (e₁.trans e₂) :=
  Equiv.ext fun φ ↦ (map_comp e₂ e₁ φ).symm

/-- Simultaneous syntactic substitution `φ.bind σ` replacing each variable `p : P` by `σ p`. -/
def bind (σ : P → IntFormula Q) : IntFormula P → IntFormula Q
  | var p => σ p | bot => bot | and φ ψ => and (φ.bind σ) (ψ.bind σ)
  | or φ ψ => or (φ.bind σ) (ψ.bind σ) | imp φ ψ => imp (φ.bind σ) (ψ.bind σ)

/-- Simultaneous substitution sends an atomic variable `var p` to `σ p`. -/
@[simp, grind =] lemma bind_var (σ : P → IntFormula Q) (p : P) : (var p).bind σ = σ p := rfl

/-- Simultaneous substitution fixes falsum `bot`. -/
@[simp, grind =] lemma bind_bot (σ : P → IntFormula Q) : (bot : IntFormula P).bind σ = bot := rfl

/-- Simultaneous substitution commutes with conjunction. -/
@[simp, grind =] lemma bind_and (σ : P → IntFormula Q) (φ ψ : IntFormula P) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl

/-- Simultaneous substitution commutes with disjunction. -/
@[simp, grind =] lemma bind_or (σ : P → IntFormula Q) (φ ψ : IntFormula P) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl

/-- Simultaneous substitution commutes with implication. -/
@[simp, grind =] lemma bind_imp (σ : P → IntFormula Q) (φ ψ : IntFormula P) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := rfl

/-- Simultaneous substitution fixes syntactic verum `top`. -/
@[simp, grind =] lemma bind_top (σ : P → IntFormula Q) : (top : IntFormula P).bind σ = top := rfl

/-- Simultaneous substitution commutes with syntactic negation `IntFormula.neg`. -/
@[simp, grind =] lemma bind_neg (σ : P → IntFormula Q) (φ : IntFormula P) :
    φ.neg.bind σ = (φ.bind σ).neg := rfl

/-- Simultaneous substitution commutes with syntactic bi-implication `IntFormula.biimp`. -/
@[simp, grind =] lemma bind_biimp (σ : P → IntFormula Q) (φ ψ : IntFormula P) :
    (φ.biimp ψ).bind σ = (φ.bind σ).biimp (ψ.bind σ) := rfl

/-- Right monadic identity: substituting `var` fixes every formula. -/
@[simp, grind =] theorem bind_pure (φ : IntFormula P) : φ.bind var = φ := by
  induction φ <;> simp [*]

/-- Associativity of simultaneous substitution `IntFormula.bind`. -/
@[simp, grind =] theorem bind_bind (τ : Q → IntFormula R) (σ : P → IntFormula Q)
    (φ : IntFormula P) : (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]

/-- Variable renaming `φ.map f` agrees with simultaneous substitution along `var ∘ f`. -/
theorem map_eq_bind (f : P → Q) (φ : IntFormula P) : φ.map f = φ.bind (var ∘ f) := by
  induction φ <;> simp [*]
end Syntax

/-! ### Heyting Algebraic Evaluation and Homomorphism Naturality -/

section Eval
variable {P : Type u} {Q : Type v}
/-- Recursive evaluation of `φ : IntFormula P` in a Heyting algebra `H` under `v : P → H`. -/
def eval {H : Type*} [HeytingAlgebra H] (v : P → H) : IntFormula P → H
  | var p => v p | bot => ⊥ | and φ ψ => φ.eval v ⊓ ψ.eval v
  | or φ ψ => φ.eval v ⊔ ψ.eval v | imp φ ψ => φ.eval v ⇨ ψ.eval v

/-- Heyting evaluation of an atomic variable `var p` returns `v p`. -/
@[simp, grind =] lemma eval_var {H : Type*} [HeytingAlgebra H] (v : P → H) (p : P) :
    (var p).eval v = v p := rfl

/-- Heyting evaluation of falsum `bot` returns `⊥`. -/
@[simp, grind =] lemma eval_bot {H : Type*} [HeytingAlgebra H] (v : P → H) :
    (bot : IntFormula P).eval v = ⊥ := rfl

/-- Heyting evaluation maps conjunction to binary meet `⊓`. -/
@[simp, grind =] lemma eval_and {H : Type*} [HeytingAlgebra H] (v : P → H) (φ ψ : IntFormula P) :
    (φ.and ψ).eval v = φ.eval v ⊓ ψ.eval v := rfl

/-- Heyting evaluation maps disjunction to binary join `⊔`. -/
@[simp, grind =] lemma eval_or {H : Type*} [HeytingAlgebra H] (v : P → H) (φ ψ : IntFormula P) :
    (φ.or ψ).eval v = φ.eval v ⊔ ψ.eval v := rfl

/-- Heyting evaluation maps implication to Heyting implication `⇨`. -/
@[simp, grind =] lemma eval_imp {H : Type*} [HeytingAlgebra H] (v : P → H) (φ ψ : IntFormula P) :
    (φ.imp ψ).eval v = φ.eval v ⇨ ψ.eval v := rfl

/-- Syntactic verum `top` evaluates to `⊤` in every Heyting algebra. -/
@[simp, grind =] theorem eval_top {H : Type*} [HeytingAlgebra H] (v : P → H) :
    (top : IntFormula P).eval v = ⊤ := by simp [top_def]

/-- Syntactic negation `φ.neg` evaluates to Heyting pseudocomplement `(φ.eval v)ᶜ`. -/
@[simp, grind =] theorem eval_neg {H : Type*} [HeytingAlgebra H] (v : P → H) (φ : IntFormula P) :
    φ.neg.eval v = (φ.eval v)ᶜ := by simp [neg_def]

/-- Syntactic bi-implication evaluates to `(φ.eval v ⇨ ψ.eval v) ⊓ (ψ.eval v ⇨ φ.eval v)`. -/
@[grind =] theorem eval_biimp {H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ ψ : IntFormula P) : (φ.biimp ψ).eval v = (φ.eval v ⇨ ψ.eval v) ⊓ (ψ.eval v ⇨ φ.eval v) := rfl

/-- In any Heyting algebra, `(φ.biimp ψ).eval v = ⊤` if and only if `φ.eval v = ψ.eval v`. -/
@[simp, grind =] theorem eval_biimp_eq_top_iff {H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ ψ : IntFormula P) : (φ.biimp ψ).eval v = ⊤ ↔ φ.eval v = ψ.eval v := by
  rw [eval_biimp, inf_eq_top_iff, himp_eq_top_iff, himp_eq_top_iff, le_antisymm_iff]

/-- Evaluation of `φ` depends only on the values of `v` on `φ.varSet`. -/
theorem eval_congr {H : Type*} [HeytingAlgebra H] {v₁ v₂ : P → H} {φ : IntFormula P}
    (h : ∀ p ∈ φ.varSet, v₁ p = v₂ p) : φ.eval v₁ = φ.eval v₂ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p) | bot => rfl
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ | imp _ _ ihφ ihψ =>
    simp [ihφ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ihψ fun p hp ↦ h p (Set.mem_union_right _ hp)]

/-- Evaluating a renamed formula `φ.map f` under `w` equals evaluating `φ` under `w ∘ f`. -/
@[simp, grind =] theorem eval_map {H : Type*} [HeytingAlgebra H] (f : P → Q) (w : Q → H)
    (φ : IntFormula P) : (φ.map f).eval w = φ.eval (w ∘ f) := by induction φ <;> simp [*]

/-- Evaluating `φ.bind σ` under `w` equals evaluating `φ` under `p ↦ (σ p).eval w`. -/
@[simp, grind =] theorem eval_bind {H : Type*} [HeytingAlgebra H] (σ : P → IntFormula Q)
    (w : Q → H) (φ : IntFormula P) : (φ.bind σ).eval w = φ.eval (fun p ↦ (σ p).eval w) := by
  induction φ <;> simp [*]

/-- Naturality of `IntFormula.eval` along any `HeytingHomClass` morphism. -/
theorem _root_.HeytingHomClass.map_intFormula_eval {H₁ H₂ F : Type*} [HeytingAlgebra H₁]
    [HeytingAlgebra H₂] [FunLike F H₁ H₂] [HeytingHomClass F H₁ H₂] (h : F) (v : P → H₁)
    (φ : IntFormula P) : h (φ.eval v) = φ.eval (h ∘ v) := by
  induction φ with
  | var _ => rfl | bot => exact BotHomClass.map_bot h
  | and _ _ ih₁ ih₂ => rw [eval_and, map_inf, ih₁, ih₂, eval_and]
  | or _ _ ih₁ ih₂ => rw [eval_or, map_sup, ih₁, ih₂, eval_or]
  | imp _ _ ih₁ ih₂ => rw [eval_imp, map_himp, ih₁, ih₂, eval_imp]

/-- Evaluating `χ` in the Heyting algebra transferred along `e : α ≃ β` under `e.symm ∘ v`
recovers `e.symm (χ.eval v)`. -/
theorem eval_equiv_heytingAlgebra {α β : Type*} [HeytingAlgebra β] (e : α ≃ β) (v : P → β)
    (χ : IntFormula P) :
    @IntFormula.eval P α e.heytingAlgebra (e.symm ∘ v) χ = e.symm (χ.eval v) := by
  induction χ with
  | var _ | bot => rfl
  | and a b iha ihb =>
    change e.symm (e _ ⊓ e _) = e.symm (a.eval v ⊓ b.eval v)
    rw [iha, ihb, e.apply_symm_apply, e.apply_symm_apply]
  | or a b iha ihb =>
    change e.symm (e _ ⊔ e _) = e.symm (a.eval v ⊔ b.eval v)
    rw [iha, ihb, e.apply_symm_apply, e.apply_symm_apply]
  | imp a b iha ihb =>
    change e.symm (e _ ⇨ e _) = e.symm (a.eval v ⇨ b.eval v)
    rw [iha, ihb, e.apply_symm_apply, e.apply_symm_apply]

/-- A valuation `v : P → H` models a theory `Γ` if every formula `ψ ∈ Γ` evaluates to `⊤`. -/
def ModelsTheory {H : Type*} [HeytingAlgebra H] (v : P → H) (Γ : Set (IntFormula P)) : Prop :=
  ∀ ψ ∈ Γ, ψ.eval v = ⊤

/-- Definitional unfolding of `IntFormula.ModelsTheory`. -/
lemma modelsTheory_def {H : Type*} [HeytingAlgebra H] (v : P → H) (Γ : Set (IntFormula P)) :
    ModelsTheory v Γ = ∀ ψ ∈ Γ, ψ.eval v = ⊤ := rfl

/-- Characterization of `IntFormula.ModelsTheory v Γ` as pointwise `⊤`-evaluation on `Γ`. -/
@[grind =] theorem modelsTheory_iff {H : Type*} [HeytingAlgebra H] {v : P → H}
    {Γ : Set (IntFormula P)} : ModelsTheory v Γ ↔ ∀ ψ ∈ Γ, ψ.eval v = ⊤ := Iff.rfl

/-- Every valuation models the empty theory `∅`. -/
@[simp] theorem modelsTheory_empty {H : Type*} [HeytingAlgebra H] (v : P → H) :
    ModelsTheory v ∅ := fun _ h ↦ h.elim

/-- Semantic Heyting consequence across Heyting algebras `H : Type u`. -/
def HeytingEntails (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∀ (H : Type u) [HeytingAlgebra H] (v : P → H), ModelsTheory v Γ → φ.eval v = ⊤

/-- Definitional unfolding of `IntFormula.HeytingEntails`. -/
lemma heytingEntails_def (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    HeytingEntails Γ φ =
      ∀ (H : Type u) [HeytingAlgebra H] (v : P → H), ModelsTheory v Γ → φ.eval v = ⊤ := rfl

/-- Characterization of `IntFormula.HeytingEntails Γ φ` via universal Heyting evaluation. -/
@[simp, grind =] theorem heytingEntails_iff {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    HeytingEntails Γ φ ↔
      ∀ (H : Type u) [HeytingAlgebra H] (v : P → H), ModelsTheory v Γ → φ.eval v = ⊤ := Iff.rfl
end Eval
end IntFormula

/-! ### Intuitionistic and Classical Hilbert Calculi -/

/-- Intuitionistic Hilbert provability `IntProvable Γ φ` (`Γ ⊢_IPC φ`) from `Γ`. -/
inductive IntProvable {P : Type u} (Γ : Set (IntFormula P)) : IntFormula P → Prop where
  /-- Hypothesis rule: every `φ ∈ Γ` is provable from `Γ`. -/
  | hyp {φ : IntFormula P} (h : φ ∈ Γ) : IntProvable Γ φ
  /-- Modus Ponens: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : IntFormula P} : IntProvable Γ (φ.imp ψ) → IntProvable Γ φ → IntProvable Γ ψ
  /-- Implication axiom `(I1)`: `φ → (ψ → φ)`. -/
  | axI1 (φ ψ : IntFormula P) : IntProvable Γ (φ.imp (ψ.imp φ))
  /-- Implication distribution axiom `(I2)`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | axI2 (φ ψ χ : IntFormula P) :
      IntProvable Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination `(C1)`: `(φ ∧ ψ) → φ`. -/
  | axC1 (φ ψ : IntFormula P) : IntProvable Γ ((φ.and ψ).imp φ)
  /-- Conjunction right elimination `(C2)`: `(φ ∧ ψ) → ψ`. -/
  | axC2 (φ ψ : IntFormula P) : IntProvable Γ ((φ.and ψ).imp ψ)
  /-- Conjunction introduction `(C3)`: `φ → (ψ → (φ ∧ ψ))`. -/
  | axC3 (φ ψ : IntFormula P) : IntProvable Γ (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction `(D1)`: `φ → (φ ∨ ψ)`. -/
  | axD1 (φ ψ : IntFormula P) : IntProvable Γ (φ.imp (φ.or ψ))
  /-- Disjunction right introduction `(D2)`: `ψ → (φ ∨ ψ)`. -/
  | axD2 (φ ψ : IntFormula P) : IntProvable Γ (ψ.imp (φ.or ψ))
  /-- Disjunction elimination `(D3)`: `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
  | axD3 (φ ψ χ : IntFormula P) :
      IntProvable Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet `(EFQ)`: `⊥ → φ`. -/
  | axEFQ (φ : IntFormula P) : IntProvable Γ (IntFormula.bot.imp φ)

/-- Set of all double-negation elimination instances `¬¬α → α`. -/
def ClassicIntProvable.dneSet (P : Type u) : Set (IntFormula P) :=
  {θ | ∃ α : IntFormula P, θ = α.neg.neg.imp α}

/-- Definitional unfolding of `ClassicIntProvable.dneSet`. -/
lemma ClassicIntProvable.dneSet_def (P : Type u) :
    ClassicIntProvable.dneSet P = {θ | ∃ α : IntFormula P, θ = α.neg.neg.imp α} := rfl

/-- Membership characterization for `ClassicIntProvable.dneSet P`. -/
@[simp, grind =] lemma ClassicIntProvable.mem_dneSet_iff {P : Type u} {θ : IntFormula P} :
    θ ∈ ClassicIntProvable.dneSet P ↔ ∃ α : IntFormula P, θ = α.neg.neg.imp α := Iff.rfl

/-- Classical Hilbert provability `ClassicIntProvable Γ φ` (`Γ ⊢_CPC φ`), defined as
intuitionistic provability from `Γ` adjoined with all double-negation elimination instances
`ClassicIntProvable.dneSet P`. -/
def ClassicIntProvable {P : Type u} (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  IntProvable (Γ ∪ ClassicIntProvable.dneSet P) φ

/-- Definitional unfolding of `ClassicIntProvable`. -/
lemma classicIntProvable_def {P : Type u} (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    ClassicIntProvable Γ φ = IntProvable (Γ ∪ ClassicIntProvable.dneSet P) φ := rfl

/-- Characterization of `ClassicIntProvable Γ φ` as intuitionistic provability from
`Γ ∪ ClassicIntProvable.dneSet P`. -/
@[grind =] theorem classicIntProvable_iff {P : Type u} {Γ : Set (IntFormula P)}
    {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔ IntProvable (Γ ∪ ClassicIntProvable.dneSet P) φ := Iff.rfl
namespace IntProvable
section Calculus
variable {P : Type u} {Q : Type v} {Γ Δ : Set (IntFormula P)} {φ ψ χ : IntFormula P}
/-- Cut (transitivity of provability) for `IntProvable`. -/
theorem of_forall_provable (hΔ : IntProvable Δ φ) (hΓ : ∀ θ ∈ Δ, IntProvable Γ θ) :
    IntProvable Γ φ := by
  induction hΔ with
  | hyp hmem => exact hΓ _ hmem | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b | axC2 a b => exact .axC2 a b | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b | axD2 a b => exact .axD2 a b | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a

/-- Monotonicity of `IntProvable` under theory inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : IntProvable Γ φ) : IntProvable Δ φ :=
  h.of_forall_provable fun _ hm ↦ .hyp (hsub hm)

/-- Every intuitionistically provable formula is classically provable. -/
theorem toClassic (h : IntProvable Γ φ) : ClassicIntProvable Γ φ :=
  h.mono Set.subset_union_left

/-- Uniform substitution invariance of `IntProvable` along `σ : P → IntFormula Q`. -/
theorem bind (σ : P → IntFormula Q) (h : IntProvable Γ φ) :
    IntProvable (IntFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem) | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 (a.bind σ) (b.bind σ)
  | axI2 a b c => exact .axI2 (a.bind σ) (b.bind σ) (c.bind σ)
  | axC1 a b => exact .axC1 (a.bind σ) (b.bind σ) | axC2 a b => exact .axC2 (a.bind σ) (b.bind σ)
  | axC3 a b => exact .axC3 (a.bind σ) (b.bind σ) | axD1 a b => exact .axD1 (a.bind σ) (b.bind σ)
  | axD2 a b => exact .axD2 (a.bind σ) (b.bind σ)
  | axD3 a b c => exact .axD3 (a.bind σ) (b.bind σ) (c.bind σ)
  | axEFQ a => exact .axEFQ (a.bind σ)

/-- Variable-renaming invariance of `IntProvable` along `f : P → Q`. -/
theorem map (f : P → Q) (h : IntProvable Γ φ) :
    IntProvable (IntFormula.map f '' Γ) (φ.map f) := by
  have himg : IntFormula.map f '' Γ = IntFormula.bind (IntFormula.var ∘ f) '' Γ := by
    ext θ; simp [IntFormula.map_eq_bind]
  rw [himg, IntFormula.map_eq_bind]; exact h.bind (IntFormula.var ∘ f)

/-- Reflexivity of implication `Γ ⊢_IPC φ → φ`. -/
theorem imp_refl (φ : IntFormula P) : IntProvable Γ (φ.imp φ) :=
  .mp (.mp (.axI2 φ (φ.imp φ) φ) (.axI1 φ (φ.imp φ))) (.axI1 φ φ)

/-- Intuitionistic Deduction Theorem: `insert φ Γ ⊢_IPC ψ ↔ Γ ⊢_IPC φ → ψ`. -/
theorem insert_iff : IntProvable (insert φ Γ) ψ ↔ IntProvable Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  induction h with
  | @hyp θ hmem =>
    rcases Set.mem_insert_iff.mp hmem with hθ | hΓ
    · rw [hθ]; exact imp_refl φ
    · exact .mp (.axI1 θ φ) (.hyp hΓ)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axI2 φ _ _) ih₁) ih₂
  | axI1 a b => exact .mp (.axI1 _ φ) (.axI1 a b)
  | axI2 a b c => exact .mp (.axI1 _ φ) (.axI2 a b c)
  | axC1 a b => exact .mp (.axI1 _ φ) (.axC1 a b) | axC2 a b => exact .mp (.axI1 _ φ) (.axC2 a b)
  | axC3 a b => exact .mp (.axI1 _ φ) (.axC3 a b) | axD1 a b => exact .mp (.axI1 _ φ) (.axD1 a b)
  | axD2 a b => exact .mp (.axI1 _ φ) (.axD2 a b)
  | axD3 a b c => exact .mp (.axI1 _ φ) (.axD3 a b c)
  | axEFQ a => exact .mp (.axI1 _ φ) (.axEFQ a)

/-- Syntactic compactness of `IntProvable`. -/
theorem iff_exists_finset_subset : IntProvable Γ φ ↔
    ∃ Γ₀ : Finset (IntFormula P), (↑Γ₀ : Set (IntFormula P)) ⊆ Γ ∧ IntProvable (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Γ₀, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  have hE : ((∅ : Finset (IntFormula P)) : Set (IntFormula P)) ⊆ Γ := by simp
  induction h with
  | @hyp θ hmem =>
    exact ⟨{θ}, by simpa using hmem, .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self θ))⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, hsub₁, h₁⟩; rcases ih₂ with ⟨Γ₂, hsub₂, h₂⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, .mp (h₁.mono ?_) (h₂.mono ?_)⟩ <;> rw [Finset.coe_union]
    · exact Set.union_subset hsub₁ hsub₂
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  | axI1 a b => exact ⟨∅, hE, .axI1 a b⟩ | axI2 a b c => exact ⟨∅, hE, .axI2 a b c⟩
  | axC1 a b => exact ⟨∅, hE, .axC1 a b⟩ | axC2 a b => exact ⟨∅, hE, .axC2 a b⟩
  | axC3 a b => exact ⟨∅, hE, .axC3 a b⟩ | axD1 a b => exact ⟨∅, hE, .axD1 a b⟩
  | axD2 a b => exact ⟨∅, hE, .axD2 a b⟩ | axD3 a b c => exact ⟨∅, hE, .axD3 a b c⟩
  | axEFQ a => exact ⟨∅, hE, .axEFQ a⟩

/-- Transitivity of provable implication in `IntProvable`. -/
theorem imp_trans (h₁ : IntProvable Γ (φ.imp ψ)) (h₂ : IntProvable Γ (ψ.imp χ)) :
    IntProvable Γ (φ.imp χ) :=
  insert_iff.mp (.mp (h₂.mono (Set.subset_insert φ Γ))
    (.mp (h₁.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))))

/-- Verum is intuitionistically provable: `Γ ⊢_IPC ⊤`. -/
theorem top : IntProvable Γ IntFormula.top := imp_refl IntFormula.bot

/-- Conjunction introduction in `IntProvable`. -/
theorem and_intro (h₁ : IntProvable Γ φ) (h₂ : IntProvable Γ ψ) : IntProvable Γ (φ.and ψ) :=
  .mp (.mp (.axC3 φ ψ) h₁) h₂

/-- Conjunction left elimination in `IntProvable`. -/
theorem and_elim_left (h : IntProvable Γ (φ.and ψ)) : IntProvable Γ φ := .mp (.axC1 φ ψ) h

/-- Conjunction right elimination in `IntProvable`. -/
theorem and_elim_right (h : IntProvable Γ (φ.and ψ)) : IntProvable Γ ψ := .mp (.axC2 φ ψ) h

/-- Disjunction elimination in `IntProvable`. -/
theorem or_elim (h₁ : IntProvable Γ (φ.imp χ)) (h₂ : IntProvable Γ (ψ.imp χ))
    (h₃ : IntProvable Γ (φ.or ψ)) : IntProvable Γ χ := .mp (.mp (.mp (.axD3 φ ψ χ) h₁) h₂) h₃

/-- Greatest-lower-bound universal property of conjunction in `IntProvable`. -/
theorem imp_and_iff :
    IntProvable Γ (χ.imp (φ.and ψ)) ↔ IntProvable Γ (χ.imp φ) ∧ IntProvable Γ (χ.imp ψ) := by
  refine ⟨fun h ↦ ⟨imp_trans h (.axC1 φ ψ), imp_trans h (.axC2 φ ψ)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← insert_iff] at h₁ h₂ ⊢; exact and_intro h₁ h₂

/-- Least-upper-bound universal property of disjunction in `IntProvable`. -/
theorem or_imp_iff :
    IntProvable Γ ((φ.or ψ).imp χ) ↔ IntProvable Γ (φ.imp χ) ∧ IntProvable Γ (ψ.imp χ) :=
  ⟨fun h ↦ ⟨imp_trans (.axD1 φ ψ) h, imp_trans (.axD2 φ ψ) h⟩,
    fun ⟨h₁, h₂⟩ ↦ .mp (.mp (.axD3 φ ψ χ) h₁) h₂⟩

/-- Residuation adjunction `(χ ∧ φ) → ψ ↔ χ → (φ → ψ)` in `IntProvable`. -/
theorem and_imp_iff : IntProvable Γ ((χ.and φ).imp ψ) ↔ IntProvable Γ (χ.imp (φ.imp ψ)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← insert_iff, ← insert_iff]
    exact .mp (h.mono ((Set.subset_insert χ Γ).trans (Set.subset_insert φ _)))
      (and_intro (.hyp (Set.mem_insert_of_mem φ (Set.mem_insert χ Γ))) (.hyp (Set.mem_insert φ _)))
  · rw [← insert_iff]
    have hχφ : IntProvable (insert (χ.and φ) Γ) (χ.and φ) := .hyp (Set.mem_insert _ Γ)
    exact .mp (.mp (h.mono (Set.subset_insert _ Γ)) (and_elim_left hχφ)) (and_elim_right hχφ)

/-- Intuitionistic double-negation introduction `Γ ⊢_IPC φ → ¬¬φ`. -/
theorem double_neg_intro (φ : IntFormula P) : IntProvable Γ (φ.imp φ.neg.neg) := by
  rw [IntFormula.neg_def, IntFormula.neg_def, ← insert_iff, ← insert_iff]
  exact .mp (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert φ Γ)))

/-- Intuitionistic contraposition `Γ ⊢_IPC (φ → ψ) → (¬ψ → ¬φ)`. -/
theorem contrapos (φ ψ : IntFormula P) : IntProvable Γ ((φ.imp ψ).imp (ψ.neg.imp φ.neg)) := by
  rw [IntFormula.neg_def, IntFormula.neg_def, ← insert_iff, ← insert_iff, ← insert_iff]
  exact .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ Γ))))
      (.hyp (Set.mem_insert _ _)))

/-- Brouwer's triple-negation reduction `Γ ⊢_IPC ¬¬¬φ → ¬φ`. -/
theorem triple_neg_imp_neg (φ : IntFormula P) : IntProvable Γ (φ.neg.neg.neg.imp φ.neg) :=
  .mp (contrapos φ φ.neg.neg) (double_neg_intro φ)

/-- Algebraic soundness of `IntProvable` in Heyting algebras. -/
theorem eval_eq_top {H : Type*} [HeytingAlgebra H] {v : P → H} (h : IntProvable Γ φ)
    (hv : IntFormula.ModelsTheory v Γ) : φ.eval v = ⊤ := by
  induction h with
  | hyp hmem => exact hv _ hmem
  | mp _ _ ih₁ ih₂ =>
    rw [IntFormula.eval_imp, himp_eq_top_iff] at ih₁; exact top_unique (ih₂ ▸ ih₁)
  | axI1 _ _ | axC1 _ _ | axC2 _ _ | axC3 _ _ | axD1 _ _ | axD2 _ _ | axEFQ _ => simp
  | axI2 a b c =>
    simp only [IntFormula.eval_imp, himp_eq_top_iff, le_himp_iff]
    calc
      (a.eval v ⇨ b.eval v ⇨ c.eval v) ⊓ (a.eval v ⇨ b.eval v) ⊓ a.eval v
        = (a.eval v ⇨ b.eval v ⇨ c.eval v) ⊓ a.eval v ⊓ ((a.eval v ⇨ b.eval v) ⊓ a.eval v) := by
          ac_rfl
      _ ≤ (b.eval v ⇨ c.eval v) ⊓ b.eval v := inf_le_inf himp_inf_le himp_inf_le
      _ ≤ c.eval v := himp_inf_le
  | axD3 a b c =>
    simp only [IntFormula.eval_imp, IntFormula.eval_or, himp_eq_top_iff, le_himp_iff, inf_sup_left]
    exact sup_le ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
      ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)

/-- Intuitionistic consistency of the empty theory: `∅ ⊬_IPC ⊥`. -/
theorem not_intProvable_empty_bot : ¬ IntProvable (∅ : Set (IntFormula P)) .bot := fun h ↦
  Bool.false_ne_true (h.eval_eq_top (v := fun _ ↦ false) (IntFormula.modelsTheory_empty _))

/-- Excluded middle `p ∨ ¬p` is not intuitionistically provable from `∅` (refuted on `Fin 3`). -/
theorem not_intProvable_empty_em (p : P) :
    ¬ IntProvable (∅ : Set (IntFormula P)) ((IntFormula.var p).or (IntFormula.var p).neg) := by
  intro h
  let inst : HeytingAlgebra (Fin 3) := (LinearOrder.toBiheytingAlgebra (Fin 3)).toHeytingAlgebra
  have heval := @eval_eq_top P ∅ _ (Fin 3) inst (fun _ ↦ (1 : Fin 3)) h
    (@IntFormula.modelsTheory_empty P (Fin 3) inst _)
  exact (by decide : ((1 : Fin 3) ⊔ (1 : Fin 3)ᶜ) ≠ ⊤) (by simpa using heval)

/-- Double-negation elimination `¬¬p → p` is not intuitionistically provable from `∅` (`Fin 3`). -/
theorem not_intProvable_empty_dne (p : P) :
    ¬ IntProvable (∅ : Set (IntFormula P)) ((IntFormula.var p).neg.neg.imp (IntFormula.var p)) := by
  intro h
  let inst : HeytingAlgebra (Fin 3) := (LinearOrder.toBiheytingAlgebra (Fin 3)).toHeytingAlgebra
  have heval := @eval_eq_top P ∅ _ (Fin 3) inst (fun _ ↦ (1 : Fin 3)) h
    (@IntFormula.modelsTheory_empty P (Fin 3) inst _)
  exact (by decide : ((1 : Fin 3)ᶜᶜ ⇨ (1 : Fin 3)) ≠ ⊤) (by simpa using heval)

/-- Non-vacuity witness: there exists a formula intuitionistically provable from `∅`. -/
theorem exists_intProvable_empty : ∃ φ : IntFormula P, IntProvable ∅ φ := ⟨.top, top⟩

/-- Non-tautology witness: there exists a formula not intuitionistically provable from `∅`. -/
theorem exists_not_intProvable_empty : ∃ φ : IntFormula P, ¬ IntProvable ∅ φ :=
  ⟨.bot, not_intProvable_empty_bot⟩
end Calculus
end IntProvable

namespace ClassicIntProvable
section Calculus
variable {P : Type u} {Q : Type v} {Γ Δ : Set (IntFormula P)} {φ ψ χ : IntFormula P}
/-- Hypothesis rule: every `φ ∈ Γ` is classically provable from `Γ`. -/
theorem hyp (h : φ ∈ Γ) : ClassicIntProvable Γ φ := IntProvable.hyp (Set.mem_union_left _ h)

/-- Modus Ponens: from `φ → ψ` and `φ`, infer `ψ`. -/
theorem mp (h₁ : ClassicIntProvable Γ (φ.imp ψ)) (h₂ : ClassicIntProvable Γ φ) :
    ClassicIntProvable Γ ψ := IntProvable.mp h₁ h₂

/-- Implication axiom `(I1)`: `φ → (ψ → φ)`. -/
theorem axI1 (φ ψ : IntFormula P) : ClassicIntProvable Γ (φ.imp (ψ.imp φ)) := IntProvable.axI1 φ ψ

/-- Implication distribution axiom `(I2)`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
theorem axI2 (φ ψ χ : IntFormula P) :
    ClassicIntProvable Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) :=
  IntProvable.axI2 φ ψ χ

/-- Conjunction left elimination `(C1)`: `(φ ∧ ψ) → φ`. -/
theorem axC1 (φ ψ : IntFormula P) : ClassicIntProvable Γ ((φ.and ψ).imp φ) := IntProvable.axC1 φ ψ

/-- Conjunction right elimination `(C2)`: `(φ ∧ ψ) → ψ`. -/
theorem axC2 (φ ψ : IntFormula P) : ClassicIntProvable Γ ((φ.and ψ).imp ψ) := IntProvable.axC2 φ ψ

/-- Conjunction introduction `(C3)`: `φ → (ψ → (φ ∧ ψ))`. -/
theorem axC3 (φ ψ : IntFormula P) : ClassicIntProvable Γ (φ.imp (ψ.imp (φ.and ψ))) :=
  IntProvable.axC3 φ ψ

/-- Disjunction left introduction `(D1)`: `φ → (φ ∨ ψ)`. -/
theorem axD1 (φ ψ : IntFormula P) : ClassicIntProvable Γ (φ.imp (φ.or ψ)) := IntProvable.axD1 φ ψ

/-- Disjunction right introduction `(D2)`: `ψ → (φ ∨ ψ)`. -/
theorem axD2 (φ ψ : IntFormula P) : ClassicIntProvable Γ (ψ.imp (φ.or ψ)) := IntProvable.axD2 φ ψ

/-- Disjunction elimination `(D3)`: `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
theorem axD3 (φ ψ χ : IntFormula P) :
    ClassicIntProvable Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ))) :=
  IntProvable.axD3 φ ψ χ

/-- Ex falso quodlibet `(EFQ)`: `⊥ → φ`. -/
theorem axEFQ (φ : IntFormula P) : ClassicIntProvable Γ (IntFormula.bot.imp φ) :=
  IntProvable.axEFQ φ

/-- Double-negation elimination `(DNE)`: `¬¬φ → φ`. -/
theorem axDNE (φ : IntFormula P) : ClassicIntProvable Γ (φ.neg.neg.imp φ) :=
  IntProvable.hyp (Set.mem_union_right _ ⟨φ, rfl⟩)

/-- Classical provability from `Γ` coincides with intuitionistic provability from `Γ ∪ dneSet P`. -/
theorem iff_intProvable_union_dne :
    ClassicIntProvable Γ φ ↔ IntProvable (Γ ∪ dneSet P) φ := Iff.rfl

/-- Cut (transitivity of classical provability) for `ClassicIntProvable`. -/
theorem of_forall_provable (hΔ : ClassicIntProvable Δ φ)
    (hΓ : ∀ θ ∈ Δ, ClassicIntProvable Γ θ) : ClassicIntProvable Γ φ :=
  IntProvable.of_forall_provable hΔ fun θ hθ ↦ by
    rcases hθ with hmem | hmem
    · exact hΓ θ hmem
    · exact IntProvable.hyp (Set.mem_union_right _ hmem)

/-- Monotonicity of `ClassicIntProvable` under theory inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : ClassicIntProvable Γ φ) : ClassicIntProvable Δ φ :=
  IntProvable.mono (Set.union_subset_union_left _ hsub) h

/-- Uniform substitution invariance of `ClassicIntProvable` along `σ : P → IntFormula Q`. -/
theorem bind (σ : P → IntFormula Q) (h : ClassicIntProvable Γ φ) :
    ClassicIntProvable (IntFormula.bind σ '' Γ) (φ.bind σ) :=
  (IntProvable.bind σ h).mono <| by
    rintro _ ⟨θ, hθ | ⟨a, rfl⟩, rfl⟩
    · exact Set.mem_union_left _ (Set.mem_image_of_mem _ hθ)
    · exact Set.mem_union_right _ ⟨a.bind σ, rfl⟩

/-- Variable-renaming invariance of `ClassicIntProvable` along `f : P → Q`. -/
theorem map (f : P → Q) (h : ClassicIntProvable Γ φ) :
    ClassicIntProvable (IntFormula.map f '' Γ) (φ.map f) := by
  have himg : IntFormula.map f '' Γ = IntFormula.bind (IntFormula.var ∘ f) '' Γ := by
    ext θ; simp [IntFormula.map_eq_bind]
  rw [himg, IntFormula.map_eq_bind]; exact h.bind (IntFormula.var ∘ f)

/-- Classical Deduction Theorem: `insert φ Γ ⊢_CPC ψ ↔ Γ ⊢_CPC φ → ψ`. -/
theorem insert_iff : ClassicIntProvable (insert φ Γ) ψ ↔ ClassicIntProvable Γ (φ.imp ψ) := by
  rw [classicIntProvable_iff, classicIntProvable_iff, Set.insert_union, IntProvable.insert_iff]

/-- Syntactic compactness of `ClassicIntProvable`. -/
theorem iff_exists_finset_subset : ClassicIntProvable Γ φ ↔
    ∃ Γ₀ : Finset (IntFormula P), (↑Γ₀ : Set (IntFormula P)) ⊆ Γ ∧ ClassicIntProvable (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Γ₀, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  rcases IntProvable.iff_exists_finset_subset.mp h with ⟨Δ₀, hsub, h₀⟩
  refine ⟨Δ₀.filter (· ∈ Γ), fun θ hθ ↦ (Finset.mem_filter.mp hθ).2,
    h₀.toClassic.of_forall_provable fun θ hθ ↦ ?_⟩
  rcases hsub hθ with hΓ | ⟨a, rfl⟩
  · exact .hyp (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hθ, hΓ⟩))
  · exact .axDNE a

/-- Law of excluded middle `Γ ⊢_CPC φ ∨ ¬φ` in classical propositional logic. -/
theorem em (φ : IntFormula P) : ClassicIntProvable Γ (φ.or φ.neg) := by
  apply ClassicIntProvable.mp (.axDNE (φ.or φ.neg))
  rw [IntFormula.neg_def, ← insert_iff, classicIntProvable_iff]
  have hneg : IntProvable (insert (φ.or φ.neg).neg Γ ∪ dneSet P) (φ.or φ.neg).neg :=
    .hyp (Set.mem_union_left _ (Set.mem_insert _ Γ))
  exact .mp ((IntProvable.axD2 φ φ.neg).imp_trans hneg) ((IntProvable.axD1 φ φ.neg).imp_trans hneg)

/-- Algebraic soundness of `ClassicIntProvable` in Boolean algebras. -/
theorem eval_eq_top {B : Type*} [BooleanAlgebra B] {v : P → B} (h : ClassicIntProvable Γ φ)
    (hv : IntFormula.ModelsTheory v Γ) : φ.eval v = ⊤ :=
  IntProvable.eval_eq_top h <| by
    rintro _ (hΓ | ⟨a, rfl⟩); exacts [hv _ hΓ, by simp]

/-- Classical consistency of the empty theory: `∅ ⊬_CPC ⊥`. -/
theorem not_classicIntProvable_empty_bot : ¬ ClassicIntProvable (∅ : Set (IntFormula P)) .bot :=
  fun h ↦ Bool.false_ne_true (h.eval_eq_top (v := fun _ ↦ false) (IntFormula.modelsTheory_empty _))
end Calculus
end ClassicIntProvable

/-! ### Intuitionistic Lindenbaum–Tarski Heyting Algebra and Strong Completeness -/

/-- Provable bi-implication setoid `φ ~_Γ ψ ↔ Γ ⊢_IPC φ ↔ ψ` on `IntFormula P`. -/
def intLindenbaumSetoid {P : Type u} (Γ : Set (IntFormula P)) : Setoid (IntFormula P) where
  r φ ψ := IntProvable Γ (φ.biimp ψ)
  iseqv := ⟨fun φ ↦ .and_intro (.imp_refl φ) (.imp_refl φ),
    fun h ↦ .and_intro h.and_elim_right h.and_elim_left,
    fun h₁ h₂ ↦ .and_intro (h₁.and_elim_left.imp_trans h₂.and_elim_left)
      (h₂.and_elim_right.imp_trans h₁.and_elim_right)⟩

/-- Characterization of the relation of `intLindenbaumSetoid Γ` via provable bi-implication. -/
@[simp] lemma intLindenbaumSetoid_r {P : Type u} {Γ : Set (IntFormula P)} {φ ψ : IntFormula P} :
    (intLindenbaumSetoid Γ).r φ ψ ↔ IntProvable Γ (φ.biimp ψ) := Iff.rfl

/-- Intuitionistic Lindenbaum–Tarski quotient algebra `IntFormula P / ~_Γ`. -/
def IntLindenbaum {P : Type u} (Γ : Set (IntFormula P)) : Type u := Quotient (intLindenbaumSetoid Γ)
namespace IntLindenbaum
section Algebra
variable {P : Type u} {Γ : Set (IntFormula P)}
/-- Canonical quotient map sending `φ : IntFormula P` to `[φ]_Γ : IntLindenbaum Γ`. -/
def mk (Γ : Set (IntFormula P)) (φ : IntFormula P) : IntLindenbaum Γ :=
  Quotient.mk (intLindenbaumSetoid Γ) φ

/-- Definitional unfolding of `IntLindenbaum.mk`. -/
lemma mk_def (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntLindenbaum.mk Γ φ = ⟦φ⟧ := rfl

/-- Equality of equivalence classes in `IntLindenbaum Γ` is provable bi-implication. -/
@[simp, grind =] theorem mk_eq_mk_iff {φ ψ : IntFormula P} :
    mk Γ φ = mk Γ ψ ↔ IntProvable Γ (φ.biimp ψ) := Quotient.eq

/-- Surjectivity of `IntLindenbaum.mk Γ`. -/
theorem surjective_mk (Γ : Set (IntFormula P)) : Function.Surjective (mk Γ) :=
  Quotient.mk_surjective

/-- Partial order on `IntLindenbaum Γ` given by `[φ]_Γ ≤ [ψ]_Γ ↔ Γ ⊢_IPC φ → ψ`. -/
instance instPartialOrder : PartialOrder (IntLindenbaum Γ) where
  le := Quotient.lift₂ (fun φ ψ ↦ IntProvable Γ (φ.imp ψ)) fun _ _ _ _ hφ hψ ↦ propext
    ⟨fun h ↦ hφ.and_elim_right.imp_trans (h.imp_trans hψ.and_elim_left),
     fun h ↦ hφ.and_elim_left.imp_trans (h.imp_trans hψ.and_elim_right)⟩
  le_refl a := Quotient.inductionOn a IntProvable.imp_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ IntProvable.imp_trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦ Quotient.sound (.and_intro h₁ h₂)

/-- Order on `IntLindenbaum Γ` is characterized by intuitionistic provable implication. -/
@[simp, grind =] theorem mk_le_mk_iff {φ ψ : IntFormula P} :
    mk Γ φ ≤ mk Γ ψ ↔ IntProvable Γ (φ.imp ψ) := Iff.rfl

/-- Canonical `HeytingAlgebra` structure on `IntLindenbaum Γ`. -/
instance instHeytingAlgebra : HeytingAlgebra (IntLindenbaum Γ) where
  sup := Quotient.map₂ IntFormula.or fun φ₁ φ₂ hφ ψ₁ ψ₂ hψ ↦ .and_intro
    (IntProvable.or_imp_iff.mpr ⟨hφ.and_elim_left.imp_trans (.axD1 φ₂ ψ₂),
      hψ.and_elim_left.imp_trans (.axD2 φ₂ ψ₂)⟩)
    (IntProvable.or_imp_iff.mpr ⟨hφ.and_elim_right.imp_trans (.axD1 φ₁ ψ₁),
      hψ.and_elim_right.imp_trans (.axD2 φ₁ ψ₁)⟩)
  le_sup_left a b := Quotient.inductionOn₂ a b IntProvable.axD1
  le_sup_right a b := Quotient.inductionOn₂ a b IntProvable.axD2
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ IntProvable.or_imp_iff.mpr ⟨h₁, h₂⟩
  inf := Quotient.map₂ IntFormula.and fun φ₁ φ₂ hφ ψ₁ ψ₂ hψ ↦ .and_intro
    (IntProvable.imp_and_iff.mpr ⟨(IntProvable.axC1 φ₁ ψ₁).imp_trans hφ.and_elim_left,
      (IntProvable.axC2 φ₁ ψ₁).imp_trans hψ.and_elim_left⟩)
    (IntProvable.imp_and_iff.mpr ⟨(IntProvable.axC1 φ₂ ψ₂).imp_trans hφ.and_elim_right,
      (IntProvable.axC2 φ₂ ψ₂).imp_trans hψ.and_elim_right⟩)
  inf_le_left a b := Quotient.inductionOn₂ a b IntProvable.axC1
  inf_le_right a b := Quotient.inductionOn₂ a b IntProvable.axC2
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ IntProvable.imp_and_iff.mpr ⟨h₁, h₂⟩
  top := mk Γ IntFormula.top
  le_top a := Quotient.inductionOn a fun φ ↦ .mp (.axI1 _ φ) IntProvable.top
  bot := mk Γ IntFormula.bot
  bot_le a := Quotient.inductionOn a IntProvable.axEFQ
  himp := Quotient.map₂ IntFormula.imp fun _ _ hφ _ _ hψ ↦ .and_intro
    (IntProvable.and_imp_iff.mp <| (IntProvable.imp_and_iff.mpr
      ⟨.axC1 _ _, (IntProvable.axC2 _ _).imp_trans hφ.and_elim_right⟩).imp_trans
        ((IntProvable.and_imp_iff.mpr (.imp_refl _)).imp_trans hψ.and_elim_left))
    (IntProvable.and_imp_iff.mp <| (IntProvable.imp_and_iff.mpr
      ⟨.axC1 _ _, (IntProvable.axC2 _ _).imp_trans hφ.and_elim_left⟩).imp_trans
        ((IntProvable.and_imp_iff.mpr (.imp_refl _)).imp_trans hψ.and_elim_right))
  le_himp_iff a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ IntProvable.and_imp_iff.symm
  compl := Quotient.map IntFormula.neg fun _ _ hφ ↦ .and_intro
    (.mp (IntProvable.contrapos _ _) hφ.and_elim_right)
    (.mp (IntProvable.contrapos _ _) hφ.and_elim_left)
  himp_bot a := Quotient.inductionOn a fun _ ↦ rfl

/-- The quotient class of `IntFormula.bot` in `IntLindenbaum Γ` is `⊥`. -/
@[simp, grind =] theorem mk_bot : IntLindenbaum.mk Γ IntFormula.bot = ⊥ := rfl

/-- The quotient class of `IntFormula.top` in `IntLindenbaum Γ` is `⊤`. -/
@[simp, grind =] theorem mk_top : IntLindenbaum.mk Γ IntFormula.top = ⊤ := rfl

/-- The quotient map `IntLindenbaum.mk Γ` sends conjunction to binary meet `⊓`. -/
@[simp, grind =] theorem mk_inf (φ ψ : IntFormula P) :
    IntLindenbaum.mk Γ (φ.and ψ) = IntLindenbaum.mk Γ φ ⊓ IntLindenbaum.mk Γ ψ := rfl

/-- The quotient map `IntLindenbaum.mk Γ` sends disjunction to binary join `⊔`. -/
@[simp, grind =] theorem mk_sup (φ ψ : IntFormula P) :
    IntLindenbaum.mk Γ (φ.or ψ) = IntLindenbaum.mk Γ φ ⊔ IntLindenbaum.mk Γ ψ := rfl

/-- The quotient map `IntLindenbaum.mk Γ` sends implication to Heyting implication `⇨`. -/
@[simp, grind =] theorem mk_himp (φ ψ : IntFormula P) :
    IntLindenbaum.mk Γ (φ.imp ψ) = IntLindenbaum.mk Γ φ ⇨ IntLindenbaum.mk Γ ψ := rfl

/-- The quotient map `IntLindenbaum.mk Γ` sends negation to pseudocomplement `ᶜ`. -/
@[simp, grind =] theorem mk_compl (φ : IntFormula P) :
    IntLindenbaum.mk Γ φ.neg = (IntLindenbaum.mk Γ φ)ᶜ := rfl

/-- Evaluating any formula `φ` in `IntLindenbaum Γ` under `p ↦ [var p]_Γ` recovers `[φ]_Γ`. -/
@[simp] theorem eval_mk_var (φ : IntFormula P) :
    φ.eval (fun p ↦ IntLindenbaum.mk Γ (IntFormula.var p)) = IntLindenbaum.mk Γ φ := by
  induction φ <;> simp [*]

/-- In `IntLindenbaum Γ`, `[φ]_Γ = ⊤` holds if and only if `Γ ⊢_IPC φ`. -/
@[simp, grind =] theorem mk_eq_top_iff {φ : IntFormula P} : mk Γ φ = ⊤ ↔ IntProvable Γ φ := by
  rw [← mk_top, mk_eq_mk_iff]
  exact ⟨fun h ↦ .mp h.and_elim_right IntProvable.top,
    fun h ↦ .and_intro (.mp (.axI1 _ φ) IntProvable.top) (.mp (.axI1 φ _) h)⟩

/-- `IntLindenbaum Γ` is nontrivial if and only if `Γ` is consistent (`Γ ⊬_IPC ⊥`). -/
theorem nontrivial_iff_not_intProvable_bot (Γ : Set (IntFormula P)) :
    Nontrivial (IntLindenbaum Γ) ↔ ¬ IntProvable Γ IntFormula.bot := by
  refine ⟨fun h hbot ↦ ?_,
    fun hcons ↦ ⟨⟨⊥, ⊤, fun hbt ↦ hcons (mk_eq_top_iff.mp (mk_bot.trans hbt))⟩⟩⟩
  exact @bot_ne_top (IntLindenbaum Γ) _ _ h (mk_bot.symm.trans (mk_eq_top_iff.mpr hbot))

/-- The free intuitionistic Lindenbaum–Tarski Heyting algebra `IntLindenbaum ∅` is nontrivial. -/
instance instNontrivialEmpty : Nontrivial (IntLindenbaum (∅ : Set (IntFormula P))) :=
  (nontrivial_iff_not_intProvable_bot ∅).mpr IntProvable.not_intProvable_empty_bot

/-- Universal evaluation Heyting homomorphism `IntLindenbaum Γ → H` induced by `v : P → H`. -/
def lift {H : Type*} [HeytingAlgebra H] (v : P → H) (hv : IntFormula.ModelsTheory v Γ) :
    HeytingHom (IntLindenbaum Γ) H where
  toFun := Quotient.lift (fun φ ↦ φ.eval v) fun φ ψ h ↦
    (IntFormula.eval_biimp_eq_top_iff v φ ψ).mp (h.eval_eq_top hv)
  map_sup' a b := Quotient.inductionOn₂ a b fun φ ψ ↦ IntFormula.eval_or v φ ψ
  map_inf' a b := Quotient.inductionOn₂ a b fun φ ψ ↦ IntFormula.eval_and v φ ψ
  map_bot' := IntFormula.eval_bot v
  map_himp' a b := Quotient.inductionOn₂ a b fun φ ψ ↦ IntFormula.eval_imp v φ ψ

/-- Evaluating `IntLindenbaum.lift v hv` on `[φ]_Γ` returns `φ.eval v`. -/
@[simp, grind =] theorem lift_mk {H : Type*} [HeytingAlgebra H] (v : P → H)
    (hv : IntFormula.ModelsTheory v Γ) (φ : IntFormula P) : lift v hv (mk Γ φ) = φ.eval v := rfl

/-- Universal bijection between `HeytingHom (IntLindenbaum Γ) H` and `Γ`-modeling valuations. -/
def homEquiv (Γ : Set (IntFormula P)) (H : Type*) [HeytingAlgebra H] :
    HeytingHom (IntLindenbaum Γ) H ≃ {v : P → H // IntFormula.ModelsTheory v Γ} where
  toFun f := ⟨f ∘ fun p ↦ mk Γ (IntFormula.var p), fun ψ hψ ↦ by
    rw [← HeytingHomClass.map_intFormula_eval f (fun p ↦ mk Γ (IntFormula.var p)) ψ,
      eval_mk_var, mk_eq_top_iff.mpr (.hyp hψ), map_top]⟩
  invFun v := lift v.val v.property
  left_inv f := HeytingHom.ext fun a ↦ Quotient.inductionOn a fun φ ↦ by
    change φ.eval (f ∘ fun p ↦ mk Γ (IntFormula.var p)) = f (mk Γ φ)
    rw [← HeytingHomClass.map_intFormula_eval f (fun p ↦ mk Γ (IntFormula.var p)) φ, eval_mk_var]
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Forward action of `IntLindenbaum.homEquiv Γ H` on a Heyting homomorphism `f`. -/
@[simp, grind =] theorem homEquiv_apply {H : Type*} [HeytingAlgebra H]
    (f : HeytingHom (IntLindenbaum Γ) H) (p : P) :
    (homEquiv Γ H f).val p = f (mk Γ (IntFormula.var p)) := rfl

/-- Inverse action of `IntLindenbaum.homEquiv Γ H` on a `Γ`-modeling valuation `v`. -/
@[simp, grind =] theorem homEquiv_symm_apply {H : Type*} [HeytingAlgebra H]
    (v : {v : P → H // IntFormula.ModelsTheory v Γ}) :
    (homEquiv Γ H).symm v = lift v.val v.property := rfl

/-- Free Heyting algebra universal property of `IntLindenbaum ∅`. -/
def freeHomEquiv (H : Type*) [HeytingAlgebra H] :
    HeytingHom (IntLindenbaum (∅ : Set (IntFormula P))) H ≃ (P → H) :=
  (homEquiv (∅ : Set (IntFormula P)) H).trans
    (Equiv.subtypeUnivEquiv IntFormula.modelsTheory_empty)

/-- Forward action of `IntLindenbaum.freeHomEquiv H` on a Heyting homomorphism `f`. -/
@[simp, grind =] theorem freeHomEquiv_apply {H : Type*} [HeytingAlgebra H]
    (f : HeytingHom (IntLindenbaum (∅ : Set (IntFormula P))) H) (p : P) :
    freeHomEquiv H f p = f (mk ∅ (IntFormula.var p)) := rfl

/-- Inverse action of `IntLindenbaum.freeHomEquiv H` on a valuation `v` at `[φ]_∅`. -/
@[simp, grind =] theorem freeHomEquiv_symm_apply {H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ : IntFormula P) : (freeHomEquiv H).symm v (mk ∅ φ) = φ.eval v := rfl
end Algebra
end IntLindenbaum

namespace IntProvable
section Completeness
variable {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P}
/-- Strong Heyting algebraic soundness and completeness of intuitionistic propositional logic. -/
theorem iff_forall_eval_eq_top : IntProvable Γ φ ↔
    ∀ (H : Type u) [HeytingAlgebra H] (v : P → H), IntFormula.ModelsTheory v Γ → φ.eval v = ⊤ := by
  refine ⟨fun h _ _ _ hv ↦ h.eval_eq_top hv, fun h ↦ ?_⟩
  have hmod : IntFormula.ModelsTheory (fun p ↦ IntLindenbaum.mk Γ (.var p)) Γ := fun ψ hψ ↦ by
    rw [IntLindenbaum.eval_mk_var]; exact IntLindenbaum.mk_eq_top_iff.mpr (.hyp hψ)
  have htop := h (IntLindenbaum Γ) (fun p ↦ IntLindenbaum.mk Γ (.var p)) hmod
  rw [IntLindenbaum.eval_mk_var] at htop; exact IntLindenbaum.mk_eq_top_iff.mp htop

/-- Equivalence between `IntProvable Γ φ` and `IntFormula.HeytingEntails Γ φ`. -/
theorem iff_heytingEntails : IntProvable Γ φ ↔ IntFormula.HeytingEntails Γ φ :=
  iff_forall_eval_eq_top

/-- Universe-lifted strong Heyting soundness and completeness across `Type (max u w)`. -/
theorem iff_forall_eval_eq_top_ulift : IntProvable Γ φ ↔
    ∀ (H : Type (max u w)) [HeytingAlgebra H] (v : P → H),
      IntFormula.ModelsTheory v Γ → φ.eval v = ⊤ := by
  refine ⟨fun h _ _ _ hv ↦ h.eval_eq_top hv, fun h ↦ ?_⟩
  let e : ULift.{w, u} (IntLindenbaum Γ) ≃ IntLindenbaum Γ := Equiv.ulift
  let instU : HeytingAlgebra (ULift.{w, u} (IntLindenbaum Γ)) := e.heytingAlgebra
  let v₀ : P → IntLindenbaum Γ := fun p ↦ IntLindenbaum.mk Γ (.var p)
  have hmod : @IntFormula.ModelsTheory P (ULift.{w, u} (IntLindenbaum Γ)) instU
      (e.symm ∘ v₀) Γ := fun ψ hψ ↦ by
    rw [IntFormula.eval_equiv_heytingAlgebra e, IntLindenbaum.eval_mk_var,
      IntLindenbaum.mk_eq_top_iff.mpr (.hyp hψ)]
    rfl
  have htop := @h (ULift.{w, u} (IntLindenbaum Γ)) instU (e.symm ∘ v₀) hmod
  rw [IntFormula.eval_equiv_heytingAlgebra e, IntLindenbaum.eval_mk_var] at htop
  exact IntLindenbaum.mk_eq_top_iff.mp (congrArg ULift.down htop)
end Completeness
end IntProvable

/-! ### Classical Lindenbaum–Tarski Boolean Algebra and Strong Boolean Completeness -/

/-- Classical provable bi-implication setoid `φ ~^c_Γ ψ ↔ Γ ⊢_CPC φ ↔ ψ` on `IntFormula P`. -/
def classicLindenbaumSetoid {P : Type u} (Γ : Set (IntFormula P)) : Setoid (IntFormula P) :=
  intLindenbaumSetoid (Γ ∪ ClassicIntProvable.dneSet P)

/-- Characterization of the relation of `classicLindenbaumSetoid Γ` via classical bi-implication. -/
@[simp] lemma classicLindenbaumSetoid_r {P : Type u} {Γ : Set (IntFormula P)} {φ ψ : IntFormula P} :
    (classicLindenbaumSetoid Γ).r φ ψ ↔ ClassicIntProvable Γ (φ.biimp ψ) := Iff.rfl

/-- Classical Lindenbaum–Tarski quotient algebra `IntFormula P / ~^c_Γ`. -/
def ClassicLindenbaum {P : Type u} (Γ : Set (IntFormula P)) : Type u :=
  Quotient (classicLindenbaumSetoid Γ)
namespace ClassicLindenbaum
section Algebra
variable {P : Type u} {Γ : Set (IntFormula P)}
/-- Canonical quotient map sending `φ : IntFormula P` to `[φ]^c_Γ : ClassicLindenbaum Γ`. -/
def mk (Γ : Set (IntFormula P)) (φ : IntFormula P) : ClassicLindenbaum Γ :=
  Quotient.mk (classicLindenbaumSetoid Γ) φ

/-- Definitional unfolding of `ClassicLindenbaum.mk`. -/
lemma mk_def (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    ClassicLindenbaum.mk Γ φ = ⟦φ⟧ := rfl

/-- Equality of equivalence classes in `ClassicLindenbaum Γ` is classical bi-implication. -/
@[simp, grind =] theorem mk_eq_mk_iff {φ ψ : IntFormula P} :
    mk Γ φ = mk Γ ψ ↔ ClassicIntProvable Γ (φ.biimp ψ) := Quotient.eq

/-- Canonical `BooleanAlgebra` structure on `ClassicLindenbaum Γ`. -/
instance instBooleanAlgebra : BooleanAlgebra (ClassicLindenbaum Γ) :=
  let _ : HeytingAlgebra (ClassicLindenbaum Γ) :=
    IntLindenbaum.instHeytingAlgebra (Γ := Γ ∪ ClassicIntProvable.dneSet P)
  BooleanAlgebra.ofRegular fun a ↦ Quotient.inductionOn a fun φ ↦
    le_antisymm (IntProvable.hyp (Set.mem_union_right _ ⟨φ.or φ.neg, rfl⟩)) le_compl_compl

/-- Order on `ClassicLindenbaum Γ` is characterized by classical provable implication. -/
@[simp, grind =] theorem mk_le_mk_iff {φ ψ : IntFormula P} :
    mk Γ φ ≤ mk Γ ψ ↔ ClassicIntProvable Γ (φ.imp ψ) := Iff.rfl

/-- The quotient class of `IntFormula.bot` in `ClassicLindenbaum Γ` is `⊥`. -/
@[simp, grind =] theorem mk_bot : ClassicLindenbaum.mk Γ IntFormula.bot = ⊥ := rfl

/-- The quotient class of `IntFormula.top` in `ClassicLindenbaum Γ` is `⊤`. -/
@[simp, grind =] theorem mk_top : ClassicLindenbaum.mk Γ IntFormula.top = ⊤ := rfl

/-- The quotient map `ClassicLindenbaum.mk Γ` sends conjunction to binary meet `⊓`. -/
@[simp, grind =] theorem mk_inf (φ ψ : IntFormula P) :
    ClassicLindenbaum.mk Γ (φ.and ψ) = ClassicLindenbaum.mk Γ φ ⊓ ClassicLindenbaum.mk Γ ψ := rfl

/-- The quotient map `ClassicLindenbaum.mk Γ` sends disjunction to binary join `⊔`. -/
@[simp, grind =] theorem mk_sup (φ ψ : IntFormula P) :
    ClassicLindenbaum.mk Γ (φ.or ψ) = ClassicLindenbaum.mk Γ φ ⊔ ClassicLindenbaum.mk Γ ψ := rfl

/-- The quotient map `ClassicLindenbaum.mk Γ` sends implication to Heyting implication `⇨`. -/
@[simp, grind =] theorem mk_himp (φ ψ : IntFormula P) :
    ClassicLindenbaum.mk Γ (φ.imp ψ) = ClassicLindenbaum.mk Γ φ ⇨ ClassicLindenbaum.mk Γ ψ := rfl

/-- The quotient map `ClassicLindenbaum.mk Γ` sends negation to Boolean complement `ᶜ`. -/
@[simp, grind =] theorem mk_compl (φ : IntFormula P) :
    ClassicLindenbaum.mk Γ φ.neg = (ClassicLindenbaum.mk Γ φ)ᶜ := rfl

/-- Evaluating `φ` in `ClassicLindenbaum Γ` under `p ↦ [var p]^c_Γ` recovers `[φ]^c_Γ`. -/
@[simp] theorem eval_mk_var (φ : IntFormula P) :
    φ.eval (fun p ↦ ClassicLindenbaum.mk Γ (IntFormula.var p)) = ClassicLindenbaum.mk Γ φ := by
  induction φ <;> simp [*]

/-- In `ClassicLindenbaum Γ`, `[φ]^c_Γ = ⊤` holds if and only if `Γ ⊢_CPC φ`. -/
@[simp, grind =] theorem mk_eq_top_iff {φ : IntFormula P} :
    mk Γ φ = ⊤ ↔ ClassicIntProvable Γ φ :=
  IntLindenbaum.mk_eq_top_iff (Γ := Γ ∪ ClassicIntProvable.dneSet P)
end Algebra
end ClassicLindenbaum

/-- Strong Boolean algebraic soundness and completeness of `ClassicIntProvable`. -/
theorem ClassicIntProvable.iff_forall_eval_eq_top {P : Type u} {Γ : Set (IntFormula P)}
    {φ : IntFormula P} : ClassicIntProvable Γ φ ↔
    ∀ (B : Type u) [BooleanAlgebra B] (v : P → B), IntFormula.ModelsTheory v Γ → φ.eval v = ⊤ := by
  refine ⟨fun h _ _ _ hv ↦ h.eval_eq_top hv, fun h ↦ ?_⟩
  have hmod : IntFormula.ModelsTheory (fun p ↦ ClassicLindenbaum.mk Γ (.var p)) Γ := fun ψ hψ ↦ by
    rw [ClassicLindenbaum.eval_mk_var]; exact ClassicLindenbaum.mk_eq_top_iff.mpr (.hyp hψ)
  have htop := h (ClassicLindenbaum Γ) (fun p ↦ ClassicLindenbaum.mk Γ (.var p)) hmod
  rw [ClassicLindenbaum.eval_mk_var] at htop; exact ClassicLindenbaum.mk_eq_top_iff.mp htop
