module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Basic.Nontrivial.Defs

import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Order.Zorn

/-!
# Polymodal Propositional Syntax, Classical Completeness, and Japaridze's Logic GLP

This module develops polymodal propositional syntax over arbitrary universe-polymorphic modality
index and propositional-variable types, classical propositional Hilbert deduction and Lindenbaum
completeness treating modal formulas as propositional atoms, and Japaridze's polymodal provability
logic $\mathrm{GLP}$ over $\mathbb{N}$-indexed provability modalities:

- **Polymodal syntax (`ModalLogic.PolymodalFormula`)**: formulas built from variables, $\bot$,
  $\to$, and indexed boxes $[i]\varphi$, together with derived connectives ($\neg$, $\top$,
  $\lor$, $\land$, $\leftrightarrow$, $\langle i \rangle$, $\boxdot_i$), finite list conjunctions
  and disjunctions (`conjList`, `disjList`), and simultaneous variable substitution (`subst`).
- **Classical propositional calculus (`DerivesCL`, `propEval`, `IsMaximalConsistentCL`)**:
  Hilbert-style classical derivability, propositional evaluation treating each $[i]\varphi$ as
  an independent Boolean atom, deduction theorem, finite compactness, Zorn-based Lindenbaum
  extension, maximal consistent set closure properties, soundness and completeness, and standard
  derived rules.
- **Japaridze's polymodal provability logic $\mathrm{GLP}$ (`GLPBaseAxiom`, `DerivesGLP`)**:
  base axiom schemas ($\mathrm{K}_n$, $\mathrm{4}_n$, Löb's schema $\mathrm{L}_n$, monotonicity
  $[n]\varphi \to [n+1]\varphi$, and negative introspection
  $\neg[n]\varphi \to [n+1]\neg[n]\varphi$) together with one-step $[0]$-axiomatization
  (`boxZero`) and modus ponens, preserving the full deduction theorem and compactness while
  admitting $[n]$-necessitation for every $n \in \mathbb{N}$, monotonicity across modalities,
  list-conjunction $\mathrm{K}$-distribution, syntactic consistency under standard Lean axioms,
  and maximal consistent $\mathrm{GLP}$-extensions.

## Main declarations

- `ModalLogic.PolymodalFormula`, `ModalLogic.PolymodalFormula.neg`,
  `ModalLogic.PolymodalFormula.top`, `ModalLogic.PolymodalFormula.or`,
  `ModalLogic.PolymodalFormula.and`, `ModalLogic.PolymodalFormula.iff`,
  `ModalLogic.PolymodalFormula.diamond`, `ModalLogic.PolymodalFormula.boxdot`,
  `ModalLogic.PolymodalFormula.conjList`, `ModalLogic.PolymodalFormula.disjList`,
  `ModalLogic.PolymodalFormula.subst`.
- `ModalLogic.PolymodalFormula.DerivesCL`, `ModalLogic.PolymodalFormula.IsTautology`,
  `ModalLogic.PolymodalFormula.propEval`, `ModalLogic.PolymodalFormula.derivesCL_imp_iff`,
  `ModalLogic.PolymodalFormula.derivesCL_iff_exists_finset`,
  `ModalLogic.PolymodalFormula.derivesCL_iff_exists_conjList`,
  `ModalLogic.PolymodalFormula.IsConsistentCL`,
  `ModalLogic.PolymodalFormula.IsMaximalConsistentCL`,
  `ModalLogic.PolymodalFormula.exists_isMaximalConsistentCL_superset`,
  `ModalLogic.PolymodalFormula.derivesCL_iff_propEval`,
  `ModalLogic.PolymodalFormula.isTautology_iff_forall_propEval`.
- `ModalLogic.PolymodalFormula.GLPBaseAxiom`, `ModalLogic.PolymodalFormula.DerivesGLP`,
  `ModalLogic.PolymodalFormula.derivesGLP_imp_iff`,
  `ModalLogic.PolymodalFormula.derivesGLP_iff_exists_finset`,
  `ModalLogic.PolymodalFormula.derivesGLP_iff_exists_conjList`,
  `ModalLogic.PolymodalFormula.derivesGLP_iff_derivesCL_union`,
  `ModalLogic.PolymodalFormula.DerivesGLP.necZero`,
  `ModalLogic.PolymodalFormula.DerivesGLP.box_le`,
  `ModalLogic.PolymodalFormula.DerivesGLP.nec`,
  `ModalLogic.PolymodalFormula.DerivesGLP.box_conjList_imp`,
  `ModalLogic.PolymodalFormula.not_derivesGLP_bot`,
  `ModalLogic.PolymodalFormula.exists_glp_mcs`.

## References

* Dick de Jongh & Frank Veltman (1990), Provability logics for relative interpretability,
  Mathematical Logic (PP '88), pp. 31–42 — classical source for ILM and Veltman completeness.
* Alessandro Berarducci (1990), The interpretability logic of Peano arithmetic, J. Symbolic
  Logic 55(3):1059–1089 — classical source for ILM / Berarducci completeness.
* Mojtaba Mojtahedi, Borja Sierra Miranda, *Provability Models*, arXiv:2510.06696 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModalLogic

universe u v w z

/-! ### Polymodal Propositional Syntax -/

/-- Polymodal propositional formulas over modality index type `I` and propositional variable
type `P`, built from variables, falsum, implication, and indexed necessity modalities `[i]φ`. -/
inductive PolymodalFormula (I : Type u) (P : Type v) : Type (max u v)
  /-- Propositional variable `p : P`. -/
  | var (p : P) : PolymodalFormula I P
  /-- Falsum $\bot$. -/
  | bot : PolymodalFormula I P
  /-- Classical implication $\varphi \to \psi$. -/
  | imp (φ ψ : PolymodalFormula I P) : PolymodalFormula I P
  /-- Indexed box modality $[i]\varphi$ for $i \in I$. -/
  | box (i : I) (φ : PolymodalFormula I P) : PolymodalFormula I P
  deriving DecidableEq

namespace PolymodalFormula

/-- Default formula $\bot$ in `PolymodalFormula I P`. -/
instance instInhabited {I : Type u} {P : Type v} : Inhabited (PolymodalFormula I P) := ⟨.bot⟩

/-- `PolymodalFormula I P` is nontrivial ($\bot \ne (\bot \to \bot)$). -/
instance instNontrivial {I : Type u} {P : Type v} : Nontrivial (PolymodalFormula I P) :=
  ⟨⟨.bot, .imp .bot .bot, by rintro ⟨⟩⟩⟩

variable {I : Type u} {P : Type v} {Q : Type w} {R : Type z}

/-- Propositional negation $\neg \varphi \coloneqq \varphi \to \bot$. -/
def neg (φ : PolymodalFormula I P) : PolymodalFormula I P := φ.imp .bot

/-- Definitional expansion of `PolymodalFormula.neg`. -/
lemma neg_def (φ : PolymodalFormula I P) : φ.neg = φ.imp .bot := rfl

/-- Injectivity of `PolymodalFormula.neg`. -/
@[simp, grind =] theorem neg_inj {φ ψ : PolymodalFormula I P} : φ.neg = ψ.neg ↔ φ = ψ := by
  simp [neg_def]

/-- Propositional verum $\top \coloneqq \neg \bot$. -/
def top : PolymodalFormula I P := (.bot : PolymodalFormula I P).neg

/-- Definitional expansion of `PolymodalFormula.top`. -/
lemma top_def : (top : PolymodalFormula I P) = (.bot : PolymodalFormula I P).neg := rfl

/-- Verum is distinct from falsum. -/
@[simp] theorem top_ne_bot : (top : PolymodalFormula I P) ≠ .bot := by
  simp [top_def, neg_def]

/-- Falsum is distinct from verum. -/
@[simp] theorem bot_ne_top : (.bot : PolymodalFormula I P) ≠ top :=
  top_ne_bot.symm

/-- Classical disjunction $\varphi \lor \psi \coloneqq \neg \varphi \to \psi$. -/
def or (φ ψ : PolymodalFormula I P) : PolymodalFormula I P := φ.neg.imp ψ

/-- Definitional expansion of `PolymodalFormula.or`. -/
lemma or_def (φ ψ : PolymodalFormula I P) : φ.or ψ = φ.neg.imp ψ := rfl

/-- Injectivity of `PolymodalFormula.or`. -/
@[simp, grind =] theorem or_inj {φ₁ ψ₁ φ₂ ψ₂ : PolymodalFormula I P} :
    φ₁.or ψ₁ = φ₂.or ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  simp [or_def]

/-- Classical conjunction $\varphi \land \psi \coloneqq \neg (\varphi \to \neg \psi)$. -/
def and (φ ψ : PolymodalFormula I P) : PolymodalFormula I P := (φ.imp ψ.neg).neg

/-- Definitional expansion of `PolymodalFormula.and`. -/
lemma and_def (φ ψ : PolymodalFormula I P) : φ.and ψ = (φ.imp ψ.neg).neg := rfl

/-- Injectivity of `PolymodalFormula.and`. -/
@[simp, grind =] theorem and_inj {φ₁ ψ₁ φ₂ ψ₂ : PolymodalFormula I P} :
    φ₁.and ψ₁ = φ₂.and ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  simp [and_def]

/-- Classical biconditional $\varphi \leftrightarrow \psi \coloneqq (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : PolymodalFormula I P) : PolymodalFormula I P := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `PolymodalFormula.iff`. -/
lemma iff_def (φ ψ : PolymodalFormula I P) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Injectivity of `PolymodalFormula.iff`. -/
@[simp, grind =] theorem iff_inj {φ₁ ψ₁ φ₂ ψ₂ : PolymodalFormula I P} :
    φ₁.iff ψ₁ = φ₂.iff ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  simp only [iff_def, and_inj, imp.injEq]
  tauto

/-- Dual diamond modality $\langle i \rangle \varphi \coloneqq \neg [i] \neg \varphi$. -/
def diamond (i : I) (φ : PolymodalFormula I P) : PolymodalFormula I P := (box i φ.neg).neg

/-- Definitional expansion of `PolymodalFormula.diamond`. -/
lemma diamond_def (i : I) (φ : PolymodalFormula I P) :
    diamond i φ = (box i φ.neg).neg := rfl

/-- Injectivity of `PolymodalFormula.diamond`. -/
@[simp, grind =] theorem diamond_inj {i₁ i₂ : I} {φ₁ φ₂ : PolymodalFormula I P} :
    diamond i₁ φ₁ = diamond i₂ φ₂ ↔ i₁ = i₂ ∧ φ₁ = φ₂ := by
  simp [diamond_def]

/-- Reflexive box modality $\boxdot_i \varphi \coloneqq \varphi \land [i]\varphi$. -/
def boxdot (i : I) (φ : PolymodalFormula I P) : PolymodalFormula I P := φ.and (box i φ)

/-- Definitional expansion of `PolymodalFormula.boxdot`. -/
lemma boxdot_def (i : I) (φ : PolymodalFormula I P) :
    boxdot i φ = φ.and (box i φ) := rfl

/-- Injectivity of `PolymodalFormula.boxdot`. -/
@[simp, grind =] theorem boxdot_inj {i₁ i₂ : I} {φ₁ φ₂ : PolymodalFormula I P} :
    boxdot i₁ φ₁ = boxdot i₂ φ₂ ↔ i₁ = i₂ ∧ φ₁ = φ₂ := by
  simp [boxdot_def]

/-- Finite list conjunction, with empty conjunction equal to $\top$. -/
def conjList : List (PolymodalFormula I P) → PolymodalFormula I P
  | [] => top
  | φ :: l => φ.and (conjList l)

/-- Definitional expansion of `PolymodalFormula.conjList`. -/
lemma conjList_def (l : List (PolymodalFormula I P)) :
    conjList l = match l with | [] => top | φ :: t => φ.and (conjList t) := by
  cases l <;> rfl

/-- The conjunction of the empty list is $\top$. -/
@[simp, grind =] theorem conjList_nil : (conjList ([] : List (PolymodalFormula I P))) = top := rfl

/-- List conjunction on a cons list. -/
@[simp, grind =] theorem conjList_cons (φ : PolymodalFormula I P)
    (l : List (PolymodalFormula I P)) :
    conjList (φ :: l) = φ.and (conjList l) := rfl

/-- Finite list disjunction, with empty disjunction equal to $\bot$. -/
def disjList : List (PolymodalFormula I P) → PolymodalFormula I P
  | [] => .bot
  | φ :: l => φ.or (disjList l)

/-- Definitional expansion of `PolymodalFormula.disjList`. -/
lemma disjList_def (l : List (PolymodalFormula I P)) :
    disjList l = match l with | [] => .bot | φ :: t => φ.or (disjList t) := by
  cases l <;> rfl

/-- The disjunction of the empty list is $\bot$. -/
@[simp, grind =] theorem disjList_nil :
    (disjList ([] : List (PolymodalFormula I P))) = .bot := rfl

/-- List disjunction on a cons list. -/
@[simp, grind =] theorem disjList_cons (φ : PolymodalFormula I P)
    (l : List (PolymodalFormula I P)) :
    disjList (φ :: l) = φ.or (disjList l) := rfl

/-- Simultaneous substitution of propositional variables along `σ : P → PolymodalFormula I Q`. -/
def subst (σ : P → PolymodalFormula I Q) : PolymodalFormula I P → PolymodalFormula I Q
  | .var p => σ p
  | .bot => .bot
  | .imp φ ψ => (φ.subst σ).imp (ψ.subst σ)
  | .box i φ => .box i (φ.subst σ)

/-- Definitional expansion of `PolymodalFormula.subst`. -/
lemma subst_def (σ : P → PolymodalFormula I Q) (φ : PolymodalFormula I P) :
    φ.subst σ = match φ with
      | .var p => σ p
      | .bot => .bot
      | .imp ψ χ => (ψ.subst σ).imp (χ.subst σ)
      | .box i ψ => .box i (ψ.subst σ) := by
  cases φ <;> rfl

/-- Substitution on a propositional variable returns `σ p`. -/
@[simp, grind =] theorem subst_var (σ : P → PolymodalFormula I Q) (p : P) :
    (var p).subst σ = σ p := rfl

/-- Substitution fixes $\bot$. -/
@[simp, grind =] theorem subst_bot (σ : P → PolymodalFormula I Q) :
    (.bot : PolymodalFormula I P).subst σ = .bot := rfl

/-- Substitution distributes over implication. -/
@[simp, grind =] theorem subst_imp (σ : P → PolymodalFormula I Q) (φ ψ : PolymodalFormula I P) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

/-- Substitution commutes with indexed box modalities. -/
@[simp, grind =] theorem subst_box (σ : P → PolymodalFormula I Q) (i : I)
    (φ : PolymodalFormula I P) : (box i φ).subst σ = box i (φ.subst σ) := rfl

/-- Substitution commutes with negation. -/
@[simp, grind =] theorem subst_neg (σ : P → PolymodalFormula I Q) (φ : PolymodalFormula I P) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl

/-- Substitution fixes $\top$. -/
@[simp, grind =] theorem subst_top (σ : P → PolymodalFormula I Q) :
    (top : PolymodalFormula I P).subst σ = top := rfl

/-- Substitution distributes over disjunction. -/
@[simp, grind =] theorem subst_or (σ : P → PolymodalFormula I Q) (φ ψ : PolymodalFormula I P) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := rfl

/-- Substitution distributes over conjunction. -/
@[simp, grind =] theorem subst_and (σ : P → PolymodalFormula I Q) (φ ψ : PolymodalFormula I P) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := rfl

/-- Substitution distributes over biconditional. -/
@[simp, grind =] theorem subst_iff (σ : P → PolymodalFormula I Q) (φ ψ : PolymodalFormula I P) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

/-- Substitution commutes with indexed diamond modalities. -/
@[simp, grind =] theorem subst_diamond (σ : P → PolymodalFormula I Q) (i : I)
    (φ : PolymodalFormula I P) : (diamond i φ).subst σ = diamond i (φ.subst σ) := rfl

/-- Substitution commutes with reflexive box modalities. -/
@[simp, grind =] theorem subst_boxdot (σ : P → PolymodalFormula I Q) (i : I)
    (φ : PolymodalFormula I P) : (boxdot i φ).subst σ = boxdot i (φ.subst σ) := rfl

/-- Substitution distributes over finite list conjunctions. -/
@[simp, grind =] theorem subst_conjList (σ : P → PolymodalFormula I Q)
    (l : List (PolymodalFormula I P)) :
    (conjList l).subst σ = conjList (l.map (subst σ)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [ih]

/-- Substitution distributes over finite list disjunctions. -/
@[simp, grind =] theorem subst_disjList (σ : P → PolymodalFormula I Q)
    (l : List (PolymodalFormula I P)) :
    (disjList l).subst σ = disjList (l.map (subst σ)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [ih]

/-- Substituting each variable by itself is the identity. -/
@[simp, grind =] theorem subst_var_id (φ : PolymodalFormula I P) : φ.subst var = φ := by
  induction φ with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]

/-- Composition law for simultaneous substitutions. -/
@[simp, grind =] theorem subst_comp (τ : Q → PolymodalFormula I R) (σ : P → PolymodalFormula I Q)
    (φ : PolymodalFormula I P) :
    (φ.subst σ).subst τ = φ.subst (fun p ↦ (σ p).subst τ) := by
  induction φ with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]

/-! ### Classical Propositional Calculus and Lindenbaum Completeness -/

/-- Hilbert-style classical propositional derivability $\Gamma \vdash_{\mathrm{CL}} \varphi$
on polymodal formulas, treating modal subformulas as propositional atoms. -/
inductive DerivesCL (Γ : Set (PolymodalFormula I P)) : PolymodalFormula I P → Prop
  /-- Hypothesis rule: any $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | hyp {φ : PolymodalFormula I P} (h : φ ∈ Γ) : DerivesCL Γ φ
  /-- Combinator axiom schema $\mathrm{K}$: $\varphi \to (\psi \to \varphi)$. -/
  | axK (φ ψ : PolymodalFormula I P) : DerivesCL Γ (φ.imp (ψ.imp φ))
  /-- Combinator axiom schema $\mathrm{S}$:
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | axS (φ ψ χ : PolymodalFormula I P) :
      DerivesCL Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Double-negation elimination $\mathrm{DNE}$: $\neg \neg \varphi \to \varphi$. -/
  | axDNE (φ : PolymodalFormula I P) : DerivesCL Γ (φ.neg.neg.imp φ)
  /-- Modus ponens: from $\varphi \to \psi$ and $\varphi$, infer $\psi$. -/
  | mp {φ ψ : PolymodalFormula I P} : DerivesCL Γ (φ.imp ψ) → DerivesCL Γ φ → DerivesCL Γ ψ

/-- A polymodal formula is a classical propositional tautology if it is derivable from $\emptyset$
in `DerivesCL`. -/
def IsTautology (φ : PolymodalFormula I P) : Prop := DerivesCL ∅ φ

/-- Definitional expansion of `PolymodalFormula.IsTautology`. -/
lemma isTautology_def (φ : PolymodalFormula I P) : IsTautology φ = DerivesCL ∅ φ := rfl

/-- Characterization of `PolymodalFormula.IsTautology`. -/
@[simp, grind =] theorem isTautology_iff {φ : PolymodalFormula I P} :
    IsTautology φ ↔ DerivesCL ∅ φ := Iff.rfl

/-- Boolean propositional evaluation treating propositional variables via `vVar` and boxed
formulas `box i φ` as independent propositional atoms via `vBox`. -/
def propEval (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool) :
    PolymodalFormula I P → Bool
  | .var p => vVar p
  | .bot => false
  | .imp φ ψ => !φ.propEval vVar vBox || ψ.propEval vVar vBox
  | .box i φ => vBox i φ

/-- Definitional expansion of `PolymodalFormula.propEval`. -/
lemma propEval_def (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (φ : PolymodalFormula I P) :
    φ.propEval vVar vBox = match φ with
      | .var p => vVar p
      | .bot => false
      | .imp ψ χ => !ψ.propEval vVar vBox || χ.propEval vVar vBox
      | .box i ψ => vBox i ψ := by
  cases φ <;> rfl

/-- Propositional evaluation of a variable `var p` returns `vVar p`. -/
@[simp, grind =] theorem propEval_var (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (p : P) : (var p).propEval vVar vBox = vVar p := rfl

/-- Propositional evaluation of $\bot$ is `false`. -/
@[simp, grind =] theorem propEval_bot (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool) :
    (.bot : PolymodalFormula I P).propEval vVar vBox = false := rfl

/-- Propositional evaluation of an implication $\varphi \to \psi$. -/
@[simp, grind =] theorem propEval_imp (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (φ ψ : PolymodalFormula I P) :
    (φ.imp ψ).propEval vVar vBox = (!φ.propEval vVar vBox || ψ.propEval vVar vBox) := rfl

/-- Propositional evaluation of a boxed formula $[i]\varphi$ returns `vBox i φ`. -/
@[simp, grind =] theorem propEval_box (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (i : I) (φ : PolymodalFormula I P) : (box i φ).propEval vVar vBox = vBox i φ := rfl

/-- Propositional evaluation of negation $\neg \varphi$. -/
@[simp, grind =] theorem propEval_neg (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (φ : PolymodalFormula I P) : φ.neg.propEval vVar vBox = !φ.propEval vVar vBox := by
  simp [neg_def]

/-- Propositional evaluation of $\top$ is `true`. -/
@[simp, grind =] theorem propEval_top (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool) :
    (top : PolymodalFormula I P).propEval vVar vBox = true := rfl

/-- Propositional evaluation of disjunction $\varphi \lor \psi$. -/
@[simp, grind =] theorem propEval_or (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (φ ψ : PolymodalFormula I P) :
    (φ.or ψ).propEval vVar vBox = (φ.propEval vVar vBox || ψ.propEval vVar vBox) := by
  simp [or_def]

/-- Propositional evaluation of conjunction $\varphi \land \psi$. -/
@[simp, grind =] theorem propEval_and (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (φ ψ : PolymodalFormula I P) :
    (φ.and ψ).propEval vVar vBox = (φ.propEval vVar vBox && ψ.propEval vVar vBox) := by
  simp [and_def, Bool.not_or]

/-- Propositional evaluation of biconditional $\varphi \leftrightarrow \psi$. -/
@[simp, grind =] theorem propEval_iff (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (φ ψ : PolymodalFormula I P) :
    (φ.iff ψ).propEval vVar vBox = (φ.propEval vVar vBox == ψ.propEval vVar vBox) := by
  rw [iff_def, propEval_and, propEval_imp, propEval_imp]
  cases φ.propEval vVar vBox <;> cases ψ.propEval vVar vBox <;> rfl

/-- Propositional evaluation of diamond $\langle i \rangle \varphi$. -/
@[simp, grind =] theorem propEval_diamond (vVar : P → Bool)
    (vBox : I → PolymodalFormula I P → Bool) (i : I) (φ : PolymodalFormula I P) :
    (diamond i φ).propEval vVar vBox = !vBox i φ.neg := by
  simp [diamond_def]

/-- Propositional evaluation of reflexive box $\boxdot_i \varphi$. -/
@[simp, grind =] theorem propEval_boxdot (vVar : P → Bool)
    (vBox : I → PolymodalFormula I P → Bool) (i : I) (φ : PolymodalFormula I P) :
    (boxdot i φ).propEval vVar vBox = (φ.propEval vVar vBox && vBox i φ) := by
  simp [boxdot_def]

/-- Propositional evaluation of a list conjunction is `true` iff every element evaluates to
`true`. -/
@[simp, grind =] theorem propEval_conjList_eq_true_iff (vVar : P → Bool)
    (vBox : I → PolymodalFormula I P → Bool) (l : List (PolymodalFormula I P)) :
    (conjList l).propEval vVar vBox = true ↔ ∀ φ ∈ l, φ.propEval vVar vBox = true := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Propositional evaluation of a list disjunction is `true` iff some element evaluates to
`true`. -/
@[simp, grind =] theorem propEval_disjList_eq_true_iff (vVar : P → Bool)
    (vBox : I → PolymodalFormula I P → Bool) (l : List (PolymodalFormula I P)) :
    (disjList l).propEval vVar vBox = true ↔ ∃ φ ∈ l, φ.propEval vVar vBox = true := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Truth condition for implication under `propEval`. -/
theorem propEval_imp_eq_true_iff (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (φ ψ : PolymodalFormula I P) :
    (φ.imp ψ).propEval vVar vBox = true ↔
      (φ.propEval vVar vBox = true → ψ.propEval vVar vBox = true) := by
  rw [propEval_imp]; cases φ.propEval vVar vBox <;> cases ψ.propEval vVar vBox <;> simp

/-- Identity theorem $\Gamma \vdash_{\mathrm{CL}} \varphi \to \varphi$. -/
theorem DerivesCL.id (Γ : Set (PolymodalFormula I P)) (φ : PolymodalFormula I P) :
    DerivesCL Γ (φ.imp φ) :=
  .mp (.mp (.axS φ (φ.imp φ) φ) (.axK φ (φ.imp φ))) (.axK φ φ)

/-- Monotonicity of classical propositional derivability under theory inclusion. -/
theorem DerivesCL.mono {Γ₁ Γ₂ : Set (PolymodalFormula I P)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : PolymodalFormula I P} (h : DerivesCL Γ₁ φ) : DerivesCL Γ₂ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h)
  | axK φ ψ => exact .axK φ ψ
  | axS φ ψ χ => exact .axS φ ψ χ
  | axDNE φ => exact .axDNE φ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem (forward direction): `insert φ Γ ⊢ ψ` implies `Γ ⊢ φ → ψ`. -/
theorem DerivesCL.deduction {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h : DerivesCL (insert φ Γ) ψ) : DerivesCL Γ (φ.imp ψ) := by
  induction h with
  | @hyp χ hχ =>
    rcases Set.mem_insert_iff.mp hχ with rfl | hΓ
    · exact DerivesCL.id Γ χ
    · exact .mp (.axK χ φ) (.hyp hΓ)
  | axK α β => exact .mp (.axK _ φ) (.axK α β)
  | axS α β γ => exact .mp (.axK _ φ) (.axS α β γ)
  | axDNE α => exact .mp (.axK _ φ) (.axDNE α)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axS φ _ _) ih₁) ih₂

/-- Deduction theorem (converse direction): `Γ ⊢ φ → ψ` implies `insert φ Γ ⊢ ψ`. -/
theorem DerivesCL.undeduction {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h : DerivesCL Γ (φ.imp ψ)) : DerivesCL (insert φ Γ) ψ :=
  .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))

/-- Deduction theorem for classical propositional calculus on polymodal formulas. -/
theorem derivesCL_imp_iff (Γ : Set (PolymodalFormula I P)) (φ ψ : PolymodalFormula I P) :
    DerivesCL Γ (φ.imp ψ) ↔ DerivesCL (insert φ Γ) ψ :=
  ⟨DerivesCL.undeduction, DerivesCL.deduction⟩

/-- Ex falso quodlibet: $\Gamma \vdash_{\mathrm{CL}} \bot \to \varphi$. -/
theorem DerivesCL.efq (Γ : Set (PolymodalFormula I P)) (φ : PolymodalFormula I P) :
    DerivesCL Γ (PolymodalFormula.bot.imp φ) :=
  DerivesCL.deduction (.mp (.axDNE φ) (.mp (.axK .bot φ.neg) (.hyp (Set.mem_insert .bot Γ))))

/-- Substitution invariance of classical propositional derivability. -/
theorem DerivesCL.subst {Γ : Set (PolymodalFormula I P)} {φ : PolymodalFormula I P}
    (σ : P → PolymodalFormula I Q) (h : DerivesCL Γ φ) :
    DerivesCL (PolymodalFormula.subst σ '' Γ) (φ.subst σ) := by
  induction h with
  | hyp h => exact .hyp ⟨_, h, rfl⟩
  | axK α β => exact .axK (α.subst σ) (β.subst σ)
  | axS α β γ => exact .axS (α.subst σ) (β.subst σ) (γ.subst σ)
  | axDNE α => exact .axDNE (α.subst σ)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Substitution preserves classical propositional tautologies. -/
theorem IsTautology.subst {φ : PolymodalFormula I P} (σ : P → PolymodalFormula I Q)
    (h : IsTautology φ) : IsTautology (φ.subst σ) := by
  simpa [isTautology_iff] using DerivesCL.subst σ h

/-- Soundness of classical propositional derivability with respect to `propEval`. -/
theorem DerivesCL.sound {Γ : Set (PolymodalFormula I P)} {φ : PolymodalFormula I P}
    (h : DerivesCL Γ φ) (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool)
    (hΓ : ∀ ψ ∈ Γ, ψ.propEval vVar vBox = true) : φ.propEval vVar vBox = true := by
  induction h with
  | hyp h => exact hΓ _ h
  | axK α β =>
    simp only [propEval_imp]; cases α.propEval vVar vBox <;> cases β.propEval vVar vBox <;> rfl
  | axS α β γ =>
    simp only [propEval_imp]
    cases α.propEval vVar vBox <;> cases β.propEval vVar vBox <;>
      cases γ.propEval vVar vBox <;> rfl
  | axDNE α => simp only [propEval_imp, propEval_neg]; cases α.propEval vVar vBox <;> rfl
  | mp _ _ ih₁ ih₂ => exact (propEval_imp_eq_true_iff vVar vBox _ _).mp ih₁ ih₂

/-- Finite compactness of `DerivesCL` in terms of finite subsets of `Γ`. -/
theorem derivesCL_iff_exists_finset {Γ : Set (PolymodalFormula I P)} {φ : PolymodalFormula I P} :
    DerivesCL Γ φ ↔ ∃ s : Finset (PolymodalFormula I P),
      (s : Set (PolymodalFormula I P)) ⊆ Γ ∧ DerivesCL (s : Set (PolymodalFormula I P)) φ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hs, h⟩ ↦ h.mono hs⟩
  classical
  induction h with
  | @hyp ψ hψ => exact ⟨{ψ}, by simpa using hψ, .hyp (by simp)⟩
  | axK α β => exact ⟨∅, by simp, .axK α β⟩
  | axS α β γ => exact ⟨∅, by simp, .axS α β γ⟩
  | axDNE α => exact ⟨∅, by simp, .axDNE α⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, hd₁⟩; rcases ih₂ with ⟨s₂, hs₂, hd₂⟩
    exact ⟨s₁ ∪ s₂, by simpa [Finset.coe_union] using Set.union_subset hs₁ hs₂,
      .mp (hd₁.mono (by simp [Finset.coe_union])) (hd₂.mono (by simp [Finset.coe_union]))⟩

/-- Syntactic consistency in classical propositional calculus ($\Gamma \nvdash_{\mathrm{CL}}
\bot$). -/
def IsConsistentCL (Γ : Set (PolymodalFormula I P)) : Prop := ¬ DerivesCL Γ .bot

/-- Definitional expansion of `PolymodalFormula.IsConsistentCL`. -/
lemma isConsistentCL_def (Γ : Set (PolymodalFormula I P)) :
    IsConsistentCL Γ = ¬ DerivesCL Γ .bot := rfl

/-- Characterization of `PolymodalFormula.IsConsistentCL`. -/
@[simp, grind =] theorem isConsistentCL_iff {Γ : Set (PolymodalFormula I P)} :
    IsConsistentCL Γ ↔ ¬ DerivesCL Γ .bot := Iff.rfl

/-- A set of polymodal formulas `M` is classically maximal consistent if it is consistent and
contains every formula whose insertion preserves consistency. -/
def IsMaximalConsistentCL (M : Set (PolymodalFormula I P)) : Prop :=
  IsConsistentCL M ∧ ∀ φ : PolymodalFormula I P, IsConsistentCL (insert φ M) → φ ∈ M

/-- Definitional expansion of `PolymodalFormula.IsMaximalConsistentCL`. -/
lemma isMaximalConsistentCL_def (M : Set (PolymodalFormula I P)) :
    IsMaximalConsistentCL M =
      (IsConsistentCL M ∧ ∀ φ : PolymodalFormula I P, IsConsistentCL (insert φ M) → φ ∈ M) := rfl

/-- Characterization of `PolymodalFormula.IsMaximalConsistentCL`. -/
@[simp, grind =] theorem isMaximalConsistentCL_iff {M : Set (PolymodalFormula I P)} :
    IsMaximalConsistentCL M ↔
      IsConsistentCL M ∧ ∀ φ : PolymodalFormula I P, IsConsistentCL (insert φ M) → φ ∈ M :=
  Iff.rfl

private lemma exists_mem_chain_of_finset_subset_sUnion {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (s : Finset α) (hs : (s : Set α) ⊆ ⋃₀ c) :
    ∃ U ∈ c, (s : Set α) ⊆ U := by
  classical
  induction s using Finset.induction with
  | empty => rcases hne with ⟨U, hU⟩; exact ⟨U, hU, by simp⟩
  | @insert a s _ ih =>
    rcases hs (Finset.mem_coe.mpr (Finset.mem_insert_self a s)) with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))) with
      ⟨U₂, hU₂, hsU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    refine ⟨W, hW, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hU₁W haU₁
    · exact hU₂W (hsU₂ hxs)

/-- Lindenbaum's Extension Lemma: every classically consistent set `Γ` extends to a classically
maximal consistent superset `M ⊇ Γ`. -/
theorem exists_isMaximalConsistentCL_superset {Γ : Set (PolymodalFormula I P)}
    (hcons : IsConsistentCL Γ) :
    ∃ M : Set (PolymodalFormula I P), Γ ⊆ M ∧ IsMaximalConsistentCL M := by
  let S : Set (Set (PolymodalFormula I P)) := {Δ | Γ ⊆ Δ ∧ IsConsistentCL Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hbot
      rcases derivesCL_iff_exists_finset.mp hbot with ⟨s, hs, hds⟩
      rcases exists_mem_chain_of_finset_subset_sUnion hch hne s hs with ⟨U, hU, hsU⟩
      exact (hc hU).2 (hds.mono hsU)
  rcases zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hcons⟩ with ⟨M, hΓM, hmax⟩
  exact ⟨M, hΓM, hmax.prop.2, fun φ hφ ↦
    hmax.le_of_ge ⟨hmax.prop.1.trans (Set.subset_insert φ M), hφ⟩
      (Set.subset_insert φ M) (Set.mem_insert φ M)⟩

/-- Every classically maximal consistent set `M` is closed under `DerivesCL`. -/
theorem IsMaximalConsistentCL.mem_of_derivesCL {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) {φ : PolymodalFormula I P} (h : DerivesCL M φ) : φ ∈ M :=
  hM.2 φ fun hbot ↦ hM.1 (.mp ((derivesCL_imp_iff M φ .bot).mpr hbot) h)

/-- Falsum never belongs to a classically maximal consistent set. -/
theorem IsMaximalConsistentCL.bot_not_mem {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) : PolymodalFormula.bot ∉ M :=
  fun hbot ↦ hM.1 (.hyp hbot)

/-- Every classical propositional tautology belongs to every maximal consistent set. -/
theorem IsMaximalConsistentCL.mem_of_tautology {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) {φ : PolymodalFormula I P} (h : IsTautology φ) : φ ∈ M :=
  hM.mem_of_derivesCL (h.mono (Set.empty_subset M))

/-- Negation membership in a classically maximal consistent set: `φ.neg ∈ M ↔ φ ∉ M`. -/
theorem IsMaximalConsistentCL.neg_mem_iff {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) (φ : PolymodalFormula I P) : φ.neg ∈ M ↔ φ ∉ M := by
  refine ⟨fun hneg hφ ↦ hM.1 (.mp (.hyp hneg) (.hyp hφ)), fun hnot ↦ hM.mem_of_derivesCL ?_⟩
  have hinc : ¬ IsConsistentCL (insert φ M) := fun hcons ↦ hnot (hM.2 φ hcons)
  rw [isConsistentCL_iff, Classical.not_not] at hinc
  exact (derivesCL_imp_iff M φ .bot).mpr hinc

/-- Implication membership in a classically maximal consistent set:
`φ.imp ψ ∈ M ↔ (φ ∈ M → ψ ∈ M)`. -/
theorem IsMaximalConsistentCL.imp_mem_iff {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) (φ ψ : PolymodalFormula I P) :
    (φ.imp ψ) ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  refine ⟨fun himp hφ ↦ hM.mem_of_derivesCL (.mp (.hyp himp) (.hyp hφ)), fun h ↦ ?_⟩
  by_cases hφ : φ ∈ M
  · exact hM.mem_of_derivesCL (.mp (.axK ψ φ) (.hyp (h hφ)))
  · have hneg : φ.neg ∈ M := (hM.neg_mem_iff φ).mpr hφ
    have hbot : DerivesCL (insert φ M) .bot :=
      .mp (.hyp (Set.mem_insert_of_mem φ hneg)) (.hyp (Set.mem_insert φ M))
    exact hM.mem_of_derivesCL ((DerivesCL.mp (.efq (insert φ M) ψ) hbot).deduction)

/-- Conjunction membership in a classically maximal consistent set:
`φ.and ψ ∈ M ↔ φ ∈ M ∧ ψ ∈ M`. -/
theorem IsMaximalConsistentCL.and_mem_iff {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) (φ ψ : PolymodalFormula I P) :
    (φ.and ψ) ∈ M ↔ φ ∈ M ∧ ψ ∈ M := by
  rw [and_def, hM.neg_mem_iff, hM.imp_mem_iff, hM.neg_mem_iff]
  tauto

/-- Disjunction membership in a classically maximal consistent set:
`φ.or ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M`. -/
theorem IsMaximalConsistentCL.or_mem_iff {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) (φ ψ : PolymodalFormula I P) :
    (φ.or ψ) ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
  rw [or_def, hM.imp_mem_iff, hM.neg_mem_iff]
  tauto

/-- Biconditional membership in a classically maximal consistent set:
`φ.iff ψ ∈ M ↔ (φ ∈ M ↔ ψ ∈ M)`. -/
theorem IsMaximalConsistentCL.iff_mem_iff {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) (φ ψ : PolymodalFormula I P) :
    (φ.iff ψ) ∈ M ↔ (φ ∈ M ↔ ψ ∈ M) := by
  rw [iff_def, hM.and_mem_iff, hM.imp_mem_iff, hM.imp_mem_iff]
  tauto

/-- Verum belongs to every classically maximal consistent set. -/
theorem IsMaximalConsistentCL.top_mem {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) : PolymodalFormula.top ∈ M :=
  (hM.neg_mem_iff .bot).mpr hM.bot_not_mem

private theorem propEval_canonical_iff_mem {M : Set (PolymodalFormula I P)}
    (hM : IsMaximalConsistentCL M) (φ : PolymodalFormula I P) :
    φ.propEval (fun p ↦ @decide (var p ∈ M) (Classical.propDecidable _))
      (fun i ψ ↦ @decide (box i ψ ∈ M) (Classical.propDecidable _)) = true ↔ φ ∈ M := by
  induction φ with
  | var p => exact @decide_eq_true_iff (var p ∈ M) (Classical.propDecidable _)
  | bot => simp [hM.bot_not_mem]
  | imp α β ihα ihβ => rw [propEval_imp_eq_true_iff, ihα, ihβ, hM.imp_mem_iff]
  | box i α => exact @decide_eq_true_iff (box i α ∈ M) (Classical.propDecidable _)

/-- Strong soundness and completeness of `DerivesCL` with respect to propositional valuations
`propEval`. -/
theorem derivesCL_iff_propEval {Γ : Set (PolymodalFormula I P)} {φ : PolymodalFormula I P} :
    DerivesCL Γ φ ↔
      ∀ (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool),
        (∀ ψ ∈ Γ, ψ.propEval vVar vBox = true) → φ.propEval vVar vBox = true := by
  refine ⟨fun h ↦ h.sound, fun hent ↦ ?_⟩
  by_contra hnot
  have hcons : IsConsistentCL (insert φ.neg Γ) := fun hbot ↦
    hnot (.mp (.axDNE φ) ((derivesCL_imp_iff Γ φ.neg .bot).mpr hbot))
  rcases exists_isMaximalConsistentCL_superset hcons with ⟨M, hsub, hM⟩
  let vVar : P → Bool := fun p ↦ @decide (var p ∈ M) (Classical.propDecidable _)
  let vBox : I → PolymodalFormula I P → Bool :=
    fun i ψ ↦ @decide (box i ψ ∈ M) (Classical.propDecidable _)
  have hφ : φ.propEval vVar vBox = true :=
    hent vVar vBox fun ψ hψ ↦
      (propEval_canonical_iff_mem hM ψ).mpr (hsub (Set.mem_insert_of_mem _ hψ))
  have hneg : φ.neg.propEval vVar vBox = true :=
    (propEval_canonical_iff_mem hM φ.neg).mpr (hsub (Set.mem_insert _ _))
  rw [propEval_neg, hφ] at hneg
  exact Bool.noConfusion hneg

/-- Soundness and completeness for classical tautologies on polymodal formulas. -/
theorem isTautology_iff_forall_propEval {φ : PolymodalFormula I P} :
    IsTautology φ ↔
      ∀ (vVar : P → Bool) (vBox : I → PolymodalFormula I P → Bool),
        φ.propEval vVar vBox = true := by
  simp [isTautology_iff, derivesCL_iff_propEval]

/-! ### Standard Classical Derived Rules and List-Conjunction Compactness -/

/-- Classical modus tollens / contraposition: from `Γ ⊢ φ → ψ`, derive `Γ ⊢ ¬ψ → ¬φ`. -/
theorem DerivesCL.contrapose {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h : DerivesCL Γ (φ.imp ψ)) : DerivesCL Γ (ψ.neg.imp φ.neg) := by
  rw [derivesCL_iff_propEval] at h ⊢
  intro vVar vBox hΓ
  have h1 := h vVar vBox hΓ
  simp only [propEval_imp, propEval_neg] at h1 ⊢
  revert h1
  cases φ.propEval vVar vBox <;> cases ψ.propEval vVar vBox <;> simp

/-- Transitivity of implication in `DerivesCL`. -/
theorem DerivesCL.imp_trans {Γ : Set (PolymodalFormula I P)} {φ ψ χ : PolymodalFormula I P}
    (h₁ : DerivesCL Γ (φ.imp ψ)) (h₂ : DerivesCL Γ (ψ.imp χ)) : DerivesCL Γ (φ.imp χ) := by
  rw [derivesCL_iff_propEval] at h₁ h₂ ⊢
  intro vVar vBox hΓ
  have h1 := (propEval_imp_eq_true_iff vVar vBox _ _).mp (h₁ vVar vBox hΓ)
  have h2 := (propEval_imp_eq_true_iff vVar vBox _ _).mp (h₂ vVar vBox hΓ)
  exact (propEval_imp_eq_true_iff vVar vBox _ _).mpr fun hφ ↦ h2 (h1 hφ)

/-- Conjunction introduction in `DerivesCL`. -/
theorem DerivesCL.and_intro {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h₁ : DerivesCL Γ φ) (h₂ : DerivesCL Γ ψ) : DerivesCL Γ (φ.and ψ) := by
  rw [derivesCL_iff_propEval] at h₁ h₂ ⊢
  intro vVar vBox hΓ
  simp [h₁ vVar vBox hΓ, h₂ vVar vBox hΓ]

/-- Left conjunction elimination in `DerivesCL`. -/
theorem DerivesCL.and_elim_left {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h : DerivesCL Γ (φ.and ψ)) : DerivesCL Γ φ := by
  rw [derivesCL_iff_propEval] at h ⊢
  intro vVar vBox hΓ
  have h1 := h vVar vBox hΓ
  simp only [propEval_and, Bool.and_eq_true] at h1
  exact h1.1

/-- Right conjunction elimination in `DerivesCL`. -/
theorem DerivesCL.and_elim_right {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h : DerivesCL Γ (φ.and ψ)) : DerivesCL Γ ψ := by
  rw [derivesCL_iff_propEval] at h ⊢
  intro vVar vBox hΓ
  have h1 := h vVar vBox hΓ
  simp only [propEval_and, Bool.and_eq_true] at h1
  exact h1.2

/-- Left disjunction introduction in `DerivesCL`. -/
theorem DerivesCL.or_intro_left {Γ : Set (PolymodalFormula I P)} {φ : PolymodalFormula I P}
    (ψ : PolymodalFormula I P) (h : DerivesCL Γ φ) : DerivesCL Γ (φ.or ψ) := by
  rw [derivesCL_iff_propEval] at h ⊢
  intro vVar vBox hΓ; simp [h vVar vBox hΓ]

/-- Right disjunction introduction in `DerivesCL`. -/
theorem DerivesCL.or_intro_right {Γ : Set (PolymodalFormula I P)} (φ : PolymodalFormula I P)
    {ψ : PolymodalFormula I P} (h : DerivesCL Γ ψ) : DerivesCL Γ (φ.or ψ) := by
  rw [derivesCL_iff_propEval] at h ⊢
  intro vVar vBox hΓ; simp [h vVar vBox hΓ]

/-- Disjunction elimination in `DerivesCL`. -/
theorem DerivesCL.or_elim {Γ : Set (PolymodalFormula I P)} {φ ψ χ : PolymodalFormula I P}
    (h : DerivesCL Γ (φ.or ψ)) (h₁ : DerivesCL Γ (φ.imp χ)) (h₂ : DerivesCL Γ (ψ.imp χ)) :
    DerivesCL Γ χ := by
  rw [derivesCL_iff_propEval] at h h₁ h₂ ⊢
  intro vVar vBox hΓ
  have hor := h vVar vBox hΓ
  simp only [propEval_or, Bool.or_eq_true] at hor
  rcases hor with hφ | hψ
  · exact (propEval_imp_eq_true_iff vVar vBox _ _).mp (h₁ vVar vBox hΓ) hφ
  · exact (propEval_imp_eq_true_iff vVar vBox _ _).mp (h₂ vVar vBox hΓ) hψ

/-- Biconditional introduction in `DerivesCL`. -/
theorem DerivesCL.iff_intro {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h₁ : DerivesCL Γ (φ.imp ψ)) (h₂ : DerivesCL Γ (ψ.imp φ)) : DerivesCL Γ (φ.iff ψ) :=
  h₁.and_intro h₂

/-- Forward direction of a derived biconditional in `DerivesCL`. -/
theorem DerivesCL.iff_mp {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h : DerivesCL Γ (φ.iff ψ)) : DerivesCL Γ (φ.imp ψ) :=
  h.and_elim_left

/-- Backward direction of a derived biconditional in `DerivesCL`. -/
theorem DerivesCL.iff_mpr {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (h : DerivesCL Γ (φ.iff ψ)) : DerivesCL Γ (ψ.imp φ) :=
  h.and_elim_right

/-- Proof by contradiction in `DerivesCL`. -/
theorem DerivesCL.by_contradiction {Γ : Set (PolymodalFormula I P)} {φ : PolymodalFormula I P}
    (h : DerivesCL (insert φ.neg Γ) .bot) : DerivesCL Γ φ :=
  .mp (.axDNE φ) ((derivesCL_imp_iff Γ φ.neg .bot).mpr h)

/-- Compactness of `DerivesCL` in terms of list conjunctions: `Γ ⊢ φ` iff some finite list
`l` of formulas in `Γ` satisfies `⊢ (conjList l) → φ`. -/
theorem derivesCL_iff_exists_conjList {Γ : Set (PolymodalFormula I P)}
    {φ : PolymodalFormula I P} :
    DerivesCL Γ φ ↔ ∃ l : List (PolymodalFormula I P),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ IsTautology ((conjList l).imp φ) := by
  constructor
  · intro h
    rcases derivesCL_iff_exists_finset.mp h with ⟨s, hs, hds⟩
    refine ⟨s.toList, fun ψ hψ ↦ hs (Finset.mem_toList.mp hψ), ?_⟩
    rw [isTautology_iff_forall_propEval]
    intro vVar vBox
    rw [propEval_imp_eq_true_iff, propEval_conjList_eq_true_iff]
    intro hconj
    exact hds.sound vVar vBox fun ψ hψ ↦ hconj ψ (Finset.mem_toList.mpr hψ)
  · rintro ⟨l, hl, htaut⟩
    rw [derivesCL_iff_propEval]
    intro vVar vBox hΓ
    have h := isTautology_iff_forall_propEval.mp htaut vVar vBox
    rw [propEval_imp_eq_true_iff, propEval_conjList_eq_true_iff] at h
    exact h fun ψ hψ ↦ hΓ ψ (hl ψ hψ)

/-! ### Japaridze's Polymodal Provability Logic GLP -/

/-- Base axiom schemas of Japaridze's polymodal provability logic $\mathrm{GLP}$ over
$\mathbb{N}$-indexed provability modalities $[n]$. -/
inductive GLPBaseAxiom {P : Type v} : PolymodalFormula ℕ P → Prop
  /-- Every classical propositional tautology. -/
  | taut {φ : PolymodalFormula ℕ P} (h : IsTautology φ) : GLPBaseAxiom φ
  /-- Distribution schema $\mathrm{K}_n$: $[n](\varphi \to \psi) \to ([n]\varphi \to [n]\psi)$. -/
  | axK (n : ℕ) (φ ψ : PolymodalFormula ℕ P) :
      GLPBaseAxiom ((box n (φ.imp ψ)).imp ((box n φ).imp (box n ψ)))
  /-- Transitivity schema $\mathrm{4}_n$: $[n]\varphi \to [n][n]\varphi$. -/
  | ax4 (n : ℕ) (φ : PolymodalFormula ℕ P) :
      GLPBaseAxiom ((box n φ).imp (box n (box n φ)))
  /-- Löb's schema $\mathrm{L}_n$: $[n]([n]\varphi \to \varphi) \to [n]\varphi$. -/
  | axLoeb (n : ℕ) (φ : PolymodalFormula ℕ P) :
      GLPBaseAxiom ((box n ((box n φ).imp φ)).imp (box n φ))
  /-- Monotonicity schema: $[n]\varphi \to [n+1]\varphi$. -/
  | axMono (n : ℕ) (φ : PolymodalFormula ℕ P) :
      GLPBaseAxiom ((box n φ).imp (box (n + 1) φ))
  /-- Negative introspection across modalities: $\neg [n]\varphi \to [n+1]\neg [n]\varphi$. -/
  | axNegIntro (n : ℕ) (φ : PolymodalFormula ℕ P) :
      GLPBaseAxiom ((box n φ).neg.imp (box (n + 1) (box n φ).neg))

/-- Substitution preserves base axioms of $\mathrm{GLP}$. -/
theorem GLPBaseAxiom.subst {φ : PolymodalFormula ℕ P} (σ : P → PolymodalFormula ℕ Q)
    (h : GLPBaseAxiom φ) : GLPBaseAxiom (φ.subst σ) := by
  cases h with
  | taut ht => exact .taut (ht.subst σ)
  | axK n α β => exact .axK n (α.subst σ) (β.subst σ)
  | ax4 n α => exact .ax4 n (α.subst σ)
  | axLoeb n α => exact .axLoeb n (α.subst σ)
  | axMono n α => exact .axMono n (α.subst σ)
  | axNegIntro n α => exact .axNegIntro n (α.subst σ)

/-- Derivability $\Gamma \vdash_{\mathrm{GLP}} \varphi$ from a set of local assumptions $\Gamma$
in Japaridze's polymodal provability logic $\mathrm{GLP}$, axiomatized by base schemas, one-step
$[0]$-necessitation of base schemas, and modus ponens. -/
inductive DerivesGLP {P : Type v} (Γ : Set (PolymodalFormula ℕ P)) : PolymodalFormula ℕ P → Prop
  /-- Local hypothesis rule: any $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | hyp {φ : PolymodalFormula ℕ P} (h : φ ∈ Γ) : DerivesGLP Γ φ
  /-- Any base axiom of $\mathrm{GLP}$ is derivable. -/
  | base {φ : PolymodalFormula ℕ P} (h : GLPBaseAxiom φ) : DerivesGLP Γ φ
  /-- One-step $[0]$-axiomatization of every base axiom of $\mathrm{GLP}$. -/
  | boxZero {φ : PolymodalFormula ℕ P} (h : GLPBaseAxiom φ) : DerivesGLP Γ (box 0 φ)
  /-- Modus ponens: from $\varphi \to \psi$ and $\varphi$, infer $\psi$. -/
  | mp {φ ψ : PolymodalFormula ℕ P} : DerivesGLP Γ (φ.imp ψ) → DerivesGLP Γ φ → DerivesGLP Γ ψ

/-- Classical propositional derivability embeds into $\mathrm{GLP}$-derivability. -/
theorem DerivesGLP.of_derivesCL {Γ : Set (PolymodalFormula ℕ P)} {φ : PolymodalFormula ℕ P}
    (h : DerivesCL Γ φ) : DerivesGLP Γ φ := by
  induction h with
  | hyp h => exact .hyp h
  | axK α β => exact .base (.taut (.axK α β))
  | axS α β γ => exact .base (.taut (.axS α β γ))
  | axDNE α => exact .base (.taut (.axDNE α))
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Monotonicity of `DerivesGLP` under theory inclusion. -/
theorem DerivesGLP.mono {Γ₁ Γ₂ : Set (PolymodalFormula ℕ P)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : PolymodalFormula ℕ P} (h : DerivesGLP Γ₁ φ) : DerivesGLP Γ₂ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h)
  | base h => exact .base h
  | boxZero h => exact .boxZero h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Substitution invariance of `DerivesGLP`. -/
theorem DerivesGLP.subst {Γ : Set (PolymodalFormula ℕ P)} {φ : PolymodalFormula ℕ P}
    (σ : P → PolymodalFormula ℕ Q) (h : DerivesGLP Γ φ) :
    DerivesGLP (PolymodalFormula.subst σ '' Γ) (φ.subst σ) := by
  induction h with
  | hyp h => exact .hyp ⟨_, h, rfl⟩
  | base h => exact .base (h.subst σ)
  | boxZero h => exact .boxZero (h.subst σ)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem (forward direction) for `DerivesGLP`. -/
theorem DerivesGLP.deduction {Γ : Set (PolymodalFormula ℕ P)} {φ ψ : PolymodalFormula ℕ P}
    (h : DerivesGLP (insert φ Γ) ψ) : DerivesGLP Γ (φ.imp ψ) := by
  induction h with
  | @hyp χ hχ =>
    rcases Set.mem_insert_iff.mp hχ with rfl | hΓ
    · exact .base (.taut (DerivesCL.id ∅ χ))
    · exact .mp (.base (.taut (.axK χ φ))) (.hyp hΓ)
  | base h => exact .mp (.base (.taut (.axK _ φ))) (.base h)
  | boxZero h => exact .mp (.base (.taut (.axK _ φ))) (.boxZero h)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.base (.taut (.axS φ _ _))) ih₁) ih₂

/-- Deduction theorem (converse direction) for `DerivesGLP`. -/
theorem DerivesGLP.undeduction {Γ : Set (PolymodalFormula ℕ P)} {φ ψ : PolymodalFormula ℕ P}
    (h : DerivesGLP Γ (φ.imp ψ)) : DerivesGLP (insert φ Γ) ψ :=
  .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))

/-- Deduction theorem for $\mathrm{GLP}$-derivability from local assumptions. -/
theorem derivesGLP_imp_iff (Γ : Set (PolymodalFormula ℕ P)) (φ ψ : PolymodalFormula ℕ P) :
    DerivesGLP Γ (φ.imp ψ) ↔ DerivesGLP (insert φ Γ) ψ :=
  ⟨DerivesGLP.undeduction, DerivesGLP.deduction⟩

/-- Transitivity of implication in `DerivesGLP`. -/
theorem DerivesGLP.imp_trans {Γ : Set (PolymodalFormula ℕ P)} {φ ψ χ : PolymodalFormula ℕ P}
    (h₁ : DerivesGLP Γ (φ.imp ψ)) (h₂ : DerivesGLP Γ (ψ.imp χ)) : DerivesGLP Γ (φ.imp χ) := by
  have htaut : IsTautology ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) := by
    rw [isTautology_iff_forall_propEval]
    intro vVar vBox; simp only [propEval_imp]
    cases φ.propEval vVar vBox <;> cases ψ.propEval vVar vBox <;>
      cases χ.propEval vVar vBox <;> rfl
  exact .mp (.mp (.base (.taut htaut)) h₁) h₂

/-- Characterization of `DerivesGLP Γ` as classical propositional derivability from `Γ`
augmented by all $\mathrm{GLP}$-theorems. -/
theorem derivesGLP_iff_derivesCL_union {Γ : Set (PolymodalFormula ℕ P)}
    {φ : PolymodalFormula ℕ P} :
    DerivesGLP Γ φ ↔ DerivesCL (Γ ∪ {ψ | DerivesGLP ∅ ψ}) φ := by
  constructor
  · intro h
    induction h with
    | hyp h => exact .hyp (Or.inl h)
    | base h => exact .hyp (Or.inr (.base h))
    | boxZero h => exact .hyp (Or.inr (.boxZero h))
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · intro h
    induction h with
    | hyp h =>
      rcases h with hΓ | hglp
      · exact .hyp hΓ
      · exact hglp.mono (Set.empty_subset Γ)
    | axK α β => exact .base (.taut (.axK α β))
    | axS α β γ => exact .base (.taut (.axS α β γ))
    | axDNE α => exact .base (.taut (.axDNE α))
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Finite compactness of `DerivesGLP` in terms of finite subsets of `Γ`. -/
theorem derivesGLP_iff_exists_finset {Γ : Set (PolymodalFormula ℕ P)} {φ : PolymodalFormula ℕ P} :
    DerivesGLP Γ φ ↔ ∃ s : Finset (PolymodalFormula ℕ P),
      (s : Set (PolymodalFormula ℕ P)) ⊆ Γ ∧ DerivesGLP (s : Set (PolymodalFormula ℕ P)) φ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hs, h⟩ ↦ h.mono hs⟩
  classical
  induction h with
  | @hyp ψ hψ => exact ⟨{ψ}, by simpa using hψ, .hyp (by simp)⟩
  | base h => exact ⟨∅, by simp, .base h⟩
  | boxZero h => exact ⟨∅, by simp, .boxZero h⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, hd₁⟩; rcases ih₂ with ⟨s₂, hs₂, hd₂⟩
    exact ⟨s₁ ∪ s₂, by simpa [Finset.coe_union] using Set.union_subset hs₁ hs₂,
      .mp (hd₁.mono (by simp [Finset.coe_union])) (hd₂.mono (by simp [Finset.coe_union]))⟩

private theorem derivesGLP_conjList_imp_iff (l : List (PolymodalFormula ℕ P))
    (φ : PolymodalFormula ℕ P) :
    DerivesGLP ∅ ((conjList l).imp φ) ↔ DerivesGLP {ψ | ψ ∈ l} φ := by
  induction l generalizing φ with
  | nil =>
    have hset : ({ψ : PolymodalFormula ℕ P | ψ ∈ ([] : List _)} : Set _) = ∅ := by
      ext; simp
    rw [conjList_nil, hset]
    have htop : DerivesGLP (∅ : Set (PolymodalFormula ℕ P)) top :=
      .base (.taut (DerivesCL.id ∅ .bot))
    exact ⟨fun h ↦ .mp h htop, fun h ↦ .mp (.base (.taut (.axK φ top))) h⟩
  | cons a l ih =>
    have hset : ({ψ : PolymodalFormula ℕ P | ψ ∈ a :: l} : Set _) =
        insert a {ψ : PolymodalFormula ℕ P | ψ ∈ l} := by
      ext x; simp
    rw [conjList_cons, hset, ← derivesGLP_imp_iff, ← ih (a.imp φ)]
    have h1 : IsTautology (((a.and (conjList l)).imp φ).imp ((conjList l).imp (a.imp φ))) := by
      rw [isTautology_iff_forall_propEval]
      intro vVar vBox; simp only [propEval_imp, propEval_and]
      cases a.propEval vVar vBox <;> cases (conjList l).propEval vVar vBox <;>
        cases φ.propEval vVar vBox <;> rfl
    have h2 : IsTautology (((conjList l).imp (a.imp φ)).imp ((a.and (conjList l)).imp φ)) := by
      rw [isTautology_iff_forall_propEval]
      intro vVar vBox; simp only [propEval_imp, propEval_and]
      cases a.propEval vVar vBox <;> cases (conjList l).propEval vVar vBox <;>
        cases φ.propEval vVar vBox <;> rfl
    exact ⟨fun h ↦ .mp (.base (.taut h1)) h, fun h ↦ .mp (.base (.taut h2)) h⟩

/-- Compactness of `DerivesGLP` in terms of list conjunctions: `Γ ⊢_GLP φ` iff some finite list
`l` of formulas in `Γ` satisfies `⊢_GLP (conjList l) → φ`. -/
theorem derivesGLP_iff_exists_conjList {Γ : Set (PolymodalFormula ℕ P)}
    {φ : PolymodalFormula ℕ P} :
    DerivesGLP Γ φ ↔ ∃ l : List (PolymodalFormula ℕ P),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ DerivesGLP ∅ ((conjList l).imp φ) := by
  constructor
  · intro h
    rcases derivesGLP_iff_exists_finset.mp h with ⟨s, hs, hds⟩
    refine ⟨s.toList, fun ψ hψ ↦ hs (Finset.mem_toList.mp hψ), ?_⟩
    rw [derivesGLP_conjList_imp_iff]
    exact hds.mono fun ψ hψ ↦ Finset.mem_toList.mpr hψ
  · rintro ⟨l, hl, h⟩
    exact ((derivesGLP_conjList_imp_iff l φ).mp h).mono fun ψ hψ ↦ hl ψ hψ

/-- Admissibility of $[0]$-necessitation in $\mathrm{GLP}$: if $\vdash_{\mathrm{GLP}} \varphi$,
then $\vdash_{\mathrm{GLP}} [0]\varphi$. -/
theorem DerivesGLP.necZero {φ : PolymodalFormula ℕ P} (h : DerivesGLP ∅ φ) :
    DerivesGLP ∅ (box 0 φ) := by
  induction h with
  | hyp h => exact False.elim h
  | base h => exact .boxZero h
  | boxZero h => exact .mp (.base (.ax4 0 _)) (.boxZero h)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.base (.axK 0 _ _)) ih₁) ih₂

/-- Monotonicity of provability modalities in $\mathrm{GLP}$: for $m \le n$,
$\Gamma \vdash_{\mathrm{GLP}} [m]\varphi$ implies $\Gamma \vdash_{\mathrm{GLP}} [n]\varphi$. -/
theorem DerivesGLP.box_le {Γ : Set (PolymodalFormula ℕ P)} {φ : PolymodalFormula ℕ P}
    {m n : ℕ} (hle : m ≤ n) (h : DerivesGLP Γ (box m φ)) : DerivesGLP Γ (box n φ) := by
  induction hle with
  | refl => exact h
  | @step k _ ih => exact .mp (.base (.axMono k φ)) ih

/-- Implicational monotonicity across modalities: for $m \le n$,
$\Gamma \vdash_{\mathrm{GLP}} [m]\varphi \to [n]\varphi$. -/
theorem DerivesGLP.box_le_imp (Γ : Set (PolymodalFormula ℕ P)) (φ : PolymodalFormula ℕ P)
    {m n : ℕ} (hle : m ≤ n) : DerivesGLP Γ ((box m φ).imp (box n φ)) :=
  (derivesGLP_imp_iff Γ (box m φ) (box n φ)).mpr
    (DerivesGLP.box_le hle (.hyp (Set.mem_insert _ _)))

/-- Negative introspection across arbitrary strictly higher modalities: for $m < n$,
$\Gamma \vdash_{\mathrm{GLP}} \neg[m]\varphi \to [n]\neg[m]\varphi$. -/
theorem DerivesGLP.neg_box_lt_imp (Γ : Set (PolymodalFormula ℕ P)) (φ : PolymodalFormula ℕ P)
    {m n : ℕ} (hlt : m < n) : DerivesGLP Γ ((box m φ).neg.imp (box n (box m φ).neg)) :=
  DerivesGLP.imp_trans (.base (.axNegIntro m φ)) (DerivesGLP.box_le_imp Γ (box m φ).neg hlt)

/-- Admissibility of $[n]$-necessitation in $\mathrm{GLP}$ for every $n \in \mathbb{N}$:
if $\vdash_{\mathrm{GLP}} \varphi$, then $\vdash_{\mathrm{GLP}} [n]\varphi$. -/
theorem DerivesGLP.nec {φ : PolymodalFormula ℕ P} (n : ℕ) (h : DerivesGLP ∅ φ) :
    DerivesGLP ∅ (box n φ) :=
  h.necZero.box_le (Nat.zero_le n)

/-- Implication monotonicity under $[n]$ in $\mathrm{GLP}$: if $\vdash_{\mathrm{GLP}} \varphi \to
\psi$, then $\vdash_{\mathrm{GLP}} [n]\varphi \to [n]\psi$. -/
theorem DerivesGLP.box_imp {φ ψ : PolymodalFormula ℕ P} (n : ℕ)
    (h : DerivesGLP ∅ (φ.imp ψ)) : DerivesGLP ∅ ((box n φ).imp (box n ψ)) :=
  .mp (.base (.axK n φ ψ)) (h.nec n)

/-- Conjunction distribution into $[n]$ in $\mathrm{GLP}$:
$\vdash_{\mathrm{GLP}} ([n]\varphi \land [n]\psi) \to [n](\varphi \land \psi)$. -/
theorem DerivesGLP.box_and_imp (n : ℕ) (φ ψ : PolymodalFormula ℕ P) :
    DerivesGLP ∅ (((box n φ).and (box n ψ)).imp (box n (φ.and ψ))) := by
  have ht1 : IsTautology (φ.imp (ψ.imp (φ.and ψ))) := by
    rw [isTautology_iff_forall_propEval]
    intro vVar vBox; simp only [propEval_imp, propEval_and]
    cases φ.propEval vVar vBox <;> cases ψ.propEval vVar vBox <;> rfl
  have h1 : DerivesGLP ∅ ((box n φ).imp (box n (ψ.imp (φ.and ψ)))) :=
    DerivesGLP.box_imp n (.base (.taut ht1))
  have h2 : DerivesGLP ∅ ((box n φ).imp ((box n ψ).imp (box n (φ.and ψ)))) :=
    h1.imp_trans (.base (.axK n ψ (φ.and ψ)))
  have ht2 : IsTautology (((box n φ).imp ((box n ψ).imp (box n (φ.and ψ)))).imp
      (((box n φ).and (box n ψ)).imp (box n (φ.and ψ)))) := by
    rw [isTautology_iff_forall_propEval]
    intro vVar vBox; simp only [propEval_imp, propEval_and, propEval_box]
    cases vBox n φ <;> cases vBox n ψ <;> cases vBox n (φ.and ψ) <;> rfl
  exact .mp (.base (.taut ht2)) h2

/-- Finite list-conjunction distribution into $[n]$ in $\mathrm{GLP}$:
$\vdash_{\mathrm{GLP}} \bigwedge_{\varphi \in l} [n]\varphi \to [n]\bigwedge_{\varphi \in l}
\varphi$. -/
theorem DerivesGLP.conjList_box_imp_box_conjList (n : ℕ) (l : List (PolymodalFormula ℕ P)) :
    DerivesGLP ∅ ((conjList (l.map (box n))).imp (box n (conjList l))) := by
  induction l with
  | nil =>
    have htop : DerivesGLP (∅ : Set (PolymodalFormula ℕ P)) (box n top) :=
      (DerivesGLP.base (.taut (DerivesCL.id ∅ .bot))).nec n
    exact .mp (.base (.taut (.axK (box n top) top))) htop
  | cons φ l ih =>
    simp only [List.map_cons, conjList_cons]
    have ht : IsTautology (((conjList (l.map (box n))).imp (box n (conjList l))).imp
        (((box n φ).and (conjList (l.map (box n)))).imp
          ((box n φ).and (box n (conjList l))))) := by
      rw [isTautology_iff_forall_propEval]
      intro vVar vBox; simp only [propEval_imp, propEval_and, propEval_box]
      cases vBox n φ <;> cases (conjList (l.map (box n))).propEval vVar vBox <;>
        cases vBox n (conjList l) <;> rfl
    exact (DerivesGLP.mp (.base (.taut ht)) ih).imp_trans
      (DerivesGLP.box_and_imp n φ (conjList l))

/-- $\mathrm{K}$-distribution for finite list conjunctions: if
$\vdash_{\mathrm{CL}} \bigwedge l \to \psi$, then
$\vdash_{\mathrm{GLP}} \bigwedge_{\varphi \in l} [n]\varphi \to [n]\psi$. -/
theorem DerivesGLP.box_conjList_imp (n : ℕ) {l : List (PolymodalFormula ℕ P)}
    {ψ : PolymodalFormula ℕ P} (h : DerivesCL ∅ ((conjList l).imp ψ)) :
    DerivesGLP ∅ ((conjList (l.map (box n))).imp (box n ψ)) :=
  (DerivesGLP.conjList_box_imp_box_conjList n l).imp_trans
    (DerivesGLP.box_imp n (DerivesGLP.of_derivesCL h))

private theorem glpBaseAxiom_propEval_triv {φ : PolymodalFormula ℕ P} (h : GLPBaseAxiom φ) :
    φ.propEval (fun _ ↦ false) (fun _ _ ↦ true) = true := by
  cases h with
  | taut ht => exact isTautology_iff_forall_propEval.mp ht _ _
  | axK _ _ _ | ax4 _ _ | axLoeb _ _ | axMono _ _ | axNegIntro _ _ => rfl

/-- Syntactic consistency of Japaridze's polymodal provability logic $\mathrm{GLP}$:
$\nvdash_{\mathrm{GLP}} \bot$. -/
theorem not_derivesGLP_bot : ¬ DerivesGLP (∅ : Set (PolymodalFormula ℕ P)) .bot := by
  have hsound : ∀ {φ : PolymodalFormula ℕ P}, DerivesGLP ∅ φ →
      φ.propEval (fun _ ↦ false) (fun _ _ ↦ true) = true := by
    intro φ h
    induction h with
    | hyp h => exact False.elim h
    | base h => exact glpBaseAxiom_propEval_triv h
    | boxZero _ => rfl
    | mp _ _ ih₁ ih₂ => exact (propEval_imp_eq_true_iff _ _ _ _).mp ih₁ ih₂
  intro hbot
  exact Bool.noConfusion (hsound hbot)

/-- Every classically maximal consistent set containing all $\mathrm{GLP}$-theorems is closed
under `DerivesGLP`. -/
theorem IsMaximalConsistentCL.mem_of_derivesGLP {M : Set (PolymodalFormula ℕ P)}
    (hM : IsMaximalConsistentCL M) (hglp : ∀ ψ, DerivesGLP ∅ ψ → ψ ∈ M)
    {φ : PolymodalFormula ℕ P} (h : DerivesGLP M φ) : φ ∈ M := by
  have hcl : DerivesCL (M ∪ {ψ | DerivesGLP ∅ ψ}) φ := derivesGLP_iff_derivesCL_union.mp h
  exact hM.mem_of_derivesCL (hcl.mono (Set.union_subset Set.Subset.rfl fun ψ hψ ↦ hglp ψ hψ))

/-- Every $\mathrm{GLP}$-consistent set `Γ` extends to a classically maximal consistent set
containing `Γ` and all $\mathrm{GLP}$-theorems. -/
theorem exists_glp_mcs_superset {Γ : Set (PolymodalFormula ℕ P)} (hcons : ¬ DerivesGLP Γ .bot) :
    ∃ M : Set (PolymodalFormula ℕ P),
      Γ ⊆ M ∧ (∀ ψ, DerivesGLP ∅ ψ → ψ ∈ M) ∧ IsMaximalConsistentCL M := by
  have hcl : IsConsistentCL (Γ ∪ {ψ | DerivesGLP ∅ ψ}) := fun hbot ↦
    hcons (derivesGLP_iff_derivesCL_union.mpr hbot)
  rcases exists_isMaximalConsistentCL_superset hcl with ⟨M, hsub, hM⟩
  exact ⟨M, Set.subset_union_left.trans hsub, fun ψ hψ ↦ hsub (Or.inr hψ), hM⟩

/-- Existence of a classically maximal consistent set containing all $\mathrm{GLP}$-theorems. -/
theorem exists_glp_mcs :
    ∃ M : Set (PolymodalFormula ℕ P),
      (∀ ψ, DerivesGLP ∅ ψ → ψ ∈ M) ∧ IsMaximalConsistentCL M := by
  rcases exists_glp_mcs_superset (Γ := (∅ : Set (PolymodalFormula ℕ P))) not_derivesGLP_bot
    with ⟨M, _, hglp, hM⟩
  exact ⟨M, hglp, hM⟩

end PolymodalFormula

end ModalLogic
