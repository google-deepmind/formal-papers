module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Multiset.ZeroCons
public import Mathlib.Logic.Relation

import Mathlib.Data.Multiset.AddSub

/-!
# Multiplicative--Additive Classical Linear Logic ($\mathrm{MALL}$)

This module formalizes the syntax and sequent-style natural deduction calculus for propositional
Multiplicative--Additive Classical Linear Logic ($\mathrm{MALL}$):

- `LinearLogic.MALLFormula`: inductive type of $\mathrm{MALL}$ formulas over propositional atoms `α`
  with multiplicative connectives (`tensor`, `lolli`, `parr`, `one`, `bot`) and additive
  connectives (`amp`, `plus`, `top`, `zero`).
- `LinearLogic.MALLFormula.neg`: linear negation $\phi^\bot \coloneqq \phi \multimap \bot$, with
  injectivity `LinearLogic.MALLFormula.neg_inj`.
- `LinearLogic.MALLFormula.degree`, `LinearLogic.MALLFormula.ImmediateSubformula`,
  `LinearLogic.MALLFormula.IsSubformula`, and `LinearLogic.MALLFormula.atomsFinset`: structural
  measures, subformula ordering, and atom sets.
- `LinearLogic.MALLDeriv` and `LinearLogic.MALLProves`: sequent-style natural deduction derivation
  trees (with all 18 constructors corresponding to the 16 inference rules of $\mathrm{MALL}$) and
  the provability relation.
- `LinearLogic.MALLDeriv.HasBotMinorPremises`: predicate requiring every `tensorE`, `plusE`, and
  `zeroE` application in a derivation to have conclusion `.bot`.
- `LinearLogic.MALLDeriv.dne`, `LinearLogic.MALLDeriv.subs`,
  `LinearLogic.MALLDeriv.HasBotMinorPremises.subs`, and `LinearLogic.MALLDeriv.tensorComm`:
  double negation elimination, admissibility of substitution (preserving `HasBotMinorPremises`),
  and canonical example derivations.

## Main declarations

- `LinearLogic.MALLFormula`, `LinearLogic.MALLFormula.neg`, `LinearLogic.MALLFormula.degree`,
  `LinearLogic.MALLFormula.ImmediateSubformula`, `LinearLogic.MALLFormula.IsSubformula`,
  `LinearLogic.MALLFormula.atomsFinset`.
- `LinearLogic.MALLDeriv`, `LinearLogic.MALLProves`,
  `LinearLogic.MALLDeriv.HasBotMinorPremises`.
- `LinearLogic.MALLDeriv.dne`, `LinearLogic.MALLProves.dne`,
  `LinearLogic.MALLDeriv.subs`, `LinearLogic.MALLDeriv.HasBotMinorPremises.subs`,
  `LinearLogic.MALLProves.subs`, `LinearLogic.MALLDeriv.tensorComm`.

## References

* Barroso-Nascimento, V., Piotrovskaya, E., & Pimentel, E. (2025), A Proof-Theoretic Approach to
  the Semantics of Classical Linear Logic, arXiv:2504.08349 (originating CC-BY-4.0 paper
  defining this bespoke MALL natural deduction presentation)
* Girard, J.-Y. (1987), Linear Logic, Theoretical Computer Science 50(1):1-101,
  doi:10.1016/0304-3975(87)90045-4 (classical foundational reference for MALL)
-/

@[expose] public section

namespace LinearLogic

universe u

/-! ### Formulas, negation, degree, and subformulas -/

/-- Formulas of propositional Multiplicative--Additive Classical Linear Logic ($\mathrm{MALL}$)
over a type `α` of propositional atoms. -/
inductive MALLFormula (α : Type u) : Type u
  /-- Propositional atom `p`. -/
  | atom (a : α)
  /-- Multiplicative falsum `\bot`. -/
  | bot
  /-- Multiplicative unit `1`. -/
  | one
  /-- Additive truth `\top`. -/
  | top
  /-- Additive falsum `0`. -/
  | zero
  /-- Multiplicative conjunction `\phi \otimes \psi`. -/
  | tensor (φ ψ : MALLFormula α)
  /-- Linear implication `\phi \multimap \psi`. -/
  | lolli (φ ψ : MALLFormula α)
  /-- Multiplicative disjunction `\phi \parr \psi`. -/
  | parr (φ ψ : MALLFormula α)
  /-- Additive conjunction `\phi \with \psi`. -/
  | amp (φ ψ : MALLFormula α)
  /-- Additive disjunction `\phi \oplus \psi`. -/
  | plus (φ ψ : MALLFormula α)
  deriving DecidableEq

namespace MALLFormula

section Syntax

variable {α : Type u}

/-- Linear negation `\phi^\bot := \phi \multimap \bot`. -/
def neg (φ : MALLFormula α) : MALLFormula α :=
  φ.lolli .bot

/-- Definitional unfolding of `MALLFormula.neg`. -/
theorem neg_def (φ : MALLFormula α) : φ.neg = φ.lolli .bot := rfl

/-- Linear negation is injective. -/
@[simp, grind =]
theorem neg_inj {φ ψ : MALLFormula α} : φ.neg = ψ.neg ↔ φ = ψ := by
  constructor
  · intro h
    injection h
  · rintro rfl
    rfl

/-- Syntactic degree (size) of a `MALLFormula`, equal to `1` on atoms and constants and
`φ.degree + ψ.degree + 1` on binary connectives. -/
def degree : MALLFormula α → ℕ
  | .atom _ => 1
  | .bot => 1
  | .one => 1
  | .top => 1
  | .zero => 1
  | .tensor φ ψ => φ.degree + ψ.degree + 1
  | .lolli φ ψ => φ.degree + ψ.degree + 1
  | .parr φ ψ => φ.degree + ψ.degree + 1
  | .amp φ ψ => φ.degree + ψ.degree + 1
  | .plus φ ψ => φ.degree + ψ.degree + 1

/-- Degree of a propositional atom is `1`. -/
@[simp]
theorem degree_atom (a : α) : (atom a).degree = 1 := rfl

/-- Degree of `\bot` is `1`. -/
@[simp]
theorem degree_bot : (bot : MALLFormula α).degree = 1 := rfl

/-- Degree of `1` is `1`. -/
@[simp]
theorem degree_one : (one : MALLFormula α).degree = 1 := rfl

/-- Degree of `\top` is `1`. -/
@[simp]
theorem degree_top : (top : MALLFormula α).degree = 1 := rfl

/-- Degree of `0` is `1`. -/
@[simp]
theorem degree_zero : (zero : MALLFormula α).degree = 1 := rfl

/-- Degree of `\phi \otimes \psi`. -/
@[simp]
theorem degree_tensor (φ ψ : MALLFormula α) :
    (φ.tensor ψ).degree = φ.degree + ψ.degree + 1 := rfl

/-- Degree of `\phi \multimap \psi`. -/
@[simp]
theorem degree_lolli (φ ψ : MALLFormula α) :
    (φ.lolli ψ).degree = φ.degree + ψ.degree + 1 := rfl

/-- Degree of `\phi \parr \psi`. -/
@[simp]
theorem degree_parr (φ ψ : MALLFormula α) :
    (φ.parr ψ).degree = φ.degree + ψ.degree + 1 := rfl

/-- Degree of `\phi \with \psi`. -/
@[simp]
theorem degree_amp (φ ψ : MALLFormula α) :
    (φ.amp ψ).degree = φ.degree + ψ.degree + 1 := rfl

/-- Degree of `\phi \oplus \psi`. -/
@[simp]
theorem degree_plus (φ ψ : MALLFormula α) :
    (φ.plus ψ).degree = φ.degree + ψ.degree + 1 := rfl

/-- Degree of linear negation `\phi^\bot`. -/
theorem degree_neg (φ : MALLFormula α) : φ.neg.degree = φ.degree + 2 := by
  simp [neg_def, Nat.add_assoc]

/-- Every `MALLFormula` has strictly positive degree. -/
theorem degree_pos (φ : MALLFormula α) : 0 < φ.degree := by
  cases φ <;> simp

/-- Immediate subformula relation: `ImmediateSubformula φ ψ` holds when `φ` is a direct
constituent of the binary connective forming `ψ`. -/
inductive ImmediateSubformula : MALLFormula α → MALLFormula α → Prop
  /-- Left constituent of `\phi \otimes \psi`. -/
  | tensor_left (φ ψ : MALLFormula α) : ImmediateSubformula φ (φ.tensor ψ)
  /-- Right constituent of `\phi \otimes \psi`. -/
  | tensor_right (φ ψ : MALLFormula α) : ImmediateSubformula ψ (φ.tensor ψ)
  /-- Left constituent of `\phi \multimap \psi`. -/
  | lolli_left (φ ψ : MALLFormula α) : ImmediateSubformula φ (φ.lolli ψ)
  /-- Right constituent of `\phi \multimap \psi`. -/
  | lolli_right (φ ψ : MALLFormula α) : ImmediateSubformula ψ (φ.lolli ψ)
  /-- Left constituent of `\phi \parr \psi`. -/
  | parr_left (φ ψ : MALLFormula α) : ImmediateSubformula φ (φ.parr ψ)
  /-- Right constituent of `\phi \parr \psi`. -/
  | parr_right (φ ψ : MALLFormula α) : ImmediateSubformula ψ (φ.parr ψ)
  /-- Left constituent of `\phi \with \psi`. -/
  | amp_left (φ ψ : MALLFormula α) : ImmediateSubformula φ (φ.amp ψ)
  /-- Right constituent of `\phi \with \psi`. -/
  | amp_right (φ ψ : MALLFormula α) : ImmediateSubformula ψ (φ.amp ψ)
  /-- Left constituent of `\phi \oplus \psi`. -/
  | plus_left (φ ψ : MALLFormula α) : ImmediateSubformula φ (φ.plus ψ)
  /-- Right constituent of `\phi \oplus \psi`. -/
  | plus_right (φ ψ : MALLFormula α) : ImmediateSubformula ψ (φ.plus ψ)

/-- Immediate subformulas have strictly smaller degree. -/
theorem ImmediateSubformula.degree_lt {φ ψ : MALLFormula α} (h : ImmediateSubformula φ ψ) :
    φ.degree < ψ.degree := by
  cases h <;> simp <;> omega

/-- Reflexive-transitive subformula relation: `IsSubformula φ ψ` means `φ` is a subformula of
`ψ`. -/
def IsSubformula : MALLFormula α → MALLFormula α → Prop :=
  Relation.ReflTransGen ImmediateSubformula

/-- Definitional unfolding of `MALLFormula.IsSubformula`. -/
theorem isSubformula_def :
    (IsSubformula : MALLFormula α → MALLFormula α → Prop) =
      Relation.ReflTransGen ImmediateSubformula :=
  rfl

/-- Reflexivity of `IsSubformula`. -/
@[refl]
theorem IsSubformula.refl (φ : MALLFormula α) : IsSubformula φ φ :=
  Relation.ReflTransGen.refl

/-- Transitivity of `IsSubformula`. -/
theorem IsSubformula.trans {φ ψ χ : MALLFormula α}
    (h₁ : IsSubformula φ ψ) (h₂ : IsSubformula ψ χ) : IsSubformula φ χ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Subformulas have degree at most that of the ambient formula. -/
theorem IsSubformula.degree_le {φ ψ : MALLFormula α} (h : IsSubformula φ ψ) :
    φ.degree ≤ ψ.degree := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.degree_lt.le

/-- `\phi` is a subformula of `\phi \otimes \psi`. -/
theorem IsSubformula.tensor_left (φ ψ : MALLFormula α) : IsSubformula φ (φ.tensor ψ) :=
  Relation.ReflTransGen.single (.tensor_left φ ψ)

/-- `\psi` is a subformula of `\phi \otimes \psi`. -/
theorem IsSubformula.tensor_right (φ ψ : MALLFormula α) : IsSubformula ψ (φ.tensor ψ) :=
  Relation.ReflTransGen.single (.tensor_right φ ψ)

/-- `\phi` is a subformula of `\phi \multimap \psi`. -/
theorem IsSubformula.lolli_left (φ ψ : MALLFormula α) : IsSubformula φ (φ.lolli ψ) :=
  Relation.ReflTransGen.single (.lolli_left φ ψ)

/-- `\psi` is a subformula of `\phi \multimap \psi`. -/
theorem IsSubformula.lolli_right (φ ψ : MALLFormula α) : IsSubformula ψ (φ.lolli ψ) :=
  Relation.ReflTransGen.single (.lolli_right φ ψ)

/-- `\phi` is a subformula of `\phi \parr \psi`. -/
theorem IsSubformula.parr_left (φ ψ : MALLFormula α) : IsSubformula φ (φ.parr ψ) :=
  Relation.ReflTransGen.single (.parr_left φ ψ)

/-- `\psi` is a subformula of `\phi \parr \psi`. -/
theorem IsSubformula.parr_right (φ ψ : MALLFormula α) : IsSubformula ψ (φ.parr ψ) :=
  Relation.ReflTransGen.single (.parr_right φ ψ)

/-- `\phi` is a subformula of `\phi \with \psi`. -/
theorem IsSubformula.amp_left (φ ψ : MALLFormula α) : IsSubformula φ (φ.amp ψ) :=
  Relation.ReflTransGen.single (.amp_left φ ψ)

/-- `\psi` is a subformula of `\phi \with \psi`. -/
theorem IsSubformula.amp_right (φ ψ : MALLFormula α) : IsSubformula ψ (φ.amp ψ) :=
  Relation.ReflTransGen.single (.amp_right φ ψ)

/-- `\phi` is a subformula of `\phi \oplus \psi`. -/
theorem IsSubformula.plus_left (φ ψ : MALLFormula α) : IsSubformula φ (φ.plus ψ) :=
  Relation.ReflTransGen.single (.plus_left φ ψ)

/-- `\psi` is a subformula of `\phi \oplus \psi`. -/
theorem IsSubformula.plus_right (φ ψ : MALLFormula α) : IsSubformula ψ (φ.plus ψ) :=
  Relation.ReflTransGen.single (.plus_right φ ψ)

/-- `\phi` is a subformula of `\phi^\bot`. -/
theorem IsSubformula.neg_self (φ : MALLFormula α) : IsSubformula φ φ.neg :=
  IsSubformula.lolli_left φ .bot

/-- Finite set of propositional atoms occurring in a `MALLFormula`. -/
def atomsFinset [DecidableEq α] : MALLFormula α → Finset α
  | .atom a => {a}
  | .bot => ∅
  | .one => ∅
  | .top => ∅
  | .zero => ∅
  | .tensor φ ψ => φ.atomsFinset ∪ ψ.atomsFinset
  | .lolli φ ψ => φ.atomsFinset ∪ ψ.atomsFinset
  | .parr φ ψ => φ.atomsFinset ∪ ψ.atomsFinset
  | .amp φ ψ => φ.atomsFinset ∪ ψ.atomsFinset
  | .plus φ ψ => φ.atomsFinset ∪ ψ.atomsFinset

/-- Atoms of an atom formula `p`. -/
@[simp]
theorem atomsFinset_atom [DecidableEq α] (a : α) : (atom a).atomsFinset = {a} := rfl

/-- Atoms of `\bot`. -/
@[simp]
theorem atomsFinset_bot [DecidableEq α] : (bot : MALLFormula α).atomsFinset = ∅ := rfl

/-- Atoms of `1`. -/
@[simp]
theorem atomsFinset_one [DecidableEq α] : (one : MALLFormula α).atomsFinset = ∅ := rfl

/-- Atoms of `\top`. -/
@[simp]
theorem atomsFinset_top [DecidableEq α] : (top : MALLFormula α).atomsFinset = ∅ := rfl

/-- Atoms of `0`. -/
@[simp]
theorem atomsFinset_zero [DecidableEq α] : (zero : MALLFormula α).atomsFinset = ∅ := rfl

/-- Atoms of `\phi \otimes \psi`. -/
@[simp]
theorem atomsFinset_tensor [DecidableEq α] (φ ψ : MALLFormula α) :
    (φ.tensor ψ).atomsFinset = φ.atomsFinset ∪ ψ.atomsFinset := rfl

/-- Atoms of `\phi \multimap \psi`. -/
@[simp]
theorem atomsFinset_lolli [DecidableEq α] (φ ψ : MALLFormula α) :
    (φ.lolli ψ).atomsFinset = φ.atomsFinset ∪ ψ.atomsFinset := rfl

/-- Atoms of `\phi \parr \psi`. -/
@[simp]
theorem atomsFinset_parr [DecidableEq α] (φ ψ : MALLFormula α) :
    (φ.parr ψ).atomsFinset = φ.atomsFinset ∪ ψ.atomsFinset := rfl

/-- Atoms of `\phi \with \psi`. -/
@[simp]
theorem atomsFinset_amp [DecidableEq α] (φ ψ : MALLFormula α) :
    (φ.amp ψ).atomsFinset = φ.atomsFinset ∪ ψ.atomsFinset := rfl

/-- Atoms of `\phi \oplus \psi`. -/
@[simp]
theorem atomsFinset_plus [DecidableEq α] (φ ψ : MALLFormula α) :
    (φ.plus ψ).atomsFinset = φ.atomsFinset ∪ ψ.atomsFinset := rfl

/-- Atoms occurring in `\phi^\bot` coincide with those occurring in `\phi`. -/
theorem atomsFinset_neg [DecidableEq α] (φ : MALLFormula α) :
    φ.neg.atomsFinset = φ.atomsFinset := by
  simp [neg_def]

/-- Subformulas contain at most the atoms of the ambient formula. -/
theorem atomsFinset_subset_of_isSubformula [DecidableEq α] {φ ψ : MALLFormula α}
    (h : IsSubformula φ ψ) : φ.atomsFinset ⊆ ψ.atomsFinset := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    cases hstep <;> simp

end Syntax

end MALLFormula

/-! ### Sequent-style natural deduction calculus -/

/-- Sequent-style natural deduction derivation trees `MALLDeriv Γ φ` for Classical
$\mathrm{MALL}$, where `Γ : Multiset (MALLFormula α)` is the multiset of open hypotheses and
`φ : MALLFormula α` is the conclusion. -/
inductive MALLDeriv {α : Type u} : Multiset (MALLFormula α) → MALLFormula α → Type u
  /-- Identity / hypothesis rule: `\phi \vdash \phi`. -/
  | ax (φ : MALLFormula α) : MALLDeriv {φ} φ
  /-- Classical reductio ad absurdum: from `\Gamma, \phi^\bot \vdash \bot` infer
  `\Gamma \vdash \phi`. -/
  | raa {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α} :
      MALLDeriv (Γ + {φ.neg}) .bot → MALLDeriv Γ φ
  /-- Additive truth introduction: `\Gamma \vdash \top`. -/
  | topI (Γ : Multiset (MALLFormula α)) : MALLDeriv Γ .top
  /-- Additive falsum elimination: from `\Gamma \vdash 0` infer `\Gamma, \Delta \vdash \phi`. -/
  | zeroE {Γ : Multiset (MALLFormula α)} (Δ : Multiset (MALLFormula α)) (φ : MALLFormula α) :
      MALLDeriv Γ .zero → MALLDeriv (Γ + Δ) φ
  /-- Multiplicative conjunction introduction: from `\Gamma \vdash \phi` and `\Delta \vdash \psi`
  infer `\Gamma, \Delta \vdash \phi \otimes \psi`. -/
  | tensorI {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv Γ φ → MALLDeriv Δ ψ → MALLDeriv (Γ + Δ) (φ.tensor ψ)
  /-- Multiplicative conjunction elimination: from `\Gamma \vdash \phi \otimes \psi` and
  `\Delta, \phi, \psi \vdash \chi` infer `\Gamma, \Delta \vdash \chi`. -/
  | tensorE {Γ Δ : Multiset (MALLFormula α)} {φ ψ χ : MALLFormula α} :
      MALLDeriv Γ (φ.tensor ψ) → MALLDeriv (Δ + {φ, ψ}) χ → MALLDeriv (Γ + Δ) χ
  /-- Multiplicative unit introduction: `\vdash 1`. -/
  | oneI : MALLDeriv 0 .one
  /-- Multiplicative unit elimination: from `\Gamma \vdash \phi` and `\Delta \vdash 1` infer
  `\Gamma, \Delta \vdash \phi`. -/
  | oneE {Γ Δ : Multiset (MALLFormula α)} {φ : MALLFormula α} :
      MALLDeriv Γ φ → MALLDeriv Δ .one → MALLDeriv (Γ + Δ) φ
  /-- Linear implication introduction: from `\Gamma, \phi \vdash \psi` infer
  `\Gamma \vdash \phi \multimap \psi`. -/
  | lolliI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv (Γ + {φ}) ψ → MALLDeriv Γ (φ.lolli ψ)
  /-- Linear implication elimination (modus ponens): from `\Gamma \vdash \phi \multimap \psi` and
  `\Delta \vdash \phi` infer `\Gamma, \Delta \vdash \psi`. -/
  | lolliE {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv Γ (φ.lolli ψ) → MALLDeriv Δ φ → MALLDeriv (Γ + Δ) ψ
  /-- Multiplicative disjunction introduction: from `\Gamma, \phi^\bot, \psi^\bot \vdash \bot`
  infer `\Gamma \vdash \phi \parr \psi`. -/
  | parrI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv (Γ + {φ.neg, ψ.neg}) .bot → MALLDeriv Γ (φ.parr ψ)
  /-- Multiplicative disjunction elimination: from `\Gamma \vdash \phi \parr \psi`,
  `\Delta, \phi \vdash \bot`, and `\Theta, \psi \vdash \bot` infer
  `\Gamma, \Delta, \Theta \vdash \bot`. -/
  | parrE {Γ Δ Θ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv Γ (φ.parr ψ) → MALLDeriv (Δ + {φ}) .bot → MALLDeriv (Θ + {ψ}) .bot →
      MALLDeriv (Γ + Δ + Θ) .bot
  /-- Additive conjunction introduction: from `\Gamma \vdash \phi` and `\Gamma \vdash \psi`
  infer `\Gamma \vdash \phi \with \psi`. -/
  | ampI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv Γ φ → MALLDeriv Γ ψ → MALLDeriv Γ (φ.amp ψ)
  /-- First projection for additive conjunction: from `\Gamma \vdash \phi \with \psi` infer
  `\Gamma \vdash \phi`. -/
  | ampE₁ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv Γ (φ.amp ψ) → MALLDeriv Γ φ
  /-- Second projection for additive conjunction: from `\Gamma \vdash \phi \with \psi` infer
  `\Gamma \vdash \psi`. -/
  | ampE₂ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv Γ (φ.amp ψ) → MALLDeriv Γ ψ
  /-- Left injection for additive disjunction: from `\Gamma \vdash \phi` infer
  `\Gamma \vdash \phi \oplus \psi`. -/
  | plusI₁ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv Γ φ → MALLDeriv Γ (φ.plus ψ)
  /-- Right injection for additive disjunction: from `\Gamma \vdash \psi` infer
  `\Gamma \vdash \phi \oplus \psi`. -/
  | plusI₂ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} :
      MALLDeriv Γ ψ → MALLDeriv Γ (φ.plus ψ)
  /-- Additive disjunction elimination: from `\Gamma \vdash \phi \oplus \psi`,
  `\Delta, \phi \vdash \chi`, and `\Delta, \psi \vdash \chi` infer `\Gamma, \Delta \vdash \chi`. -/
  | plusE {Γ Δ : Multiset (MALLFormula α)} {φ ψ χ : MALLFormula α} :
      MALLDeriv Γ (φ.plus ψ) → MALLDeriv (Δ + {φ}) χ → MALLDeriv (Δ + {ψ}) χ →
      MALLDeriv (Γ + Δ) χ

/-- Provability of a sequent `\Gamma \vdash \phi` in Classical $\mathrm{MALL}$: existence of a
derivation `MALLDeriv Γ φ`. -/
def MALLProves {α : Type u} (Γ : Multiset (MALLFormula α)) (φ : MALLFormula α) : Prop :=
  Nonempty (MALLDeriv Γ φ)

/-- Definitional unfolding of `MALLProves`. -/
theorem mallProves_def {α : Type u} (Γ : Multiset (MALLFormula α)) (φ : MALLFormula α) :
    MALLProves Γ φ ↔ Nonempty (MALLDeriv Γ φ) :=
  Iff.rfl

/-- Characterization of `MALLProves` as nonemptiness of `MALLDeriv`. -/
theorem mallProves_iff {α : Type u} {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α} :
    MALLProves Γ φ ↔ Nonempty (MALLDeriv Γ φ) :=
  Iff.rfl

namespace MALLProves

section Rules

variable {α : Type u}

/-- Axiom rule in `MALLProves`. -/
theorem ax (φ : MALLFormula α) : MALLProves {φ} φ :=
  ⟨MALLDeriv.ax φ⟩

/-- Classical reductio ad absurdum in `MALLProves`. -/
theorem raa {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h : MALLProves (Γ + {φ.neg}) .bot) : MALLProves Γ φ :=
  h.map MALLDeriv.raa

/-- Additive truth introduction in `MALLProves`. -/
theorem topI (Γ : Multiset (MALLFormula α)) : MALLProves Γ .top :=
  ⟨MALLDeriv.topI Γ⟩

/-- Additive falsum elimination in `MALLProves`. -/
theorem zeroE {Γ : Multiset (MALLFormula α)} (Δ : Multiset (MALLFormula α)) (φ : MALLFormula α)
    (h : MALLProves Γ .zero) : MALLProves (Γ + Δ) φ :=
  h.map (MALLDeriv.zeroE Δ φ)

/-- Multiplicative conjunction introduction in `MALLProves`. -/
theorem tensorI {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : MALLProves Γ φ) (h₂ : MALLProves Δ ψ) : MALLProves (Γ + Δ) (φ.tensor ψ) :=
  ⟨MALLDeriv.tensorI h₁.some h₂.some⟩

/-- Multiplicative conjunction elimination in `MALLProves`. -/
theorem tensorE {Γ Δ : Multiset (MALLFormula α)} {φ ψ χ : MALLFormula α}
    (h₁ : MALLProves Γ (φ.tensor ψ)) (h₂ : MALLProves (Δ + {φ, ψ}) χ) : MALLProves (Γ + Δ) χ :=
  ⟨MALLDeriv.tensorE h₁.some h₂.some⟩

/-- Multiplicative unit introduction in `MALLProves`. -/
theorem oneI : MALLProves (0 : Multiset (MALLFormula α)) .one :=
  ⟨MALLDeriv.oneI⟩

/-- Multiplicative unit elimination in `MALLProves`. -/
theorem oneE {Γ Δ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h₁ : MALLProves Γ φ) (h₂ : MALLProves Δ .one) : MALLProves (Γ + Δ) φ :=
  ⟨MALLDeriv.oneE h₁.some h₂.some⟩

/-- Linear implication introduction in `MALLProves`. -/
theorem lolliI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : MALLProves (Γ + {φ}) ψ) : MALLProves Γ (φ.lolli ψ) :=
  h.map MALLDeriv.lolliI

/-- Linear implication elimination in `MALLProves`. -/
theorem lolliE {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : MALLProves Γ (φ.lolli ψ)) (h₂ : MALLProves Δ φ) : MALLProves (Γ + Δ) ψ :=
  ⟨MALLDeriv.lolliE h₁.some h₂.some⟩

/-- Multiplicative disjunction introduction in `MALLProves`. -/
theorem parrI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : MALLProves (Γ + {φ.neg, ψ.neg}) .bot) : MALLProves Γ (φ.parr ψ) :=
  h.map MALLDeriv.parrI

/-- Multiplicative disjunction elimination in `MALLProves`. -/
theorem parrE {Γ Δ Θ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : MALLProves Γ (φ.parr ψ)) (h₂ : MALLProves (Δ + {φ}) .bot)
    (h₃ : MALLProves (Θ + {ψ}) .bot) : MALLProves (Γ + Δ + Θ) .bot :=
  ⟨MALLDeriv.parrE h₁.some h₂.some h₃.some⟩

/-- Additive conjunction introduction in `MALLProves`. -/
theorem ampI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : MALLProves Γ φ) (h₂ : MALLProves Γ ψ) : MALLProves Γ (φ.amp ψ) :=
  ⟨MALLDeriv.ampI h₁.some h₂.some⟩

/-- First additive conjunction projection in `MALLProves`. -/
theorem ampE₁ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : MALLProves Γ (φ.amp ψ)) : MALLProves Γ φ :=
  h.map MALLDeriv.ampE₁

/-- Second additive conjunction projection in `MALLProves`. -/
theorem ampE₂ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : MALLProves Γ (φ.amp ψ)) : MALLProves Γ ψ :=
  h.map MALLDeriv.ampE₂

/-- Left additive disjunction injection in `MALLProves`. -/
theorem plusI₁ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : MALLProves Γ φ) : MALLProves Γ (φ.plus ψ) :=
  h.map MALLDeriv.plusI₁

/-- Right additive disjunction injection in `MALLProves`. -/
theorem plusI₂ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : MALLProves Γ ψ) : MALLProves Γ (φ.plus ψ) :=
  h.map MALLDeriv.plusI₂

/-- Additive disjunction elimination in `MALLProves`. -/
theorem plusE {Γ Δ : Multiset (MALLFormula α)} {φ ψ χ : MALLFormula α}
    (h₁ : MALLProves Γ (φ.plus ψ)) (h₂ : MALLProves (Δ + {φ}) χ)
    (h₃ : MALLProves (Δ + {ψ}) χ) : MALLProves (Γ + Δ) χ :=
  ⟨MALLDeriv.plusE h₁.some h₂.some h₃.some⟩

end Rules

end MALLProves

/-! ### Bottom minor-premise restriction -/

namespace MALLDeriv

section BotMinorPremises

variable {α : Type u}

/-- Predicate requiring every `tensorE`, `plusE`, and `zeroE` application in a derivation to have
conclusion `.bot`, and holding recursively on all subderivations (including `parrE`). -/
def HasBotMinorPremises :
    {Γ : Multiset (MALLFormula α)} → {φ : MALLFormula α} → MALLDeriv Γ φ → Prop
  | _, _, .ax _ => True
  | _, _, .raa d => d.HasBotMinorPremises
  | _, _, .topI _ => True
  | _, φ, .zeroE _ _ d => φ = .bot ∧ d.HasBotMinorPremises
  | _, _, .tensorI d₁ d₂ => d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises
  | _, χ, .tensorE d₁ d₂ => χ = .bot ∧ d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises
  | _, _, .oneI => True
  | _, _, .oneE d₁ d₂ => d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises
  | _, _, .lolliI d => d.HasBotMinorPremises
  | _, _, .lolliE d₁ d₂ => d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises
  | _, _, .parrI d => d.HasBotMinorPremises
  | _, _, .parrE d₁ d₂ d₃ =>
      d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises ∧ d₃.HasBotMinorPremises
  | _, _, .ampI d₁ d₂ => d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises
  | _, _, .ampE₁ d => d.HasBotMinorPremises
  | _, _, .ampE₂ d => d.HasBotMinorPremises
  | _, _, .plusI₁ d => d.HasBotMinorPremises
  | _, _, .plusI₂ d => d.HasBotMinorPremises
  | _, χ, .plusE d₁ d₂ d₃ =>
      χ = .bot ∧ d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises ∧ d₃.HasBotMinorPremises

/-- `HasBotMinorPremises` holds on `ax`. -/
@[simp]
theorem hasBotMinorPremises_ax (φ : MALLFormula α) :
    (ax φ).HasBotMinorPremises := trivial

/-- `HasBotMinorPremises` on `raa`. -/
@[simp]
theorem hasBotMinorPremises_raa {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (d : MALLDeriv (Γ + {φ.neg}) .bot) :
    (raa d).HasBotMinorPremises ↔ d.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` holds on `topI`. -/
@[simp]
theorem hasBotMinorPremises_topI (Γ : Multiset (MALLFormula α)) :
    (topI Γ).HasBotMinorPremises := trivial

/-- `HasBotMinorPremises` on `zeroE`. -/
@[simp]
theorem hasBotMinorPremises_zeroE {Γ : Multiset (MALLFormula α)} (Δ : Multiset (MALLFormula α))
    (φ : MALLFormula α) (d : MALLDeriv Γ .zero) :
    (zeroE Δ φ d).HasBotMinorPremises ↔ φ = .bot ∧ d.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `tensorI`. -/
@[simp]
theorem hasBotMinorPremises_tensorI {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d₁ : MALLDeriv Γ φ) (d₂ : MALLDeriv Δ ψ) :
    (tensorI d₁ d₂).HasBotMinorPremises ↔
      d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `tensorE`. -/
@[simp]
theorem hasBotMinorPremises_tensorE {Γ Δ : Multiset (MALLFormula α)} {φ ψ χ : MALLFormula α}
    (d₁ : MALLDeriv Γ (φ.tensor ψ)) (d₂ : MALLDeriv (Δ + {φ, ψ}) χ) :
    (tensorE d₁ d₂).HasBotMinorPremises ↔
      χ = .bot ∧ d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` holds on `oneI`. -/
@[simp]
theorem hasBotMinorPremises_oneI :
    (oneI : MALLDeriv (0 : Multiset (MALLFormula α)) .one).HasBotMinorPremises := trivial

/-- `HasBotMinorPremises` on `oneE`. -/
@[simp]
theorem hasBotMinorPremises_oneE {Γ Δ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (d₁ : MALLDeriv Γ φ) (d₂ : MALLDeriv Δ .one) :
    (oneE d₁ d₂).HasBotMinorPremises ↔
      d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `lolliI`. -/
@[simp]
theorem hasBotMinorPremises_lolliI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d : MALLDeriv (Γ + {φ}) ψ) :
    (lolliI d).HasBotMinorPremises ↔ d.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `lolliE`. -/
@[simp]
theorem hasBotMinorPremises_lolliE {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d₁ : MALLDeriv Γ (φ.lolli ψ)) (d₂ : MALLDeriv Δ φ) :
    (lolliE d₁ d₂).HasBotMinorPremises ↔
      d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `parrI`. -/
@[simp]
theorem hasBotMinorPremises_parrI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d : MALLDeriv (Γ + {φ.neg, ψ.neg}) .bot) :
    (parrI d).HasBotMinorPremises ↔ d.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `parrE`. -/
@[simp]
theorem hasBotMinorPremises_parrE {Γ Δ Θ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d₁ : MALLDeriv Γ (φ.parr ψ)) (d₂ : MALLDeriv (Δ + {φ}) .bot)
    (d₃ : MALLDeriv (Θ + {ψ}) .bot) :
    (parrE d₁ d₂ d₃).HasBotMinorPremises ↔
      d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises ∧ d₃.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `ampI`. -/
@[simp]
theorem hasBotMinorPremises_ampI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d₁ : MALLDeriv Γ φ) (d₂ : MALLDeriv Γ ψ) :
    (ampI d₁ d₂).HasBotMinorPremises ↔
      d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `ampE₁`. -/
@[simp]
theorem hasBotMinorPremises_ampE₁ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d : MALLDeriv Γ (φ.amp ψ)) :
    (ampE₁ d).HasBotMinorPremises ↔ d.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `ampE₂`. -/
@[simp]
theorem hasBotMinorPremises_ampE₂ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d : MALLDeriv Γ (φ.amp ψ)) :
    (ampE₂ d).HasBotMinorPremises ↔ d.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `plusI₁`. -/
@[simp]
theorem hasBotMinorPremises_plusI₁ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d : MALLDeriv Γ φ) :
    (plusI₁ (ψ := ψ) d).HasBotMinorPremises ↔ d.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `plusI₂`. -/
@[simp]
theorem hasBotMinorPremises_plusI₂ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d : MALLDeriv Γ ψ) :
    (plusI₂ (φ := φ) d).HasBotMinorPremises ↔ d.HasBotMinorPremises := Iff.rfl

/-- `HasBotMinorPremises` on `plusE`. -/
@[simp]
theorem hasBotMinorPremises_plusE {Γ Δ : Multiset (MALLFormula α)} {φ ψ χ : MALLFormula α}
    (d₁ : MALLDeriv Γ (φ.plus ψ)) (d₂ : MALLDeriv (Δ + {φ}) χ) (d₃ : MALLDeriv (Δ + {ψ}) χ) :
    (plusE d₁ d₂ d₃).HasBotMinorPremises ↔
      χ = .bot ∧ d₁.HasBotMinorPremises ∧ d₂.HasBotMinorPremises ∧ d₃.HasBotMinorPremises :=
  Iff.rfl

end BotMinorPremises

/-! ### Double negation elimination and substitution admissibility -/

section Substitution

/-- Transport a `MALLDeriv` across an equality of hypothesis multisets. -/
def castContext {α : Type u} {Γ₁ Γ₂ : Multiset (MALLFormula α)} {ψ : MALLFormula α}
    (h : Γ₁ = Γ₂) (d : MALLDeriv Γ₁ ψ) : MALLDeriv Γ₂ ψ :=
  h ▸ d

/-- `HasBotMinorPremises` is invariant under `castContext`. -/
@[simp]
theorem hasBotMinorPremises_castContext {α : Type u}
    {Γ₁ Γ₂ : Multiset (MALLFormula α)} {ψ : MALLFormula α}
    (h : Γ₁ = Γ₂) (d : MALLDeriv Γ₁ ψ) :
    (castContext h d).HasBotMinorPremises ↔ d.HasBotMinorPremises := by
  subst h
  rfl

/-- Double negation elimination `\phi^{\bot\bot} \vdash \phi` in Classical $\mathrm{MALL}$. -/
def dne {α : Type u} (φ : MALLFormula α) : MALLDeriv {φ.neg.neg} φ :=
  raa (lolliE (ax (φ.neg.lolli .bot)) (ax φ.neg))

/-- `MALLDeriv.dne` satisfies `HasBotMinorPremises`. -/
theorem hasBotMinorPremises_dne {α : Type u} (φ : MALLFormula α) :
    (dne φ).HasBotMinorPremises := by
  simp [dne, HasBotMinorPremises]

end Substitution

end MALLDeriv

end LinearLogic

end

public section

namespace LinearLogic

universe u

namespace MALLDeriv

section SubstitutionAux

private theorem zero_ne_add_singleton {α : Type u}
    (Δ : Multiset (MALLFormula α)) (φ : MALLFormula α) :
    (0 : Multiset (MALLFormula α)) ≠ Δ + {φ} := by
  intro h
  have hmem : φ ∈ (0 : Multiset (MALLFormula α)) :=
    h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self φ))
  exact Multiset.notMem_zero φ hmem

private theorem singleton_eq_add_singleton {α : Type u}
    {χ φ : MALLFormula α} {Δ : Multiset (MALLFormula α)}
    (h : ({χ} : Multiset (MALLFormula α)) = Δ + {φ}) :
    φ = χ ∧ Δ = 0 := by
  have hmem : φ ∈ ({χ} : Multiset (MALLFormula α)) :=
    h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self φ))
  have hφ : φ = χ := Multiset.mem_singleton.mp hmem
  subst hφ
  have hΔ : Δ + {φ} = 0 + {φ} := h.symm.trans (zero_add {φ}).symm
  exact ⟨rfl, add_right_cancel hΔ⟩

private theorem multiset_add_eq_add_singleton {α : Type u}
    {A B Δ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h : A + B = Δ + {φ}) :
    (∃ A', A = A' + {φ} ∧ Δ = A' + B) ∨ (∃ B', B = B' + {φ} ∧ Δ = A + B') := by
  classical
  have hmem : φ ∈ A + B := h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self φ))
  rcases Multiset.mem_add.mp hmem with hA | hB
  · refine Or.inl ⟨A.erase φ, ?_, ?_⟩
    · have h1 : A = φ ::ₘ A.erase φ := (Multiset.cons_erase hA).symm
      rw [← Multiset.singleton_add, add_comm] at h1
      exact h1
    · have h1 : A = A.erase φ + {φ} := by
        have hcons : A = φ ::ₘ A.erase φ := (Multiset.cons_erase hA).symm
        rw [← Multiset.singleton_add, add_comm] at hcons
        exact hcons
      have h2 : (A.erase φ + B) + {φ} = Δ + {φ} := by
        rw [add_right_comm, ← h1, h]
      exact (add_right_cancel h2).symm
  · refine Or.inr ⟨B.erase φ, ?_, ?_⟩
    · have h1 : B = φ ::ₘ B.erase φ := (Multiset.cons_erase hB).symm
      rw [← Multiset.singleton_add, add_comm] at h1
      exact h1
    · have h1 : B = B.erase φ + {φ} := by
        have hcons : B = φ ::ₘ B.erase φ := (Multiset.cons_erase hB).symm
        rw [← Multiset.singleton_add, add_comm] at hcons
        exact hcons
      have h2 : (A + B.erase φ) + {φ} = Δ + {φ} := by
        rw [add_assoc, ← h1, h]
      exact (add_right_cancel h2).symm

private noncomputable def splitAddSingleton {α : Type u}
    {A B Δ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h : A + B = Δ + {φ}) :
    {A' : Multiset (MALLFormula α) // A = A' + {φ} ∧ Δ = A' + B} ⊕
      {B' : Multiset (MALLFormula α) // B = B' + {φ} ∧ Δ = A + B'} := by
  classical
  by_cases hA : ∃ A', A = A' + {φ} ∧ Δ = A' + B
  · exact Sum.inl (Classical.indefiniteDescription _ hA)
  · exact Sum.inr (Classical.indefiniteDescription _
      ((multiset_add_eq_add_singleton h).resolve_left hA))

private noncomputable def subsAux {α : Type u} {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (d₁ : MALLDeriv Γ φ) :
    ∀ {Ω : Multiset (MALLFormula α)} {ψ : MALLFormula α} (d₂ : MALLDeriv Ω ψ)
      {Δ : Multiset (MALLFormula α)}, Ω = Δ + {φ} →
      { d : MALLDeriv (Γ + Δ) ψ //
        d₁.HasBotMinorPremises → d₂.HasBotMinorPremises → d.HasBotMinorPremises }
  | _, _, .ax χ, Δ, h => by
    obtain ⟨rfl, rfl⟩ := singleton_eq_add_singleton h
    refine ⟨castContext (add_zero Γ).symm d₁, fun hd₁ _ ↦ ?_⟩
    exact (hasBotMinorPremises_castContext _ d₁).mpr hd₁
  | x, ψ, .raa d', Δ, h => by
    have h' : x + {ψ.neg} = (Δ + {ψ.neg}) + {φ} := by rw [h, add_right_comm]
    obtain ⟨d'', hd''⟩ := subsAux d₁ d' h'
    refine ⟨raa (castContext (add_assoc Γ Δ _).symm d''), fun hd₁ hd' ↦ ?_⟩
    rw [hasBotMinorPremises_raa] at hd'
    exact (hasBotMinorPremises_castContext _ d'').mpr (hd'' hd₁ hd')
  | _, _, .topI _, Δ, _ =>
    ⟨topI (Γ + Δ), fun _ _ ↦ trivial⟩
  | _, χ, .zeroE (Γ := Γ₂) Θ _ d', Δ, h => by
    match splitAddSingleton h with
    | Sum.inl ⟨Γ₂', hΓ₂', hΔ⟩ =>
      obtain ⟨d'', hd''⟩ := subsAux d₁ d' hΓ₂'
      have hctx : (Γ + Γ₂') + Θ = Γ + Δ := by rw [hΔ, add_assoc]
      refine ⟨castContext hctx (zeroE Θ χ d''), fun hd₁ hd ↦ ?_⟩
      rcases hd with ⟨rfl, hd'⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨rfl, hd'' hd₁ hd'⟩
    | Sum.inr ⟨Θ', hΘ', hΔ⟩ =>
      have hctx : Γ₂ + (Γ + Θ') = Γ + Δ := by rw [hΔ, add_left_comm]
      refine ⟨castContext hctx (zeroE (Γ + Θ') χ d'), fun _ hd ↦ ?_⟩
      rcases hd with ⟨rfl, hd'⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨rfl, hd'⟩
  | _, _, .tensorI (Γ := Γ₂) (Δ := Δ₂) d₂a d₂b, Δ, h => by
    match splitAddSingleton h with
    | Sum.inl ⟨Γ₂', hΓ₂', hΔ⟩ =>
      obtain ⟨d₂a', hd₂a'⟩ := subsAux d₁ d₂a hΓ₂'
      have hctx : (Γ + Γ₂') + Δ₂ = Γ + Δ := by rw [hΔ, add_assoc]
      refine ⟨castContext hctx (tensorI d₂a' d₂b), fun hd₁ ⟨ha, hb⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨hd₂a' hd₁ ha, hb⟩
    | Sum.inr ⟨Δ₂', hΔ₂', hΔ⟩ =>
      obtain ⟨d₂b', hd₂b'⟩ := subsAux d₁ d₂b hΔ₂'
      have hctx : Γ₂ + (Γ + Δ₂') = Γ + Δ := by rw [hΔ, add_left_comm]
      refine ⟨castContext hctx (tensorI d₂a d₂b'), fun hd₁ ⟨ha, hb⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨ha, hd₂b' hd₁ hb⟩
  | _, _, .tensorE (Γ := Γ₂) (Δ := Δ₂) (φ := χ₁) (ψ := χ₂) d₂a d₂b, Δ, h => by
    match splitAddSingleton h with
    | Sum.inl ⟨Γ₂', hΓ₂', hΔ⟩ =>
      obtain ⟨d₂a', hd₂a'⟩ := subsAux d₁ d₂a hΓ₂'
      have hctx : (Γ + Γ₂') + Δ₂ = Γ + Δ := by rw [hΔ, add_assoc]
      refine ⟨castContext hctx (tensorE d₂a' d₂b), fun hd₁ ⟨hbot, ha, hb⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨hbot, hd₂a' hd₁ ha, hb⟩
    | Sum.inr ⟨Δ₂', hΔ₂', hΔ⟩ =>
      have hb' : Δ₂ + {χ₁, χ₂} = (Δ₂' + {χ₁, χ₂}) + {φ} := by rw [hΔ₂', add_right_comm]
      obtain ⟨d₂b', hd₂b'⟩ := subsAux d₁ d₂b hb'
      have hctx : Γ₂ + (Γ + Δ₂') = Γ + Δ := by rw [hΔ, add_left_comm]
      refine ⟨castContext hctx (tensorE d₂a (castContext (add_assoc Γ Δ₂' _).symm d₂b')),
        fun hd₁ ⟨hbot, ha, hb⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext, hasBotMinorPremises_tensorE,
        hasBotMinorPremises_castContext]
      exact ⟨hbot, ha, hd₂b' hd₁ hb⟩
  | _, _, .oneI, Δ, h =>
    absurd h (zero_ne_add_singleton Δ φ)
  | _, _, .oneE (Γ := Γ₂) (Δ := Δ₂) d₂a d₂b, Δ, h => by
    match splitAddSingleton h with
    | Sum.inl ⟨Γ₂', hΓ₂', hΔ⟩ =>
      obtain ⟨d₂a', hd₂a'⟩ := subsAux d₁ d₂a hΓ₂'
      have hctx : (Γ + Γ₂') + Δ₂ = Γ + Δ := by rw [hΔ, add_assoc]
      refine ⟨castContext hctx (oneE d₂a' d₂b), fun hd₁ ⟨ha, hb⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨hd₂a' hd₁ ha, hb⟩
    | Sum.inr ⟨Δ₂', hΔ₂', hΔ⟩ =>
      obtain ⟨d₂b', hd₂b'⟩ := subsAux d₁ d₂b hΔ₂'
      have hctx : Γ₂ + (Γ + Δ₂') = Γ + Δ := by rw [hΔ, add_left_comm]
      refine ⟨castContext hctx (oneE d₂a d₂b'), fun hd₁ ⟨ha, hb⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨ha, hd₂b' hd₁ hb⟩
  | x, _, .lolliI (φ := χ) d', Δ, h => by
    have h' : x + {χ} = (Δ + {χ}) + {φ} := by rw [h, add_right_comm]
    obtain ⟨d'', hd''⟩ := subsAux d₁ d' h'
    refine ⟨lolliI (castContext (add_assoc Γ Δ _).symm d''), fun hd₁ hd' ↦ ?_⟩
    rw [hasBotMinorPremises_lolliI] at hd'
    exact (hasBotMinorPremises_castContext _ d'').mpr (hd'' hd₁ hd')
  | _, _, .lolliE (Γ := Γ₂) (Δ := Δ₂) d₂a d₂b, Δ, h => by
    match splitAddSingleton h with
    | Sum.inl ⟨Γ₂', hΓ₂', hΔ⟩ =>
      obtain ⟨d₂a', hd₂a'⟩ := subsAux d₁ d₂a hΓ₂'
      have hctx : (Γ + Γ₂') + Δ₂ = Γ + Δ := by rw [hΔ, add_assoc]
      refine ⟨castContext hctx (lolliE d₂a' d₂b), fun hd₁ ⟨ha, hb⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨hd₂a' hd₁ ha, hb⟩
    | Sum.inr ⟨Δ₂', hΔ₂', hΔ⟩ =>
      obtain ⟨d₂b', hd₂b'⟩ := subsAux d₁ d₂b hΔ₂'
      have hctx : Γ₂ + (Γ + Δ₂') = Γ + Δ := by rw [hΔ, add_left_comm]
      refine ⟨castContext hctx (lolliE d₂a d₂b'), fun hd₁ ⟨ha, hb⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨ha, hd₂b' hd₁ hb⟩
  | x, _, .parrI (φ := χ₁) (ψ := χ₂) d', Δ, h => by
    have h' : x + {χ₁.neg, χ₂.neg} = (Δ + {χ₁.neg, χ₂.neg}) + {φ} := by rw [h, add_right_comm]
    obtain ⟨d'', hd''⟩ := subsAux d₁ d' h'
    refine ⟨parrI (castContext (add_assoc Γ Δ _).symm d''), fun hd₁ hd' ↦ ?_⟩
    rw [hasBotMinorPremises_parrI] at hd'
    exact (hasBotMinorPremises_castContext _ d'').mpr (hd'' hd₁ hd')
  | _, _, .parrE (Γ := Γ₂) (Δ := Δ₂) (Θ := Θ₂) (φ := χ₁) (ψ := χ₂) d₂a d₂b d₂c, Δ, h => by
    match splitAddSingleton h with
    | Sum.inl ⟨ΓΔ', hΓΔ', hΔ⟩ =>
      match splitAddSingleton hΓΔ' with
      | Sum.inl ⟨Γ₂', hΓ₂', hΓΔ''⟩ =>
        obtain ⟨d₂a', hd₂a'⟩ := subsAux d₁ d₂a hΓ₂'
        have hctx : (Γ + Γ₂') + Δ₂ + Θ₂ = Γ + Δ := by
          rw [hΔ, hΓΔ'', add_assoc, add_assoc, add_assoc]
        refine ⟨castContext hctx (parrE d₂a' d₂b d₂c), fun hd₁ ⟨ha, hb, hc⟩ ↦ ?_⟩
        rw [hasBotMinorPremises_castContext]
        exact ⟨hd₂a' hd₁ ha, hb, hc⟩
      | Sum.inr ⟨Δ₂', hΔ₂', hΓΔ''⟩ =>
        have hb' : Δ₂ + {χ₁} = (Δ₂' + {χ₁}) + {φ} := by rw [hΔ₂', add_right_comm]
        obtain ⟨d₂b', hd₂b'⟩ := subsAux d₁ d₂b hb'
        have hctx : Γ₂ + (Γ + Δ₂') + Θ₂ = Γ + Δ := by
          rw [hΔ, hΓΔ'', add_left_comm Γ₂ Γ Δ₂', add_assoc]
        refine ⟨castContext hctx (parrE d₂a (castContext (add_assoc Γ Δ₂' _).symm d₂b') d₂c),
          fun hd₁ ⟨ha, hb, hc⟩ ↦ ?_⟩
        rw [hasBotMinorPremises_castContext, hasBotMinorPremises_parrE,
          hasBotMinorPremises_castContext]
        exact ⟨ha, hd₂b' hd₁ hb, hc⟩
    | Sum.inr ⟨Θ₂', hΘ₂', hΔ⟩ =>
      have hc' : Θ₂ + {χ₂} = (Θ₂' + {χ₂}) + {φ} := by rw [hΘ₂', add_right_comm]
      obtain ⟨d₂c', hd₂c'⟩ := subsAux d₁ d₂c hc'
      have hctx : Γ₂ + Δ₂ + (Γ + Θ₂') = Γ + Δ := by rw [hΔ, add_left_comm (Γ₂ + Δ₂) Γ Θ₂']
      refine ⟨castContext hctx (parrE d₂a d₂b (castContext (add_assoc Γ Θ₂' _).symm d₂c')),
        fun hd₁ ⟨ha, hb, hc⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext, hasBotMinorPremises_parrE,
        hasBotMinorPremises_castContext]
      exact ⟨ha, hb, hd₂c' hd₁ hc⟩
  | _, _, .ampI d₂a d₂b, Δ, h => by
    obtain ⟨d₂a', hd₂a'⟩ := subsAux d₁ d₂a h
    obtain ⟨d₂b', hd₂b'⟩ := subsAux d₁ d₂b h
    exact ⟨ampI d₂a' d₂b', fun hd₁ ⟨ha, hb⟩ ↦ ⟨hd₂a' hd₁ ha, hd₂b' hd₁ hb⟩⟩
  | _, _, .ampE₁ d', Δ, h => by
    obtain ⟨d'', hd''⟩ := subsAux d₁ d' h
    exact ⟨ampE₁ d'', fun hd₁ hd' ↦ hd'' hd₁ hd'⟩
  | _, _, .ampE₂ d', Δ, h => by
    obtain ⟨d'', hd''⟩ := subsAux d₁ d' h
    exact ⟨ampE₂ d'', fun hd₁ hd' ↦ hd'' hd₁ hd'⟩
  | _, _, .plusI₁ d', Δ, h => by
    obtain ⟨d'', hd''⟩ := subsAux d₁ d' h
    exact ⟨plusI₁ d'', fun hd₁ hd' ↦ hd'' hd₁ hd'⟩
  | _, _, .plusI₂ d', Δ, h => by
    obtain ⟨d'', hd''⟩ := subsAux d₁ d' h
    exact ⟨plusI₂ d'', fun hd₁ hd' ↦ hd'' hd₁ hd'⟩
  | _, _, .plusE (Γ := Γ₂) (Δ := Δ₂) (φ := χ₁) (ψ := χ₂) d₂a d₂b d₂c, Δ, h => by
    match splitAddSingleton h with
    | Sum.inl ⟨Γ₂', hΓ₂', hΔ⟩ =>
      obtain ⟨d₂a', hd₂a'⟩ := subsAux d₁ d₂a hΓ₂'
      have hctx : (Γ + Γ₂') + Δ₂ = Γ + Δ := by rw [hΔ, add_assoc]
      refine ⟨castContext hctx (plusE d₂a' d₂b d₂c), fun hd₁ ⟨hbot, ha, hb, hc⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext]
      exact ⟨hbot, hd₂a' hd₁ ha, hb, hc⟩
    | Sum.inr ⟨Δ₂', hΔ₂', hΔ⟩ =>
      have hb' : Δ₂ + {χ₁} = (Δ₂' + {χ₁}) + {φ} := by rw [hΔ₂', add_right_comm]
      have hc' : Δ₂ + {χ₂} = (Δ₂' + {χ₂}) + {φ} := by rw [hΔ₂', add_right_comm]
      obtain ⟨d₂b', hd₂b'⟩ := subsAux d₁ d₂b hb'
      obtain ⟨d₂c', hd₂c'⟩ := subsAux d₁ d₂c hc'
      have hctx : Γ₂ + (Γ + Δ₂') = Γ + Δ := by rw [hΔ, add_left_comm]
      refine ⟨castContext hctx (plusE d₂a
        (castContext (add_assoc Γ Δ₂' _).symm d₂b')
        (castContext (add_assoc Γ Δ₂' _).symm d₂c')),
        fun hd₁ ⟨hbot, ha, hb, hc⟩ ↦ ?_⟩
      rw [hasBotMinorPremises_castContext, hasBotMinorPremises_plusE,
        hasBotMinorPremises_castContext, hasBotMinorPremises_castContext]
      exact ⟨hbot, ha, hd₂b' hd₁ hb, hd₂c' hd₁ hc⟩

/-- Substitution admissibility (cut admissibility) for `MALLDeriv`: from `d₁ : MALLDeriv Γ φ` and
`d₂ : MALLDeriv (Δ + {φ}) ψ`, obtain a derivation of `MALLDeriv (Γ + Δ) ψ`. -/
noncomputable def subs {α : Type u} {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (d₁ : MALLDeriv Γ φ) (d₂ : MALLDeriv (Δ + {φ}) ψ) : MALLDeriv (Γ + Δ) ψ :=
  (subsAux d₁ d₂ rfl).val

/-- Substitution admissibility preserves `HasBotMinorPremises`. -/
theorem HasBotMinorPremises.subs {α : Type u} {Γ Δ : Multiset (MALLFormula α)}
    {φ ψ : MALLFormula α} {d₁ : MALLDeriv Γ φ} {d₂ : MALLDeriv (Δ + {φ}) ψ}
    (hd₁ : d₁.HasBotMinorPremises) (hd₂ : d₂.HasBotMinorPremises) :
    (d₁.subs d₂).HasBotMinorPremises :=
  (subsAux d₁ d₂ rfl).property hd₁ hd₂

end SubstitutionAux

end MALLDeriv

end LinearLogic

end

@[expose] public section

namespace LinearLogic

universe u

namespace MALLDeriv

/-! ### Example derivations -/

section Examples

variable {α : Type u}

/-- Commutativity of multiplicative conjunction: `\phi \otimes \psi \vdash \psi \otimes \phi`. -/
def tensorComm (φ ψ : MALLFormula α) : MALLDeriv {φ.tensor ψ} (ψ.tensor φ) :=
  have hctx : ({ψ} + {φ} : Multiset (MALLFormula α)) = 0 + {φ, ψ} := by
    rw [zero_add, Multiset.insert_eq_cons, ← Multiset.singleton_add, add_comm]
  castContext (add_zero _)
    (tensorE (ax (φ.tensor ψ)) (castContext hctx (tensorI (ax ψ) (ax φ))))

/-- Linear identity: `\vdash \phi \multimap \phi`. -/
def lolliSelf (φ : MALLFormula α) : MALLDeriv (0 : Multiset (MALLFormula α)) (φ.lolli φ) :=
  lolliI (castContext (zero_add {φ}).symm (ax φ))

/-- `MALLDeriv.lolliSelf` satisfies `HasBotMinorPremises`. -/
theorem hasBotMinorPremises_lolliSelf (φ : MALLFormula α) :
    (lolliSelf φ).HasBotMinorPremises := by
  simp [lolliSelf]

/-- Commutativity of additive conjunction: `\phi \with \psi \vdash \psi \with \phi`. -/
def ampComm (φ ψ : MALLFormula α) : MALLDeriv {φ.amp ψ} (ψ.amp φ) :=
  ampI (ampE₂ (ax (φ.amp ψ))) (ampE₁ (ax (φ.amp ψ)))

/-- `MALLDeriv.ampComm` satisfies `HasBotMinorPremises`. -/
theorem hasBotMinorPremises_ampComm (φ ψ : MALLFormula α) :
    (ampComm φ ψ).HasBotMinorPremises := by
  simp [ampComm]

/-- Commutativity of additive disjunction: `\phi \oplus \psi \vdash \psi \oplus \phi`. -/
def plusComm (φ ψ : MALLFormula α) : MALLDeriv {φ.plus ψ} (ψ.plus φ) :=
  castContext (add_zero _)
    (plusE (ax (φ.plus ψ))
      (castContext (zero_add {φ}).symm (plusI₂ (ax φ)))
      (castContext (zero_add {ψ}).symm (plusI₁ (ax ψ))))

/-- Commutativity of multiplicative disjunction: `\phi \parr \psi \vdash \psi \parr \phi`. -/
def parrComm (φ ψ : MALLFormula α) : MALLDeriv {φ.parr ψ} (ψ.parr φ) :=
  have hctx :
      ({φ.parr ψ} + {φ.neg} + {ψ.neg} : Multiset (MALLFormula α)) =
        {φ.parr ψ} + {ψ.neg, φ.neg} := by
    rw [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
  parrI (castContext hctx
    (parrE (ax (φ.parr ψ))
      (lolliE (ax φ.neg) (ax φ))
      (lolliE (ax ψ.neg) (ax ψ))))

/-- `MALLDeriv.parrComm` satisfies `HasBotMinorPremises`. -/
theorem hasBotMinorPremises_parrComm (φ ψ : MALLFormula α) :
    (parrComm φ ψ).HasBotMinorPremises := by
  rw [parrComm, hasBotMinorPremises_parrI, hasBotMinorPremises_castContext]
  simp [HasBotMinorPremises]

end Examples

end MALLDeriv

namespace MALLProves

variable {α : Type u}

/-- Double negation elimination `\phi^{\bot\bot} \vdash \phi` in `MALLProves`. -/
theorem dne (φ : MALLFormula α) : MALLProves {φ.neg.neg} φ :=
  ⟨MALLDeriv.dne φ⟩

/-- Substitution admissibility (cut admissibility) in `MALLProves`. -/
theorem subs {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : MALLProves Γ φ) (h₂ : MALLProves (Δ + {φ}) ψ) : MALLProves (Γ + Δ) ψ :=
  ⟨h₁.some.subs h₂.some⟩

/-- Commutativity of multiplicative conjunction in `MALLProves`. -/
theorem tensorComm (φ ψ : MALLFormula α) : MALLProves {φ.tensor ψ} (ψ.tensor φ) :=
  ⟨MALLDeriv.tensorComm φ ψ⟩

end MALLProves

end LinearLogic
