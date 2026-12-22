/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ManyValued.WeakKleene.Defs

import Mathlib.Order.Zorn

/-!
# Petrukhin Natural Deduction, Compactness, and Strong Completeness for Weak Kleene Logic

This module establishes paracomplete variable containment, Petrukhin's natural deduction system,
cut-free equivalence, syntactic and semantic compactness, general Zorn–Lindenbaum extension,
canonical-valuation strong completeness, and the bijection between three-valued valuations and
maximal consistent sets for propositional Bochvar–Kleene Weak Kleene logic over an arbitrary
propositional-variable carrier `P : Type u`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `WeakKleeneFormula.Derives`, `WeakKleeneFormula.DerivesCutFree`: Petrukhin's natural deduction
  calculus (with and without structural cut `subst`).
- `WeakKleeneFormula.IsInconsistent`, `WeakKleeneFormula.IsConsistent`,
  `WeakKleeneFormula.IsMCS`: syntactic inconsistency, consistency, and three-branch disjunctively
  saturated maximal consistent sets.
- `WeakKleeneFormula.canonicalValuation`: canonical three-valued valuation `P → Kleene3` attached
  to a formula set `Δ`.
- `WeakKleeneFormula.truthSetOfValuation`, `WeakKleeneFormula.valuationEquivMCS`: truth set of
  a valuation and canonical bijection `(P → Kleene3) ≃ {Δ // IsMCS Δ}` when `P` is nonempty.

## Main results

- `WeakKleeneFormula.varSet_subset_iUnion_of_entails`,
  `WeakKleeneFormula.entails_or_neg_self_of_self`,
  `WeakKleeneFormula.entails_or_neg_self_of_neg`,
  `WeakKleeneFormula.entails_or_of_left_of_defined_right`,
  `WeakKleeneFormula.not_entails_or_of_ne`, `WeakKleeneFormula.not_entails_or_neg_of_ne`:
  paracomplete variable containment, definedness entailments, and invalidity of classical
  disjunction introduction and excluded middle from unrelated premises.
- `WeakKleeneFormula.DerivesCutFree.subst`, `WeakKleeneFormula.derives_iff_derivesCutFree`,
  `WeakKleeneFormula.derives_iff_exists_finset`, `WeakKleeneFormula.exists_isMCS_superset`: cut
  admissibility, syntactic compactness, and Zorn–Lindenbaum extension for arbitrary `P : Type u`.
- `WeakKleeneFormula.Derives.entails`,
  `WeakKleeneFormula.IsMCS.eval_canonicalValuation_eq_trueVal_iff_and_neg`,
  `WeakKleeneFormula.IsMCS.satisfies_canonicalValuation_iff`,
  `WeakKleeneFormula.derives_iff_entails`, `WeakKleeneFormula.entails_iff_exists_finset`,
  `WeakKleeneFormula.isConsistent_iff_exists_satisfies`,
  `WeakKleeneFormula.exists_satisfies_iff_forall_finset`,
  `WeakKleeneFormula.not_derives_empty`: soundness, canonical Truth Lemma, strong completeness,
  semantic compactness, and absence of empty-premise theorems.
- `WeakKleeneFormula.isMCS_truthSetOfValuation`,
  `WeakKleeneFormula.truthSetOfValuation_const_undef`,
  `WeakKleeneFormula.isMCS_empty`: mutual inversion between valuations and maximal consistent sets,
  identifying `∅` as the truth set of the constant `undef` valuation.

## References

- D. A. Bochvar and M. Bergmann, "On a three-valued logical calculus and its application to the
  analysis of the paradoxes of the classical extended functional calculus", *History and Philosophy
  of Logic* (1981), `doi:10.1080/01445348108837023`.
- S. Bonzio, J. Gil-Férez, F. Paoli, and L. Peruzzi, "On Paraconsistent Weak Kleene Logic:
  Axiomatisation and Algebraic Analysis", *Studia Logica* (2016),
  `doi:10.1007/s11225-016-9689-5`.
- Y. Petrukhin, "The Natural Deduction Systems for the Three-Valued Nonsense Logics Z and E",
  *Moscow University Mathematics Bulletin* (2018), `doi:10.3103/s0027132218010059`.
- R. Ciuni, T. M. Ferguson, and D. Szmuc, *Logics of Variable Inclusion*, Trends in Logic,
  Springer, 2022, `doi:10.1007/978-3-031-04297-3`.

## Tags

weak kleene logic, natural deduction, cut elimination, lindenbaum lemma, strong completeness
-/

public section

universe u

namespace WeakKleeneFormula

variable {P : Type u}

/-! ### Paracomplete Variable Containment and Invalid Classical Rules -/

/-- Paracomplete variable containment for Weak Kleene semantic entailment: if a premise set `Γ` is
satisfiable and `Entails Γ A`, then every variable occurring in `A` occurs in at least one formula
of `Γ`. -/
theorem varSet_subset_iUnion_of_entails {Γ : Set (WeakKleeneFormula P)}
    {A : WeakKleeneFormula P} (hsat : ∃ V : P → Kleene3, ∀ C ∈ Γ, C.Satisfies V)
    (hent : Entails Γ A) : A.varSet ⊆ ⋃ C ∈ Γ, C.varSet := by
  classical
  rcases hsat with ⟨V, hV⟩
  intro p₀ hp₀
  by_contra hp₀_not
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hp₀_not
  let V' : P → Kleene3 := fun r ↦ if r = p₀ then .undef else V r
  have hV' : ∀ C ∈ Γ, C.Satisfies V' := fun C hC ↦ by
    have heq : C.eval V' = C.eval V := eval_congr fun r hr ↦
      ite_eq_right_iff.mpr fun hrp₀ ↦ False.elim (hp₀_not C hC (hrp₀ ▸ hr))
    rw [satisfies_iff, heq, ← satisfies_iff]; exact hV C hC
  have hA_true : A.eval V' = .trueVal := satisfies_iff.mp (entails_iff.mp hent V' hV')
  have hA_undef : A.eval V' = .undef := eval_eq_undef_iff.mpr ⟨p₀, hp₀, by simp [V']⟩
  exact absurd (hA_true.symm.trans hA_undef) nofun

/-- In Weak Kleene logic, `{A}` semantically entails the definedness witness `A.or A.neg`. -/
theorem entails_or_neg_self_of_self (A : WeakKleeneFormula P) : Entails {A} (A.or A.neg) :=
  entails_iff.mpr fun V hV ↦ satisfies_or_neg_self_iff.mpr
    (by rw [satisfies_iff.mp (hV A rfl)]; decide)

/-- In Weak Kleene logic, `{A.neg}` semantically entails the definedness witness `A.or A.neg`. -/
theorem entails_or_neg_self_of_neg (A : WeakKleeneFormula P) : Entails {A.neg} (A.or A.neg) :=
  entails_iff.mpr fun V hV ↦ satisfies_or_neg_self_iff.mpr
    (by rw [satisfies_neg_iff.mp (hV A.neg rfl)]; decide)

/-- Guarded disjunction introduction in Weak Kleene semantics: `{A, B.or B.neg}` entails `A.or B`,
since `B.or B.neg` witnesses that `B` is defined. -/
theorem entails_or_of_left_of_defined_right (A B : WeakKleeneFormula P) :
    Entails {A, B.or B.neg} (A.or B) := by
  rw [entails_iff]; intro V hV
  have hA : A.Satisfies V := hV A (Set.mem_insert _ _)
  have hA_def : A.eval V ≠ .undef := by rw [satisfies_iff.mp hA]; decide
  have hB_def : B.eval V ≠ .undef :=
    satisfies_or_neg_self_iff.mp (hV (B.or B.neg) (Set.mem_insert_of_mem _ rfl))
  exact satisfies_or.mpr ⟨hA_def, hB_def, Or.inl hA⟩

/-- Classical unconditional disjunction introduction fails in Weak Kleene logic: for distinct atoms
`p ≠ q`, `{var p}` does not entail `(var p).or (var q)`. -/
theorem not_entails_or_of_ne {p q : P} (hpq : p ≠ q) :
    ¬ Entails {var p} ((var p).or (var q)) := by
  classical
  intro hent
  let V₀ : P → Kleene3 := fun r ↦ if r = p then .trueVal else .undef
  have hp : (var p).Satisfies V₀ := satisfies_var.mpr (by simp [V₀])
  have hor : ((var p).or (var q)).Satisfies V₀ :=
    entails_iff.mp hent V₀ fun B hB ↦ hB.symm ▸ hp
  rw [satisfies_iff, eval_or, eval_var, eval_var] at hor
  have hq : V₀ q = .undef := by simp [V₀, hpq.symm]
  rw [hq, Kleene3.wkOr_undef_right] at hor
  exact absurd hor nofun

/-- Excluded middle for an unrelated atom fails in Weak Kleene logic: for distinct atoms `p ≠ q`,
`{var p}` does not entail `(var q).or (var q).neg`. -/
theorem not_entails_or_neg_of_ne {p q : P} (hpq : p ≠ q) :
    ¬ Entails {var p} ((var q).or (var q).neg) := by
  classical
  intro hent
  let V₀ : P → Kleene3 := fun r ↦ if r = p then .trueVal else .undef
  have hp : (var p).Satisfies V₀ := satisfies_var.mpr (by simp [V₀])
  have hqm : ((var q).or (var q).neg).Satisfies V₀ :=
    entails_iff.mp hent V₀ fun B hB ↦ hB.symm ▸ hp
  exact satisfies_or_neg_self_iff.mp hqm (by simp [V₀, hpq.symm])

/-! ### Petrukhin Natural Deduction Calculus, Consistency, and Maximal Consistent Sets -/

/-- Petrukhin's natural deduction relation $\Gamma \vdash_{\mathrm{wK}} A$ for Weak Kleene logic,
generated by assumption (`hyp`), simultaneous assumption-grafting (`subst`), explosion (`efq`),
double-negation introduction and elimination (`notNotI`, `notNotE`), three conjunction-guarded
disjunction introductions (`orI1`, `orI2`, `orI3`), three-branch disjunction elimination (`orE`),
conjunction introduction and eliminations (`andI`, `andE1`, `andE2`), and De Morgan rules for
negated disjunctions and conjunctions (`notOrI`, `notOrE`, `notAndI`, `notAndE`). -/
inductive Derives : Set (WeakKleeneFormula P) → WeakKleeneFormula P → Prop where
  /-- Assumption rule: any formula `A ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ A} (h : A ∈ Γ) : Derives Γ A
  /-- Simultaneous assumption-grafting (structural cut): if `Δ` derives `B` and `Γ` derives every
  formula in `Δ`, then `Γ` derives `B`. -/
  | subst {Γ Δ B} (hΔ : Derives Δ B) (hΓ : ∀ C ∈ Δ, Derives Γ C) : Derives Γ B
  /-- Explosion (`EFQ`): from `A` and `¬A`, derive any formula `B`. -/
  | efq {Γ} {A B : WeakKleeneFormula P} (h : Derives Γ A) (hn : Derives Γ A.neg) : Derives Γ B
  /-- Double-negation introduction (`¬¬I`): from `A`, derive `¬¬A`. -/
  | notNotI {Γ} {A : WeakKleeneFormula P} (h : Derives Γ A) : Derives Γ A.neg.neg
  /-- Double-negation elimination (`¬¬E`): from `¬¬A`, derive `A`. -/
  | notNotE {Γ} {A : WeakKleeneFormula P} (h : Derives Γ A.neg.neg) : Derives Γ A
  /-- First guarded disjunction introduction (`∨I₁`): from `¬A ∧ B`, derive `A ∨ B`. -/
  | orI1 {Γ} {A B : WeakKleeneFormula P} (h : Derives Γ (A.neg.and B)) : Derives Γ (A.or B)
  /-- Second guarded disjunction introduction (`∨I₂`): from `A ∧ ¬B`, derive `A ∨ B`. -/
  | orI2 {Γ} {A B : WeakKleeneFormula P} (h : Derives Γ (A.and B.neg)) : Derives Γ (A.or B)
  /-- Third guarded disjunction introduction (`∨I₃`): from `A ∧ B`, derive `A ∨ B`. -/
  | orI3 {Γ} {A B : WeakKleeneFormula P} (h : Derives Γ (A.and B)) : Derives Γ (A.or B)
  /-- Three-branch disjunction elimination (`∨E`): from `A ∨ B` and derivations of `C` under each
  definedness-preserving disjunctive case `A ∧ B`, `A ∧ ¬B`, and `¬A ∧ B`, derive `C`. -/
  | orE {Γ} {A B C : WeakKleeneFormula P} (hor : Derives Γ (A.or B))
      (h₁ : Derives (insert (A.and B) Γ) C) (h₂ : Derives (insert (A.and B.neg) Γ) C)
      (h₃ : Derives (insert (A.neg.and B) Γ) C) : Derives Γ C
  /-- Conjunction introduction (`∧I`): from `A` and `B`, derive `A ∧ B`. -/
  | andI {Γ} {A B : WeakKleeneFormula P} (hA : Derives Γ A) (hB : Derives Γ B) : Derives Γ (A.and B)
  /-- Left conjunction elimination (`∧E₁`): from `A ∧ B`, derive `A`. -/
  | andE1 {Γ} {A B : WeakKleeneFormula P} (h : Derives Γ (A.and B)) : Derives Γ A
  /-- Right conjunction elimination (`∧E₂`): from `A ∧ B`, derive `B`. -/
  | andE2 {Γ} {A B : WeakKleeneFormula P} (h : Derives Γ (A.and B)) : Derives Γ B
  /-- Negated disjunction introduction (`¬∨I`): from `¬A ∧ ¬B`, derive `¬(A ∨ B)`. -/
  | notOrI {Γ} {A B : WeakKleeneFormula P}
      (h : Derives Γ (A.neg.and B.neg)) : Derives Γ (A.or B).neg
  /-- Negated disjunction elimination (`¬∨E`): from `¬(A ∨ B)`, derive `¬A ∧ ¬B`. -/
  | notOrE {Γ} {A B : WeakKleeneFormula P}
      (h : Derives Γ (A.or B).neg) : Derives Γ (A.neg.and B.neg)
  /-- Negated conjunction introduction (`¬∧I`): from `¬A ∨ ¬B`, derive `¬(A ∧ B)`. -/
  | notAndI {Γ} {A B : WeakKleeneFormula P}
      (h : Derives Γ (A.neg.or B.neg)) : Derives Γ (A.and B).neg
  /-- Negated conjunction elimination (`¬∧E`): from `¬(A ∧ B)`, derive `¬A ∨ ¬B`. -/
  | notAndE {Γ} {A B : WeakKleeneFormula P}
      (h : Derives Γ (A.and B).neg) : Derives Γ (A.neg.or B.neg)

/-- Cut-free presentation $\Gamma \vdash_{\mathrm{cf}} A$ of Petrukhin's natural deduction calculus
for Weak Kleene logic, generated by `hyp` and the logical introduction, elimination,
double-negation, De Morgan, and explosion rules while omitting structural `subst`. -/
inductive DerivesCutFree : Set (WeakKleeneFormula P) → WeakKleeneFormula P → Prop where
  /-- Assumption rule: any formula `A ∈ Γ` is cut-free derivable from `Γ`. -/
  | hyp {Γ A} (h : A ∈ Γ) : DerivesCutFree Γ A
  /-- Explosion (`EFQ`): from `A` and `¬A`, derive any formula `B`. -/
  | efq {Γ} {A B : WeakKleeneFormula P}
      (h : DerivesCutFree Γ A) (hn : DerivesCutFree Γ A.neg) : DerivesCutFree Γ B
  /-- Double-negation introduction (`¬¬I`): from `A`, derive `¬¬A`. -/
  | notNotI {Γ} {A : WeakKleeneFormula P} (h : DerivesCutFree Γ A) : DerivesCutFree Γ A.neg.neg
  /-- Double-negation elimination (`¬¬E`): from `¬¬A`, derive `A`. -/
  | notNotE {Γ} {A : WeakKleeneFormula P} (h : DerivesCutFree Γ A.neg.neg) : DerivesCutFree Γ A
  /-- First guarded disjunction introduction (`∨I₁`): from `¬A ∧ B`, derive `A ∨ B`. -/
  | orI1 {Γ} {A B : WeakKleeneFormula P}
      (h : DerivesCutFree Γ (A.neg.and B)) : DerivesCutFree Γ (A.or B)
  /-- Second guarded disjunction introduction (`∨I₂`): from `A ∧ ¬B`, derive `A ∨ B`. -/
  | orI2 {Γ} {A B : WeakKleeneFormula P}
      (h : DerivesCutFree Γ (A.and B.neg)) : DerivesCutFree Γ (A.or B)
  /-- Third guarded disjunction introduction (`∨I₃`): from `A ∧ B`, derive `A ∨ B`. -/
  | orI3 {Γ} {A B : WeakKleeneFormula P}
      (h : DerivesCutFree Γ (A.and B)) : DerivesCutFree Γ (A.or B)
  /-- Three-branch disjunction elimination (`∨E`). -/
  | orE {Γ} {A B C : WeakKleeneFormula P} (hor : DerivesCutFree Γ (A.or B))
      (h₁ : DerivesCutFree (insert (A.and B) Γ) C) (h₂ : DerivesCutFree (insert (A.and B.neg) Γ) C)
      (h₃ : DerivesCutFree (insert (A.neg.and B) Γ) C) : DerivesCutFree Γ C
  /-- Conjunction introduction (`∧I`): from `A` and `B`, derive `A ∧ B`. -/
  | andI {Γ} {A B : WeakKleeneFormula P}
      (hA : DerivesCutFree Γ A) (hB : DerivesCutFree Γ B) : DerivesCutFree Γ (A.and B)
  /-- Left conjunction elimination (`∧E₁`): from `A ∧ B`, derive `A`. -/
  | andE1 {Γ} {A B : WeakKleeneFormula P} (h : DerivesCutFree Γ (A.and B)) : DerivesCutFree Γ A
  /-- Right conjunction elimination (`∧E₂`): from `A ∧ B`, derive `B`. -/
  | andE2 {Γ} {A B : WeakKleeneFormula P} (h : DerivesCutFree Γ (A.and B)) : DerivesCutFree Γ B
  /-- Negated disjunction introduction (`¬∨I`): from `¬A ∧ ¬B`, derive `¬(A ∨ B)`. -/
  | notOrI {Γ} {A B : WeakKleeneFormula P}
      (h : DerivesCutFree Γ (A.neg.and B.neg)) : DerivesCutFree Γ (A.or B).neg
  /-- Negated disjunction elimination (`¬∨E`): from `¬(A ∨ B)`, derive `¬A ∧ ¬B`. -/
  | notOrE {Γ} {A B : WeakKleeneFormula P}
      (h : DerivesCutFree Γ (A.or B).neg) : DerivesCutFree Γ (A.neg.and B.neg)
  /-- Negated conjunction introduction (`¬∧I`): from `¬A ∨ ¬B`, derive `¬(A ∧ B)`. -/
  | notAndI {Γ} {A B : WeakKleeneFormula P}
      (h : DerivesCutFree Γ (A.neg.or B.neg)) : DerivesCutFree Γ (A.and B).neg
  /-- Negated conjunction elimination (`¬∧E`): from `¬(A ∧ B)`, derive `¬A ∨ ¬B`. -/
  | notAndE {Γ} {A B : WeakKleeneFormula P}
      (h : DerivesCutFree Γ (A.and B).neg) : DerivesCutFree Γ (A.neg.or B.neg)

/-- A theory `Γ` is syntactically inconsistent in Petrukhin's Weak Kleene calculus if it derives
every formula in `WeakKleeneFormula P`. -/
@[expose] def IsInconsistent (Γ : Set (WeakKleeneFormula P)) : Prop := ∀ A, Derives Γ A

/-- Definitional unfolding of `WeakKleeneFormula.IsInconsistent`. -/
lemma isInconsistent_def (Γ : Set (WeakKleeneFormula P)) :
    IsInconsistent Γ = ∀ A, Derives Γ A := rfl

/-- Characterization of `WeakKleeneFormula.IsInconsistent`. -/
theorem isInconsistent_iff {Γ : Set (WeakKleeneFormula P)} :
    IsInconsistent Γ ↔ ∀ A, Derives Γ A := Iff.rfl

/-- A theory `Γ` is syntactically consistent in Petrukhin's Weak Kleene calculus if it is not
syntactically inconsistent (equivalently, some formula is not derivable from `Γ`). -/
@[expose] def IsConsistent (Γ : Set (WeakKleeneFormula P)) : Prop := ¬ IsInconsistent Γ

/-- Definitional unfolding of `WeakKleeneFormula.IsConsistent`. -/
lemma isConsistent_def (Γ : Set (WeakKleeneFormula P)) :
    IsConsistent Γ = ¬ IsInconsistent Γ := rfl

/-- Characterization of `WeakKleeneFormula.IsConsistent` as `¬ IsInconsistent Γ`. -/
@[grind =] theorem isConsistent_iff {Γ : Set (WeakKleeneFormula P)} :
    IsConsistent Γ ↔ ¬ IsInconsistent Γ := Iff.rfl

/-- `Γ` is syntactically consistent iff some formula `A` is unprovable from `Γ`. -/
theorem isConsistent_iff_exists_not_derives {Γ : Set (WeakKleeneFormula P)} :
    IsConsistent Γ ↔ ∃ A, ¬ Derives Γ A := by
  rw [isConsistent_iff, isInconsistent_iff]; push Not; rfl

/-- A set of formulas `Δ` is a maximal consistent set (`IsMCS`) for Petrukhin's Weak Kleene
calculus if it is syntactically consistent, deductively closed under `Derives`, and satisfies
three-branch disjunctive saturation: whenever `A.or B ∈ Δ`, at least one of `A.and B`,
`A.and B.neg`, or `A.neg.and B` belongs to `Δ`. -/
@[expose] def IsMCS (Δ : Set (WeakKleeneFormula P)) : Prop :=
  IsConsistent Δ ∧ (∀ A, Derives Δ A → A ∈ Δ) ∧
    ∀ A B : WeakKleeneFormula P, A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ

/-- Definitional unfolding of `WeakKleeneFormula.IsMCS`. -/
lemma isMCS_def (Δ : Set (WeakKleeneFormula P)) :
    IsMCS Δ = (IsConsistent Δ ∧ (∀ A, Derives Δ A → A ∈ Δ) ∧
      ∀ A B : WeakKleeneFormula P,
        A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ) := rfl

/-- Unfolded characterization of `WeakKleeneFormula.IsMCS`. -/
@[grind =] theorem isMCS_iff {Δ : Set (WeakKleeneFormula P)} :
    IsMCS Δ ↔ IsConsistent Δ ∧ (∀ A, Derives Δ A → A ∈ Δ) ∧
      ∀ A B : WeakKleeneFormula P,
        A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ := Iff.rfl

/-- Every maximal consistent set `Δ` is syntactically consistent. -/
theorem IsMCS.isConsistent {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ) : IsConsistent Δ :=
  hΔ.1

/-- Every maximal consistent set `Δ` is deductively closed under `Derives`. -/
theorem IsMCS.mem_of_derives {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ)
    {A : WeakKleeneFormula P} (h : Derives Δ A) : A ∈ Δ := hΔ.2.1 A h

/-- Three-branch disjunctive saturation of a maximal consistent set `Δ`. -/
theorem IsMCS.or_mem_cases {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ)
    {A B : WeakKleeneFormula P} (h : A.or B ∈ Δ) :
    A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ := hΔ.2.2 A B h

/-- Mutual exclusion of `A ∈ Δ` and `A.neg ∈ Δ` in any maximal consistent set `Δ`. -/
theorem IsMCS.not_mem_and_neg_mem {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ)
    (A : WeakKleeneFormula P) : ¬ (A ∈ Δ ∧ A.neg ∈ Δ) := fun ⟨hA, hnA⟩ ↦
  isConsistent_iff.mp hΔ.isConsistent (isInconsistent_iff.mpr fun _ ↦ .efq (.hyp hA) (.hyp hnA))

/-! ### Cut-Free Equivalence, Syntactic Compactness, and General Lindenbaum Extension -/

/-- Monotonicity of cut-free Petrukhin derivability `DerivesCutFree` under premise inclusion. -/
theorem DerivesCutFree.mono {Γ Δ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (hsub : Γ ⊆ Δ) (h : DerivesCutFree Γ A) : DerivesCutFree Δ A := by
  induction h generalizing Δ with
  | hyp hA => exact .hyp (hsub hA)
  | efq _ _ ih₁ ih₂ => exact .efq (ih₁ hsub) (ih₂ hsub)
  | notNotI _ ih => exact .notNotI (ih hsub)
  | notNotE _ ih => exact .notNotE (ih hsub)
  | orI1 _ ih => exact .orI1 (ih hsub)
  | orI2 _ ih => exact .orI2 (ih hsub)
  | orI3 _ ih => exact .orI3 (ih hsub)
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    exact .orE (ih₀ hsub) (ih₁ (Set.insert_subset_insert hsub))
      (ih₂ (Set.insert_subset_insert hsub)) (ih₃ (Set.insert_subset_insert hsub))
  | andI _ _ ih₁ ih₂ => exact .andI (ih₁ hsub) (ih₂ hsub)
  | andE1 _ ih => exact .andE1 (ih hsub)
  | andE2 _ ih => exact .andE2 (ih hsub)
  | notOrI _ ih => exact .notOrI (ih hsub)
  | notOrE _ ih => exact .notOrE (ih hsub)
  | notAndI _ ih => exact .notAndI (ih hsub)
  | notAndE _ ih => exact .notAndE (ih hsub)

/-- Admissibility of simultaneous assumption-grafting (`subst`) in the cut-free natural deduction
presentation `DerivesCutFree`. -/
theorem DerivesCutFree.subst {Γ Δ : Set (WeakKleeneFormula P)} {B : WeakKleeneFormula P}
    (hΔ : DerivesCutFree Δ B) (hΓ : ∀ C ∈ Δ, DerivesCutFree Γ C) : DerivesCutFree Γ B := by
  induction hΔ generalizing Γ with
  | hyp hC => exact hΓ _ hC
  | efq _ _ ih₁ ih₂ => exact .efq (ih₁ hΓ) (ih₂ hΓ)
  | notNotI _ ih => exact .notNotI (ih hΓ)
  | notNotE _ ih => exact .notNotE (ih hΓ)
  | orI1 _ ih => exact .orI1 (ih hΓ)
  | orI2 _ ih => exact .orI2 (ih hΓ)
  | orI3 _ ih => exact .orI3 (ih hΓ)
  | @orE Δ' _ _ _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    have lift (H : WeakKleeneFormula P) : ∀ C ∈ insert H Δ', DerivesCutFree (insert H Γ) C := by
      intro C hC
      rcases Set.mem_insert_iff.mp hC with rfl | hCΔ
      · exact .hyp (Set.mem_insert C Γ)
      · exact (hΓ C hCΔ).mono (Set.subset_insert H Γ)
    exact .orE (ih₀ hΓ) (ih₁ (lift _)) (ih₂ (lift _)) (ih₃ (lift _))
  | andI _ _ ih₁ ih₂ => exact .andI (ih₁ hΓ) (ih₂ hΓ)
  | andE1 _ ih => exact .andE1 (ih hΓ)
  | andE2 _ ih => exact .andE2 (ih hΓ)
  | notOrI _ ih => exact .notOrI (ih hΓ)
  | notOrE _ ih => exact .notOrE (ih hΓ)
  | notAndI _ ih => exact .notAndI (ih hΓ)
  | notAndE _ ih => exact .notAndE (ih hΓ)

/-- Every cut-free derivation `DerivesCutFree Γ A` embeds into `Derives Γ A`. -/
theorem DerivesCutFree.derives {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : DerivesCutFree Γ A) : Derives Γ A := by
  induction h with
  | hyp hA => exact .hyp hA
  | efq _ _ ih₁ ih₂ => exact .efq ih₁ ih₂
  | notNotI _ ih => exact .notNotI ih
  | notNotE _ ih => exact .notNotE ih
  | orI1 _ ih => exact .orI1 ih
  | orI2 _ ih => exact .orI2 ih
  | orI3 _ ih => exact .orI3 ih
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ => exact .orE ih₀ ih₁ ih₂ ih₃
  | andI _ _ ih₁ ih₂ => exact .andI ih₁ ih₂
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | notOrI _ ih => exact .notOrI ih
  | notOrE _ ih => exact .notOrE ih
  | notAndI _ ih => exact .notAndI ih
  | notAndE _ ih => exact .notAndE ih

/-- Cut elimination for Petrukhin's natural deduction calculus: every derivation `Derives Γ A`
translates to a cut-free derivation `DerivesCutFree Γ A`. -/
theorem Derives.derivesCutFree {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : Derives Γ A) : DerivesCutFree Γ A := by
  induction h with
  | hyp hA => exact .hyp hA
  | subst _ _ ihΔ ihΓ => exact ihΔ.subst ihΓ
  | efq _ _ ih₁ ih₂ => exact .efq ih₁ ih₂
  | notNotI _ ih => exact .notNotI ih
  | notNotE _ ih => exact .notNotE ih
  | orI1 _ ih => exact .orI1 ih
  | orI2 _ ih => exact .orI2 ih
  | orI3 _ ih => exact .orI3 ih
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ => exact .orE ih₀ ih₁ ih₂ ih₃
  | andI _ _ ih₁ ih₂ => exact .andI ih₁ ih₂
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | notOrI _ ih => exact .notOrI ih
  | notOrE _ ih => exact .notOrE ih
  | notAndI _ ih => exact .notAndI ih
  | notAndE _ ih => exact .notAndE ih

/-- Equivalence of Petrukhin's natural deduction calculus `Derives` with its cut-free presentation
`DerivesCutFree`. -/
theorem derives_iff_derivesCutFree {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P} :
    Derives Γ A ↔ DerivesCutFree Γ A := ⟨Derives.derivesCutFree, DerivesCutFree.derives⟩

/-- Monotonicity of Petrukhin derivability `Derives` under premise inclusion. -/
theorem Derives.mono {Γ Δ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (hsub : Γ ⊆ Δ) (h : Derives Γ A) : Derives Δ A :=
  .subst h fun _ hC ↦ .hyp (hsub hC)

/-- Single-formula cut rule for `Derives`: if `Derives Γ A` and `Derives (insert A Γ) B`, then
`Derives Γ B`. -/
theorem Derives.cut_insert {Γ : Set (WeakKleeneFormula P)} {A B : WeakKleeneFormula P}
    (hA : Derives Γ A) (hB : Derives (insert A Γ) B) : Derives Γ B :=
  .subst hB fun _ hC ↦ (Set.mem_insert_iff.mp hC).elim (fun hEq ↦ hEq ▸ hA) .hyp

/-- Consequence-closure idempotence for `Derives`: deriving `A` from `{B | Derives Γ B}` is
equivalent to deriving `A` directly from `Γ`. -/
theorem derives_setOf_derives_iff {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P} :
    Derives {B | Derives Γ B} A ↔ Derives Γ A :=
  ⟨fun h ↦ .subst h fun _ hC ↦ hC, fun h ↦ .hyp h⟩

private lemma coe_erase_subset_of_subset_insert [DecidableEq (WeakKleeneFormula P)]
    {T : Finset (WeakKleeneFormula P)} {Γ : Set (WeakKleeneFormula P)}
    {H : WeakKleeneFormula P} (h : (↑T : Set (WeakKleeneFormula P)) ⊆ insert H Γ) :
    (↑(T.erase H) : Set (WeakKleeneFormula P)) ⊆ Γ := fun _ hx ↦
  let ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
  (Set.mem_insert_iff.mp (h hxT)).resolve_left hne

private lemma coe_subset_insert_of_erase_subset [DecidableEq (WeakKleeneFormula P)]
    {T Γ₀ : Finset (WeakKleeneFormula P)} {H : WeakKleeneFormula P}
    (h : (↑(T.erase H) : Set (WeakKleeneFormula P)) ⊆ (↑Γ₀ : Set (WeakKleeneFormula P))) :
    (↑T : Set (WeakKleeneFormula P)) ⊆ insert H (↑Γ₀ : Set (WeakKleeneFormula P)) := by
  intro x hx
  rcases eq_or_ne x H with rfl | hxH
  · exact Set.mem_insert x _
  · exact Set.mem_insert_of_mem H (h (Finset.mem_erase.mpr ⟨hxH, hx⟩))

private lemma derivesCutFree_exists_finset {Γ : Set (WeakKleeneFormula P)}
    {A : WeakKleeneFormula P} (h : DerivesCutFree Γ A) :
    ∃ Γ₀ : Finset (WeakKleeneFormula P),
      (↑Γ₀ : Set (WeakKleeneFormula P)) ⊆ Γ ∧ Derives (↑Γ₀) A := by
  classical
  induction h with
  | @hyp _ B hB => exact ⟨{B}, by simpa using hB, .hyp (by simp)⟩
  | efq _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, h₁, d₁⟩; rcases ih₂ with ⟨Γ₂, h₂, d₂⟩
    exact ⟨Γ₁ ∪ Γ₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂,
      .efq (d₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left))
        (d₂.mono (by rw [Finset.coe_union]; exact Set.subset_union_right))⟩
  | notNotI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotI d₀⟩
  | notNotE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotE d₀⟩
  | orI1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI1 d₀⟩
  | orI2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI2 d₀⟩
  | orI3 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI3 d₀⟩
  | @orE Γ' A' B' _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    rcases ih₀ with ⟨T₀, hT₀, d₀⟩; rcases ih₁ with ⟨T₁, hT₁, d₁⟩
    rcases ih₂ with ⟨T₂, hT₂, d₂⟩; rcases ih₃ with ⟨T₃, hT₃, d₃⟩
    let E₁ := T₁.erase (A'.and B')
    let E₂ := T₂.erase (A'.and B'.neg)
    let E₃ := T₃.erase (A'.neg.and B')
    let Γ₀ := T₀ ∪ (E₁ ∪ (E₂ ∪ E₃))
    have hΓ₀ : (↑Γ₀ : Set (WeakKleeneFormula P)) ⊆ Γ' := by
      simp only [Γ₀, Finset.coe_union]
      exact Set.union_subset hT₀ (Set.union_subset (coe_erase_subset_of_subset_insert hT₁)
        (Set.union_subset (coe_erase_subset_of_subset_insert hT₂)
          (coe_erase_subset_of_subset_insert hT₃)))
    have hsub₀ : (↑T₀ : Set (WeakKleeneFormula P)) ⊆ ↑Γ₀ := by
      simp only [Γ₀, Finset.coe_union]; exact Set.subset_union_left
    have hsub₁ : (↑E₁ : Set (WeakKleeneFormula P)) ⊆ ↑Γ₀ := by
      simp only [Γ₀, Finset.coe_union]; exact Set.subset_union_left.trans Set.subset_union_right
    have hsub₂ : (↑E₂ : Set (WeakKleeneFormula P)) ⊆ ↑Γ₀ := by
      simp only [Γ₀, Finset.coe_union]
      exact Set.subset_union_left.trans (Set.subset_union_right.trans Set.subset_union_right)
    have hsub₃ : (↑E₃ : Set (WeakKleeneFormula P)) ⊆ ↑Γ₀ := by
      simp only [Γ₀, Finset.coe_union]
      exact Set.subset_union_right.trans (Set.subset_union_right.trans Set.subset_union_right)
    exact ⟨Γ₀, hΓ₀, .orE (d₀.mono hsub₀)
      (d₁.mono (coe_subset_insert_of_erase_subset hsub₁))
      (d₂.mono (coe_subset_insert_of_erase_subset hsub₂))
      (d₃.mono (coe_subset_insert_of_erase_subset hsub₃))⟩
  | andI _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, h₁, d₁⟩; rcases ih₂ with ⟨Γ₂, h₂, d₂⟩
    exact ⟨Γ₁ ∪ Γ₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂,
      .andI (d₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left))
        (d₂.mono (by rw [Finset.coe_union]; exact Set.subset_union_right))⟩
  | andE1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE1 d₀⟩
  | andE2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE2 d₀⟩
  | notOrI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrI d₀⟩
  | notOrE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrE d₀⟩
  | notAndI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndI d₀⟩
  | notAndE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndE d₀⟩

/-- Syntactic compactness of Petrukhin's Weak Kleene natural deduction calculus: `Derives Γ A` holds
if and only if `Derives (↑Γ₀) A` holds for some finite subset `Γ₀ ⊆ Γ`. -/
theorem derives_iff_exists_finset {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P} :
    Derives Γ A ↔
      ∃ Γ₀ : Finset (WeakKleeneFormula P),
        (↑Γ₀ : Set (WeakKleeneFormula P)) ⊆ Γ ∧ Derives (↑Γ₀) A :=
  ⟨fun h ↦ derivesCutFree_exists_finset h.derivesCutFree, fun ⟨_, hsub, h₀⟩ ↦ h₀.mono hsub⟩

private lemma exists_mem_chain_of_finset_subset_sUnion {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (s : Finset α) (hs : (↑s : Set α) ⊆ ⋃₀ c) :
    ∃ U ∈ c, (↑s : Set α) ⊆ U := by
  classical
  induction s using Finset.induction_on with
  | empty => rcases hne with ⟨U, hU⟩; exact ⟨U, hU, by simp⟩
  | insert x s _ ih =>
    rcases hs (Finset.mem_insert_self x s) with ⟨U₁, hU₁, hxU₁⟩
    rcases ih ((Finset.coe_subset.mpr (Finset.subset_insert x s)).trans hs) with ⟨U₂, hU₂, hsU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, by
      rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hU₁W hxU₁, hsU₂.trans hU₂W⟩⟩

/-- General Zorn–Lindenbaum extension lemma for Petrukhin's Weak Kleene natural deduction calculus
over an arbitrary variable carrier `P : Type u`: whenever `¬ Derives Γ A`, `Γ` extends to a maximal
consistent set `Λ ⊇ Γ` such that `¬ Derives Λ A`. -/
theorem exists_isMCS_superset {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : ¬ Derives Γ A) :
    ∃ Λ : Set (WeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCS Λ ∧ ¬ Derives Λ A := by
  let S : Set (Set (WeakKleeneFormula P)) := {Δ | Γ ⊆ Δ ∧ ¬ Derives Δ A}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hd
      rcases derives_iff_exists_finset.mp hd with ⟨Γ₀, hΓ₀, hd₀⟩
      rcases exists_mem_chain_of_finset_subset_sUnion hch hne Γ₀ hΓ₀ with ⟨U, hU, hΓ₀U⟩
      exact (hc hU).2 (hd₀.mono hΓ₀U)
  rcases zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, h⟩ with ⟨Λ, hΓΛ, hmax⟩
  have hnotΛ : ¬ Derives Λ A := hmax.prop.2
  have hder_of_not_mem {H : WeakKleeneFormula P} (hH : H ∉ Λ) : Derives (insert H Λ) A := by
    by_contra hnotH
    exact hH (hmax.le_of_ge ⟨hΓΛ.trans (Set.subset_insert H Λ), hnotH⟩
      (Set.subset_insert H Λ) (Set.mem_insert H Λ))
  refine ⟨Λ, hΓΛ, ⟨isConsistent_iff_exists_not_derives.mpr ⟨A, hnotΛ⟩, ?_, ?_⟩, hnotΛ⟩
  · intro B hB; by_contra hBnot; exact hnotΛ (hB.cut_insert (hder_of_not_mem hBnot))
  · intro B C hor; by_contra hnone; push Not at hnone; rcases hnone with ⟨h₁, h₂, h₃⟩
    exact hnotΛ (.orE (.hyp hor)
      (hder_of_not_mem h₁) (hder_of_not_mem h₂) (hder_of_not_mem h₃))

/-- Whenever `¬ Derives Γ A`, `Γ` extends to a maximal consistent set `Λ ⊇ Γ` omitting `A`. -/
theorem exists_isMCS_superset_not_mem {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : ¬ Derives Γ A) :
    ∃ Λ : Set (WeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCS Λ ∧ A ∉ Λ := by
  rcases exists_isMCS_superset h with ⟨Λ, hΓΛ, hΛ, hnotΛ⟩
  exact ⟨Λ, hΓΛ, hΛ, fun hA ↦ hnotΛ (.hyp hA)⟩

/-! ### Soundness, Canonical Valuation Truth Lemma, and Strong Completeness -/

/-- Soundness of Petrukhin's natural deduction calculus with respect to three-valued Weak Kleene
semantic entailment. -/
theorem Derives.entails {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : Derives Γ A) : Entails Γ A := by
  induction h with
  | hyp hA => exact Entails.of_mem hA
  | subst _ _ ihΔ ihΓ => exact Entails.cut ihΓ ihΔ
  | efq _ _ ih₁ ih₂ =>
    exact entails_iff.mpr fun V hV ↦ False.elim (not_satisfies_and_satisfies_neg
      ⟨entails_iff.mp ih₁ V hV, entails_iff.mp ih₂ V hV⟩)
  | notNotI _ ih => exact entails_iff.mpr fun V hV ↦ satisfies_neg_neg.mpr (entails_iff.mp ih V hV)
  | notNotE _ ih => exact entails_iff.mpr fun V hV ↦ satisfies_neg_neg.mp (entails_iff.mp ih V hV)
  | orI1 _ ih =>
    exact entails_iff.mpr fun V hV ↦ satisfies_or_iff_cases.mpr
      (Or.inr (Or.inr (satisfies_and.mp (entails_iff.mp ih V hV))))
  | orI2 _ ih =>
    exact entails_iff.mpr fun V hV ↦ satisfies_or_iff_cases.mpr
      (Or.inr (Or.inl (satisfies_and.mp (entails_iff.mp ih V hV))))
  | orI3 _ ih =>
    exact entails_iff.mpr fun V hV ↦ satisfies_or_iff_cases.mpr
      (Or.inl (satisfies_and.mp (entails_iff.mp ih V hV)))
  | @orE Γ' _ _ _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    rw [entails_iff]; intro V hV
    have lift {H : WeakKleeneFormula P} (hH : H.Satisfies V) : ∀ D ∈ insert H Γ', D.Satisfies V :=
      fun D hD ↦ (Set.mem_insert_iff.mp hD).elim (fun hEq ↦ hEq ▸ hH) (hV D)
    rcases satisfies_or_iff_cases.mp (entails_iff.mp ih₀ V hV) with h₁ | h₂ | h₃
    · exact entails_iff.mp ih₁ V (lift (satisfies_and.mpr h₁))
    · exact entails_iff.mp ih₂ V (lift (satisfies_and.mpr h₂))
    · exact entails_iff.mp ih₃ V (lift (satisfies_and.mpr h₃))
  | andI _ _ ih₁ ih₂ =>
    exact entails_iff.mpr fun V hV ↦ satisfies_and.mpr
      ⟨entails_iff.mp ih₁ V hV, entails_iff.mp ih₂ V hV⟩
  | andE1 _ ih => exact entails_iff.mpr fun V hV ↦ (satisfies_and.mp (entails_iff.mp ih V hV)).1
  | andE2 _ ih => exact entails_iff.mpr fun V hV ↦ (satisfies_and.mp (entails_iff.mp ih V hV)).2
  | notOrI _ ih =>
    exact entails_iff.mpr fun V hV ↦
      satisfies_neg_or.mpr (satisfies_and.mp (entails_iff.mp ih V hV))
  | notOrE _ ih =>
    exact entails_iff.mpr fun V hV ↦
      satisfies_and.mpr (satisfies_neg_or.mp (entails_iff.mp ih V hV))
  | notAndI _ ih => exact entails_iff.mpr fun V hV ↦ satisfies_neg_and.mpr (entails_iff.mp ih V hV)
  | notAndE _ ih => exact entails_iff.mpr fun V hV ↦ satisfies_neg_and.mp (entails_iff.mp ih V hV)

/-- Canonical three-valued valuation $V_\Delta : P \to \mathrm{Kleene3}$ attached to a formula set
`Δ`, assigning `trueVal` when `var p ∈ Δ` and `(var p).neg ∉ Δ`, `falseVal` when `var p ∉ Δ` and
`(var p).neg ∈ Δ`, and `undef` otherwise. -/
@[expose] noncomputable def canonicalValuation (Δ : Set (WeakKleeneFormula P)) (p : P) : Kleene3 :=
  @ite _ (var p ∈ Δ ∧ (var p).neg ∉ Δ) (Classical.propDecidable _) .trueVal
    (@ite _ (var p ∉ Δ ∧ (var p).neg ∈ Δ) (Classical.propDecidable _) .falseVal .undef)

/-- Definitional unfolding of `WeakKleeneFormula.canonicalValuation`. -/
lemma canonicalValuation_def (Δ : Set (WeakKleeneFormula P)) (p : P) :
    canonicalValuation Δ p =
      @ite _ (var p ∈ Δ ∧ (var p).neg ∉ Δ) (Classical.propDecidable _) .trueVal
        (@ite _ (var p ∉ Δ ∧ (var p).neg ∈ Δ) (Classical.propDecidable _) .falseVal .undef) := rfl

/-- Characterization of `canonicalValuation Δ p = .trueVal` for an arbitrary formula set `Δ`. -/
@[simp, grind =] theorem canonicalValuation_eq_trueVal_iff {Δ : Set (WeakKleeneFormula P)}
    {p : P} : canonicalValuation Δ p = .trueVal ↔ var p ∈ Δ ∧ (var p).neg ∉ Δ := by
  rw [canonicalValuation_def]; split_ifs with h₁ h₂ <;> simp [h₁]

/-- Characterization of `canonicalValuation Δ p = .falseVal` for an arbitrary formula set `Δ`. -/
@[simp, grind =] theorem canonicalValuation_eq_falseVal_iff {Δ : Set (WeakKleeneFormula P)}
    {p : P} : canonicalValuation Δ p = .falseVal ↔ var p ∉ Δ ∧ (var p).neg ∈ Δ := by
  rw [canonicalValuation_def]; split_ifs with h₁ h₂ <;> tauto

/-- For an MCS `Δ`, `canonicalValuation Δ p = .trueVal` holds iff `var p ∈ Δ`. -/
theorem IsMCS.canonicalValuation_eq_trueVal_iff {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ)
    {p : P} : canonicalValuation Δ p = .trueVal ↔ var p ∈ Δ := by
  rw [WeakKleeneFormula.canonicalValuation_eq_trueVal_iff]
  exact ⟨And.left, fun hp ↦ ⟨hp, fun hnp ↦ hΔ.not_mem_and_neg_mem (var p) ⟨hp, hnp⟩⟩⟩

/-- For an MCS `Δ`, `canonicalValuation Δ p = .falseVal` holds iff `(var p).neg ∈ Δ`. -/
theorem IsMCS.canonicalValuation_eq_falseVal_iff {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ)
    {p : P} : canonicalValuation Δ p = .falseVal ↔ (var p).neg ∈ Δ := by
  rw [WeakKleeneFormula.canonicalValuation_eq_falseVal_iff]
  exact ⟨And.right, fun hnp ↦ ⟨fun hp ↦ hΔ.not_mem_and_neg_mem (var p) ⟨hp, hnp⟩, hnp⟩⟩

/-- For an MCS `Δ`, `canonicalValuation Δ p = .undef` holds iff `var p ∉ Δ ∧ (var p).neg ∉ Δ`. -/
theorem IsMCS.canonicalValuation_eq_undef_iff {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ)
    {p : P} : canonicalValuation Δ p = .undef ↔ var p ∉ Δ ∧ (var p).neg ∉ Δ := by
  rw [← hΔ.canonicalValuation_eq_trueVal_iff, ← hΔ.canonicalValuation_eq_falseVal_iff]
  cases canonicalValuation Δ p <;> simp

/-- Simultaneous canonical Truth Lemma for maximal consistent sets `Δ`: for every formula `B`,
`B.eval (canonicalValuation Δ) = .trueVal ↔ B ∈ Δ` and
`B.neg.eval (canonicalValuation Δ) = .trueVal ↔ B.neg ∈ Δ`. -/
theorem IsMCS.eval_canonicalValuation_eq_trueVal_iff_and_neg
    {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ) (B : WeakKleeneFormula P) :
    (B.eval (canonicalValuation Δ) = .trueVal ↔ B ∈ Δ) ∧
      (B.neg.eval (canonicalValuation Δ) = .trueVal ↔ B.neg ∈ Δ) := by
  induction B with
  | var p =>
    refine ⟨?_, ?_⟩
    · rw [eval_var, hΔ.canonicalValuation_eq_trueVal_iff]
    · rw [eval_neg, eval_var, Kleene3.wkNeg_eq_trueVal_iff, hΔ.canonicalValuation_eq_falseVal_iff]
  | neg C ih =>
    refine ⟨ih.2, ?_⟩
    rw [eval_neg, eval_neg, Kleene3.wkNeg_wkNeg, ih.1]
    exact ⟨fun hC ↦ hΔ.mem_of_derives (.notNotI (.hyp hC)),
      fun hnnC ↦ hΔ.mem_of_derives (.notNotE (.hyp hnnC))⟩
  | and C D ihC ihD =>
    refine ⟨?_, ?_⟩
    · rw [eval_and, Kleene3.wkAnd_eq_trueVal_iff, ihC.1, ihD.1]
      exact ⟨fun ⟨hC, hD⟩ ↦ hΔ.mem_of_derives (.andI (.hyp hC) (.hyp hD)),
        fun hCD ↦ ⟨hΔ.mem_of_derives (.andE1 (.hyp hCD)), hΔ.mem_of_derives (.andE2 (.hyp hCD))⟩⟩
    · rw [← satisfies_iff, satisfies_neg_and, satisfies_or_iff_cases]
      simp only [satisfies_iff, eval_neg, Kleene3.wkNeg_wkNeg, ihC.1, ihD.1]
      rw [← eval_neg, ← eval_neg, ihC.2, ihD.2]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro (⟨hCn, hDn⟩ | ⟨hCn, hD⟩ | ⟨hC, hDn⟩)
        · exact hΔ.mem_of_derives (.notAndI (.orI3 (.andI (.hyp hCn) (.hyp hDn))))
        · exact hΔ.mem_of_derives (.notAndI (.orI2 (.andI (.hyp hCn) (.notNotI (.hyp hD)))))
        · exact hΔ.mem_of_derives (.notAndI (.orI1 (.andI (.notNotI (.hyp hC)) (.hyp hDn))))
      · rcases hΔ.or_mem_cases (hΔ.mem_of_derives (.notAndE (.hyp h))) with h₁ | h₂ | h₃
        · exact Or.inl ⟨hΔ.mem_of_derives (.andE1 (.hyp h₁)), hΔ.mem_of_derives (.andE2 (.hyp h₁))⟩
        · exact Or.inr (Or.inl ⟨hΔ.mem_of_derives (.andE1 (.hyp h₂)),
            hΔ.mem_of_derives (.notNotE (.andE2 (.hyp h₂)))⟩)
        · exact Or.inr (Or.inr ⟨hΔ.mem_of_derives (.notNotE (.andE1 (.hyp h₃))),
            hΔ.mem_of_derives (.andE2 (.hyp h₃))⟩)
  | or C D ihC ihD =>
    refine ⟨?_, ?_⟩
    · rw [← satisfies_iff, satisfies_or_iff_cases]
      simp only [satisfies_iff, ihC.1, ihC.2, ihD.1, ihD.2]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro (⟨hC, hD⟩ | ⟨hC, hDn⟩ | ⟨hCn, hD⟩)
        · exact hΔ.mem_of_derives (.orI3 (.andI (.hyp hC) (.hyp hD)))
        · exact hΔ.mem_of_derives (.orI2 (.andI (.hyp hC) (.hyp hDn)))
        · exact hΔ.mem_of_derives (.orI1 (.andI (.hyp hCn) (.hyp hD)))
      · rcases hΔ.or_mem_cases h with h₁ | h₂ | h₃
        · exact Or.inl ⟨hΔ.mem_of_derives (.andE1 (.hyp h₁)), hΔ.mem_of_derives (.andE2 (.hyp h₁))⟩
        · exact Or.inr (Or.inl ⟨hΔ.mem_of_derives (.andE1 (.hyp h₂)),
            hΔ.mem_of_derives (.andE2 (.hyp h₂))⟩)
        · exact Or.inr (Or.inr ⟨hΔ.mem_of_derives (.andE1 (.hyp h₃)),
            hΔ.mem_of_derives (.andE2 (.hyp h₃))⟩)
    · rw [← satisfies_iff, satisfies_neg_or, satisfies_iff, satisfies_iff, ihC.2, ihD.2]
      exact ⟨fun ⟨hCn, hDn⟩ ↦ hΔ.mem_of_derives (.notOrI (.andI (.hyp hCn) (.hyp hDn))),
        fun h ↦ ⟨hΔ.mem_of_derives (.andE1 (.notOrE (.hyp h))),
          hΔ.mem_of_derives (.andE2 (.notOrE (.hyp h)))⟩⟩

/-- Canonical Truth Lemma (`trueVal` clause): for an MCS `Δ`, `B` evaluates to `.trueVal` under
`canonicalValuation Δ` if and only if `B ∈ Δ`. -/
theorem IsMCS.eval_canonicalValuation_eq_trueVal_iff {Δ : Set (WeakKleeneFormula P)}
    (hΔ : IsMCS Δ) {B : WeakKleeneFormula P} :
    B.eval (canonicalValuation Δ) = .trueVal ↔ B ∈ Δ :=
  (hΔ.eval_canonicalValuation_eq_trueVal_iff_and_neg B).1

/-- Canonical Truth Lemma (`Satisfies` form): for an MCS `Δ`, `B.Satisfies (canonicalValuation Δ)`
holds if and only if `B ∈ Δ`. -/
theorem IsMCS.satisfies_canonicalValuation_iff {Δ : Set (WeakKleeneFormula P)}
    (hΔ : IsMCS Δ) {B : WeakKleeneFormula P} :
    B.Satisfies (canonicalValuation Δ) ↔ B ∈ Δ :=
  satisfies_iff.trans hΔ.eval_canonicalValuation_eq_trueVal_iff

/-- Canonical Truth Lemma (`falseVal` clause): for an MCS `Δ`, `B` evaluates to `.falseVal` under
`canonicalValuation Δ` if and only if `B.neg ∈ Δ`. -/
theorem IsMCS.eval_canonicalValuation_eq_falseVal_iff {Δ : Set (WeakKleeneFormula P)}
    (hΔ : IsMCS Δ) {B : WeakKleeneFormula P} :
    B.eval (canonicalValuation Δ) = .falseVal ↔ B.neg ∈ Δ := by
  rw [← Kleene3.wkNeg_eq_trueVal_iff, ← eval_neg]
  exact (hΔ.eval_canonicalValuation_eq_trueVal_iff_and_neg B).2

/-- Canonical Truth Lemma (`undef` clause): for an MCS `Δ`, `B` evaluates to `.undef` under
`canonicalValuation Δ` if and only if `B ∉ Δ` and `B.neg ∉ Δ`. -/
theorem IsMCS.eval_canonicalValuation_eq_undef_iff {Δ : Set (WeakKleeneFormula P)}
    (hΔ : IsMCS Δ) {B : WeakKleeneFormula P} :
    B.eval (canonicalValuation Δ) = .undef ↔ B ∉ Δ ∧ B.neg ∉ Δ := by
  rw [← hΔ.eval_canonicalValuation_eq_trueVal_iff, ← hΔ.eval_canonicalValuation_eq_falseVal_iff]
  cases B.eval (canonicalValuation Δ) <;> simp

/-- Strong completeness of Petrukhin's natural deduction calculus: every semantic Weak Kleene
entailment `Entails Γ A` is syntactically derivable via `Derives Γ A`. -/
theorem derives_of_entails {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : Entails Γ A) : Derives Γ A := by
  by_contra hnot
  rcases exists_isMCS_superset_not_mem hnot with ⟨Λ, hΓΛ, hΛ, hAnot⟩
  exact hAnot (hΛ.satisfies_canonicalValuation_iff.mp <|
    entails_iff.mp h (canonicalValuation Λ) fun _ hB ↦
      hΛ.satisfies_canonicalValuation_iff.mpr (hΓΛ hB))

/-- Soundness and strong completeness for Weak Kleene logic: syntactic derivability `Derives Γ A`
coincides with three-valued semantic entailment `Entails Γ A`. -/
theorem derives_iff_entails {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P} :
    Derives Γ A ↔ Entails Γ A := ⟨Derives.entails, derives_of_entails⟩

/-- Semantic entailment compactness for Weak Kleene logic: `Entails Γ A` holds if and only if
`Entails (↑Γ₀) A` holds for some finite subset `Γ₀ ⊆ Γ`. -/
theorem entails_iff_exists_finset {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P} :
    Entails Γ A ↔
      ∃ Γ₀ : Finset (WeakKleeneFormula P),
        (↑Γ₀ : Set (WeakKleeneFormula P)) ⊆ Γ ∧ Entails (↑Γ₀) A := by
  simp_rw [← derives_iff_entails]; exact derives_iff_exists_finset

/-- Model existence / consistency adequacy over a nonempty variable carrier `P`: `Γ` is
syntactically consistent if and only if `Γ` is satisfiable under some valuation `P → Kleene3`. -/
theorem isConsistent_iff_exists_satisfies [Nonempty P] {Γ : Set (WeakKleeneFormula P)} :
    IsConsistent Γ ↔ ∃ V : P → Kleene3, ∀ B ∈ Γ, B.Satisfies V := by
  refine ⟨fun hcons ↦ ?_, fun ⟨V, hV⟩ ↦ ?_⟩
  · rcases isConsistent_iff_exists_not_derives.mp hcons with ⟨A, hnot⟩
    rcases exists_isMCS_superset hnot with ⟨Λ, hΓΛ, hΛ, _⟩
    exact ⟨canonicalValuation Λ, fun B hB ↦ hΛ.satisfies_canonicalValuation_iff.mpr (hΓΛ hB)⟩
  · obtain ⟨p₀⟩ := ‹Nonempty P›
    refine isConsistent_iff_exists_not_derives.mpr ⟨(var p₀).and (var p₀).neg, fun hd ↦ ?_⟩
    exact not_satisfies_and_satisfies_neg (satisfies_and.mp (entails_iff.mp hd.entails V hV))

/-- Semantic satisfiability compactness for Weak Kleene logic: a set of formulas `Γ` is satisfiable
if and only if every finite subset `Γ₀ ⊆ Γ` is satisfiable. -/
theorem exists_satisfies_iff_forall_finset {Γ : Set (WeakKleeneFormula P)} :
    (∃ V : P → Kleene3, ∀ B ∈ Γ, B.Satisfies V) ↔
      ∀ Γ₀ : Finset (WeakKleeneFormula P),
        (↑Γ₀ : Set (WeakKleeneFormula P)) ⊆ Γ →
          ∃ V : P → Kleene3, ∀ B ∈ Γ₀, B.Satisfies V := by
  refine ⟨fun ⟨V, hV⟩ Γ₀ hΓ₀ ↦ ⟨V, fun B hB ↦ hV B (hΓ₀ hB)⟩, fun hfin ↦ ?_⟩
  by_cases hP : Nonempty P
  · obtain ⟨p₀⟩ := hP
    by_contra hunsat
    have hent : Entails Γ ((var p₀).and (var p₀).neg) :=
      entails_iff.mpr fun V hV ↦ False.elim (hunsat ⟨V, hV⟩)
    rcases entails_iff_exists_finset.mp hent with ⟨Γ₀, hΓ₀, hent₀⟩
    rcases hfin Γ₀ hΓ₀ with ⟨V, hV⟩
    exact not_satisfies_and_satisfies_neg
      (satisfies_and.mp (entails_iff.mp hent₀ V fun B hB ↦ hV B hB))
  · exact ⟨fun _ ↦ .undef, fun B _ ↦ False.elim (hP B.nonempty_of_formula)⟩

/-- No Weak Kleene formula is derivable from the empty premise set `∅` in Petrukhin's calculus. -/
theorem not_derives_empty (A : WeakKleeneFormula P) : ¬ Derives ∅ A :=
  fun h ↦ not_entails_empty A h.entails

/-- Over a nonempty variable carrier `P`, the empty premise set `∅` is syntactically consistent. -/
theorem isConsistent_empty [Nonempty P] : IsConsistent (∅ : Set (WeakKleeneFormula P)) := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  exact isConsistent_iff_exists_not_derives.mpr ⟨var p₀, not_derives_empty (var p₀)⟩

/-! ### Bijection Between Three-Valued Valuations and Maximal Consistent Sets -/

/-- The truth set $\Delta_V = \{B \mid V \vDash_{\mathrm{wK}} B\}$ of all Weak Kleene formulas
satisfied by a three-valued valuation `V : P → Kleene3`. -/
@[expose] def truthSetOfValuation (V : P → Kleene3) : Set (WeakKleeneFormula P) :=
  {B | B.Satisfies V}

/-- Definitional unfolding of `WeakKleeneFormula.truthSetOfValuation`. -/
lemma truthSetOfValuation_def (V : P → Kleene3) :
    truthSetOfValuation V = {B | B.Satisfies V} := rfl

/-- Membership in `truthSetOfValuation V` is equivalent to `B.Satisfies V`. -/
@[simp, grind =] theorem mem_truthSetOfValuation_iff {V : P → Kleene3}
    {B : WeakKleeneFormula P} : B ∈ truthSetOfValuation V ↔ B.Satisfies V := Iff.rfl

/-- Over a nonempty variable carrier `P`, the truth set `truthSetOfValuation V` of every valuation
`V : P → Kleene3` is a maximal consistent set. -/
theorem isMCS_truthSetOfValuation [Nonempty P] (V : P → Kleene3) :
    IsMCS (truthSetOfValuation V) := by
  refine ⟨isConsistent_iff_exists_satisfies.mpr ⟨V, fun _ hB ↦ hB⟩,
    fun A hA ↦ entails_iff.mp hA.entails V fun _ hB ↦ hB, fun A B hor ↦ ?_⟩
  rcases satisfies_or_iff_cases.mp hor with h₁ | h₂ | h₃
  · exact Or.inl (satisfies_and.mpr h₁)
  · exact Or.inr (Or.inl (satisfies_and.mpr h₂))
  · exact Or.inr (Or.inr (satisfies_and.mpr h₃))

/-- Recovering a three-valued valuation `V` as the canonical valuation of its truth set
`truthSetOfValuation V`. -/
@[simp, grind =] theorem canonicalValuation_truthSetOfValuation (V : P → Kleene3) :
    canonicalValuation (truthSetOfValuation V) = V := by
  funext p
  cases hVp : V p
  · exact canonicalValuation_eq_trueVal_iff.mpr ⟨by simp [hVp], by simp [hVp]⟩
  · by_contra hne
    rcases hp : canonicalValuation (truthSetOfValuation V) p with _ | _ | _
    · obtain ⟨ht, _⟩ := canonicalValuation_eq_trueVal_iff.mp hp; simp [hVp] at ht
    · exact hne hp
    · obtain ⟨_, hf⟩ := canonicalValuation_eq_falseVal_iff.mp hp; simp [hVp] at hf
  · exact canonicalValuation_eq_falseVal_iff.mpr ⟨by simp [hVp], by simp [hVp]⟩

/-- Every maximal consistent set `Δ` coincides with the truth set of `canonicalValuation Δ`. -/
@[simp, grind =] theorem IsMCS.truthSetOfValuation_canonicalValuation
    {Δ : Set (WeakKleeneFormula P)} (hΔ : IsMCS Δ) :
    truthSetOfValuation (canonicalValuation Δ) = Δ := by
  ext B; rw [mem_truthSetOfValuation_iff, hΔ.satisfies_canonicalValuation_iff]

/-- Over a nonempty variable carrier `P`, `truthSetOfValuation` and `canonicalValuation` form a
bijection between three-valued valuations `P → Kleene3` and maximal consistent sets
`{Δ : Set (WeakKleeneFormula P) // IsMCS Δ}`. -/
@[expose] noncomputable def valuationEquivMCS [Nonempty P] :
    (P → Kleene3) ≃ {Δ : Set (WeakKleeneFormula P) // IsMCS Δ} where
  toFun V := ⟨truthSetOfValuation V, isMCS_truthSetOfValuation V⟩
  invFun Δ := canonicalValuation Δ.val
  left_inv := canonicalValuation_truthSetOfValuation
  right_inv Δ := Subtype.ext Δ.property.truthSetOfValuation_canonicalValuation

/-- Definitional unfolding of `WeakKleeneFormula.valuationEquivMCS`. -/
lemma valuationEquivMCS_def [Nonempty P] :
    (valuationEquivMCS : (P → Kleene3) ≃ {Δ : Set (WeakKleeneFormula P) // IsMCS Δ}) =
      ⟨fun V ↦ ⟨truthSetOfValuation V, isMCS_truthSetOfValuation V⟩,
        fun Δ ↦ canonicalValuation Δ.val, canonicalValuation_truthSetOfValuation,
        fun Δ ↦ Subtype.ext Δ.property.truthSetOfValuation_canonicalValuation⟩ := rfl

/-- Underlying set image of `valuationEquivMCS V` is `truthSetOfValuation V`. -/
@[simp, grind =] theorem valuationEquivMCS_apply [Nonempty P] (V : P → Kleene3) :
    (valuationEquivMCS V : Set (WeakKleeneFormula P)) = truthSetOfValuation V := rfl

/-- Inverse image `valuationEquivMCS.symm Δ` is `canonicalValuation Δ.1`. -/
@[simp, grind =] theorem valuationEquivMCS_symm_apply [Nonempty P]
    (Δ : {Δ : Set (WeakKleeneFormula P) // IsMCS Δ}) :
    valuationEquivMCS.symm Δ = canonicalValuation Δ.val := rfl

/-- The truth set of the constant `undef` valuation is the empty set `∅`. -/
@[simp, grind =] theorem truthSetOfValuation_const_undef :
    truthSetOfValuation (fun _ : P ↦ Kleene3.undef) = ∅ := by ext B; simp

/-- Over a nonempty variable carrier `P`, the empty set `∅` is a maximal consistent set (and the
least maximal consistent set under inclusion). -/
theorem isMCS_empty [Nonempty P] : IsMCS (∅ : Set (WeakKleeneFormula P)) := by
  rw [← truthSetOfValuation_const_undef]; exact isMCS_truthSetOfValuation (fun _ ↦ .undef)

end WeakKleeneFormula
