module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Semantics.Preservation

import Mathlib.Computability.Primrec.List

/-!
# Positive-Existential First-Order Theories and Effective Syntax

This module develops positive-existential first-order theories over arbitrary first-order
languages together with effective Gödel syntax checking and decidability transfer for
positive-existential fragments over any `ComputableLanguage`, proved under standard Lean axioms:

1. **Positive-existential theory (`FirstOrder.Language.posExistTheory`)**: definition, membership
   characterization, and inclusion into `FirstOrder.Language.completeTheory`.
2. **Effective positive-existential syntax (`isPosExistBoundedFormulaCode`,
   `isPosExistSentenceCode`)**: primitive-recursive characterization of positive-existential
   Gödel codes via bounded boolean recursion, proving `computablePred_isPosExistSentenceCode`.
3. **Decidability transfer**: `Theory.computablePred_posExistTheory_of_isDecidable` and
   `Theory.isUndecidable_completeTheory_of_not_computablePred_posExistTheory` for arbitrary
   nonempty structures over a computable language.

## Main declarations

- `FirstOrder.Language.posExistTheory`, `FirstOrder.Language.posExistTheory_def`,
  `FirstOrder.Language.mem_posExistTheory_iff`,
  `FirstOrder.Language.posExistTheory_subset_completeTheory`.
- `FirstOrder.Language.isPosExistBoundedFormulaCode`,
  `FirstOrder.Language.isPosExistBoundedFormulaCode_def`,
  `FirstOrder.Language.isPosExistBoundedFormulaCode_iff`,
  `FirstOrder.Language.isPosExistSentenceCode`,
  `FirstOrder.Language.isPosExistSentenceCode_def`,
  `FirstOrder.Language.isPosExistSentenceCode_iff`,
  `FirstOrder.Language.computablePred_isPosExistSentenceCode`.
- `FirstOrder.Language.Theory.computablePred_posExistTheory_of_isDecidable`,
  `FirstOrder.Language.Theory.isUndecidable_completeTheory_of_not_computablePred_posExistTheory`.

## References

* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder

section PosExistTheory

/-- The *positive-existential theory* of an `L`-structure `M`: the set of all positive-existential
`L`-sentences realized in `M`. -/
@[expose] def posExistTheory (L : Language) (M : Type*) [L.Structure M] : L.Theory :=
  {σ : L.Sentence | σ.IsPositiveExistential ∧ M ⊨ σ}

/-- Definitional equation for `FirstOrder.Language.posExistTheory`. -/
theorem posExistTheory_def (L : Language) (M : Type*) [L.Structure M] :
    L.posExistTheory M = {σ : L.Sentence | σ.IsPositiveExistential ∧ M ⊨ σ} := rfl

/-- Membership characterization for `FirstOrder.Language.posExistTheory`. -/
@[simp, grind =]
theorem mem_posExistTheory_iff (L : Language) (M : Type*) [L.Structure M] (σ : L.Sentence) :
    σ ∈ L.posExistTheory M ↔ σ.IsPositiveExistential ∧ M ⊨ σ := Iff.rfl

/-- `L.posExistTheory M` is a subtheory of `L.completeTheory M`. -/
theorem posExistTheory_subset_completeTheory (L : Language) (M : Type*) [L.Structure M] :
    L.posExistTheory M ⊆ L.completeTheory M :=
  fun _ hσ ↦ mem_completeTheory.mpr hσ.2

end PosExistTheory

section EffectivePosExistSyntax

/-- Predicate asserting that `c : ℕ` is the Gödel code of a positive-existential `L`-bounded
formula with `k` bound variables and no free variables. -/
@[expose] def isPosExistBoundedFormulaCode (L : Language.{0, 0}) [ComputableLanguage L]
    (k c : ℕ) : Prop :=
  ∃ φ : L.BoundedFormula Empty k, φ.IsPositiveExistential ∧ encodeBoundedFormula φ = c

/-- Definitional equation for `isPosExistBoundedFormulaCode`. -/
theorem isPosExistBoundedFormulaCode_def (L : Language.{0, 0}) [ComputableLanguage L] (k c : ℕ) :
    isPosExistBoundedFormulaCode L k c =
      (∃ φ : L.BoundedFormula Empty k, φ.IsPositiveExistential ∧ encodeBoundedFormula φ = c) :=
  rfl

/-- Membership equivalence for `isPosExistBoundedFormulaCode`. -/
@[simp, grind =]
theorem isPosExistBoundedFormulaCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (k c : ℕ) :
    isPosExistBoundedFormulaCode L k c ↔
      ∃ φ : L.BoundedFormula Empty k, φ.IsPositiveExistential ∧ encodeBoundedFormula φ = c :=
  Iff.rfl

/-- Predicate asserting that `c : ℕ` is the Gödel code of a positive-existential `L`-sentence. -/
@[expose] def isPosExistSentenceCode (L : Language.{0, 0}) [ComputableLanguage L] (c : ℕ) : Prop :=
  ∃ σ : L.Sentence, σ.IsPositiveExistential ∧ encodeSentence σ = c

/-- Definitional equation for `isPosExistSentenceCode`. -/
theorem isPosExistSentenceCode_def (L : Language.{0, 0}) [ComputableLanguage L] (c : ℕ) :
    isPosExistSentenceCode L c =
      (∃ σ : L.Sentence, σ.IsPositiveExistential ∧ encodeSentence σ = c) := rfl

/-- Membership equivalence for `isPosExistSentenceCode`. -/
@[simp, grind =]
theorem isPosExistSentenceCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (c : ℕ) :
    isPosExistSentenceCode L c ↔
      ∃ σ : L.Sentence, σ.IsPositiveExistential ∧ encodeSentence σ = c := Iff.rfl

private def andLeftPart (c : ℕ) : ℕ :=
  c.unpair.2.unpair.1.unpair.2.unpair.1

private def andRightPart (c : ℕ) : ℕ :=
  c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.2.unpair.1

private def orLeftPart (c : ℕ) : ℕ :=
  c.unpair.2.unpair.1.unpair.2.unpair.1

private def orRightPart (c : ℕ) : ℕ :=
  c.unpair.2.unpair.2

private def exSubPart (c : ℕ) : ℕ :=
  c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.1

private lemma andParts_eq (a b : ℕ) :
    andLeftPart (andCode a b) = a ∧ andRightPart (andCode a b) = b := by
  simp [andLeftPart, andRightPart, andCode_def, negCode_def, impCode_def, Nat.unpair_pair]

private lemma orParts_eq (a b : ℕ) :
    orLeftPart (orCode a b) = a ∧ orRightPart (orCode a b) = b := by
  simp [orLeftPart, orRightPart, orCode_def, negCode_def, impCode_def, Nat.unpair_pair]

private lemma exPart_eq (a : ℕ) : exSubPart (exCode a) = a := by
  simp [exSubPart, exCode_def, negCode_def, impCode_def, allCode_def, Nat.unpair_pair]

private lemma lt_andCode_left (c₁ c₂ : ℕ) : c₁ < andCode c₁ c₂ :=
  (lt_impCode_left c₁ (negCode c₂)).trans (lt_impCode_left (impCode c₁ (negCode c₂)) falsumCode)

private lemma lt_andCode_right (c₁ c₂ : ℕ) : c₂ < andCode c₁ c₂ :=
  (lt_impCode_left c₂ falsumCode).trans
    ((lt_impCode_right c₁ (negCode c₂)).trans
      (lt_impCode_left (impCode c₁ (negCode c₂)) falsumCode))

private lemma lt_orCode_left (c₁ c₂ : ℕ) : c₁ < orCode c₁ c₂ :=
  (lt_impCode_left c₁ falsumCode).trans (lt_impCode_left (negCode c₁) c₂)

private lemma lt_orCode_right (c₁ c₂ : ℕ) : c₂ < orCode c₁ c₂ :=
  lt_impCode_right (negCode c₁) c₂

private lemma lt_exCode (c : ℕ) : c < exCode c :=
  (lt_impCode_left c falsumCode).trans
    ((lt_allCode (negCode c)).trans (lt_impCode_left (allCode (negCode c)) falsumCode))

private def isPECodeBool (c : ℕ) : Bool :=
  if c = falsumCode then true
  else if c = topCode then true
  else if c.unpair.1 = 1 then true
  else if c.unpair.1 = 2 then true
  else
    let c₁ := andLeftPart c
    let c₂ := andRightPart c
    if c = andCode c₁ c₂ then
      (if _ : c₁ < c then isPECodeBool c₁ else false) &&
        (if _ : c₂ < c then isPECodeBool c₂ else false)
    else
      let d₁ := orLeftPart c
      let d₂ := orRightPart c
      if c = orCode d₁ d₂ then
        (if _ : d₁ < c then isPECodeBool d₁ else false) &&
          (if _ : d₂ < c then isPECodeBool d₂ else false)
      else
        let e₁ := exSubPart c
        if c = exCode e₁ then
          (if _ : e₁ < c then isPECodeBool e₁ else false)
        else false
termination_by c

private lemma isAtomic_of_encode_unpair_one {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} {φ : L.BoundedFormula Empty k} (h : (encodeBoundedFormula φ).unpair.1 = 1) :
    φ.IsPositiveExistential := by
  cases φ with
  | falsum => simp [encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair] at h
  | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal t₁ t₂).isPositiveExistential
  | rel _ _ => simp [encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair] at h
  | imp _ _ => simp [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair] at h
  | all _ => simp [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair] at h

private lemma isAtomic_of_encode_unpair_two {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} {φ : L.BoundedFormula Empty k} (h : (encodeBoundedFormula φ).unpair.1 = 2) :
    φ.IsPositiveExistential := by
  cases φ with
  | falsum => simp [encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair] at h
  | equal _ _ => simp [encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair] at h
  | rel R ts => exact (BoundedFormula.IsAtomic.rel R ts).isPositiveExistential
  | imp _ _ => simp [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair] at h
  | all _ => simp [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair] at h

private lemma unpair_fst_andCode (a b : ℕ) : (andCode a b).unpair.1 = 3 := by
  simp [andCode_def, negCode_def, impCode_def, Nat.unpair_pair]

private lemma unpair_fst_orCode (a b : ℕ) : (orCode a b).unpair.1 = 3 := by
  simp [orCode_def, negCode_def, impCode_def, Nat.unpair_pair]

private lemma unpair_fst_exCode (a : ℕ) : (exCode a).unpair.1 = 3 := by
  simp [exCode_def, negCode_def, impCode_def, Nat.unpair_pair]

private lemma encodeBoundedFormula_eq_falsumCode_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} (φ : L.BoundedFormula Empty k) :
    encodeBoundedFormula φ = falsumCode ↔ φ = ⊥ :=
  ⟨fun h ↦ encodeBoundedFormula_injective h, fun h ↦ h ▸ rfl⟩

private lemma encodeBoundedFormula_unpair_fst {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} (φ : L.BoundedFormula Empty k) :
    (encodeBoundedFormula φ).unpair.1 =
      match φ with
      | .falsum => 0
      | .equal _ _ => 1
      | .rel _ _ => 2
      | .imp _ _ => 3
      | .all _ => 4 := by
  cases φ <;> simp only [encodeBoundedFormula_falsum, encodeBoundedFormula_equal,
    encodeBoundedFormula_rel, encodeBoundedFormula_imp, encodeBoundedFormula_all,
    falsumCode_def, equalCode_def, relCode_def, impCode_def, allCode_def, Nat.unpair_pair]

private lemma encodeBoundedFormula_eq_andCode_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} (φ : L.BoundedFormula Empty k) (a b : ℕ) :
    encodeBoundedFormula φ = andCode a b ↔
      ∃ ψ₁ ψ₂ : L.BoundedFormula Empty k,
        φ = ψ₁ ⊓ ψ₂ ∧ encodeBoundedFormula ψ₁ = a ∧ encodeBoundedFormula ψ₂ = b := by
  constructor
  · intro h
    cases φ with
    | falsum | equal _ _ | rel _ _ | all _ =>
      have hu := congrArg (·.unpair.1) h
      rw [encodeBoundedFormula_unpair_fst, unpair_fst_andCode] at hu
      dsimp only at hu
      omega
    | imp φ₁ φ₂ =>
      rw [encodeBoundedFormula_imp, andCode_def, negCode_def, impCode_def, impCode_def] at h
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
      obtain rfl : φ₂ = ⊥ := (encodeBoundedFormula_eq_falsumCode_iff φ₂).mp h₂
      cases φ₁ with
      | falsum | equal _ _ | rel _ _ | all _ =>
        have hu := congrArg (·.unpair.1) h₁
        rw [encodeBoundedFormula_unpair_fst, impCode_def, Nat.unpair_pair] at hu
        dsimp only at hu
        omega
      | imp ψ₁ ψ₂ =>
        rw [encodeBoundedFormula_imp, impCode_def, impCode_def] at h₁
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h₁).2
        cases ψ₂ with
        | falsum | equal _ _ | rel _ _ | all _ =>
          have hu := congrArg (·.unpair.1) h2
          rw [encodeBoundedFormula_unpair_fst, negCode_def, impCode_def, Nat.unpair_pair] at hu
          dsimp only at hu
          omega
        | imp θ₁ θ₂ =>
          rw [encodeBoundedFormula_imp, negCode_def, impCode_def] at h2
          obtain ⟨hθ1, hθ2⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h2).2
          obtain rfl : θ₂ = ⊥ := (encodeBoundedFormula_eq_falsumCode_iff θ₂).mp hθ2
          exact ⟨ψ₁, θ₁, rfl, h1, hθ1⟩
  · rintro ⟨ψ₁, ψ₂, rfl, rfl, rfl⟩
    exact encodeBoundedFormula_inf ψ₁ ψ₂

private lemma encodeBoundedFormula_eq_orCode_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} (φ : L.BoundedFormula Empty k) (a b : ℕ) :
    encodeBoundedFormula φ = orCode a b ↔
      ∃ ψ₁ ψ₂ : L.BoundedFormula Empty k,
        φ = ψ₁ ⊔ ψ₂ ∧ encodeBoundedFormula ψ₁ = a ∧ encodeBoundedFormula ψ₂ = b := by
  constructor
  · intro h
    cases φ with
    | falsum | equal _ _ | rel _ _ | all _ =>
      have hu := congrArg (·.unpair.1) h
      rw [encodeBoundedFormula_unpair_fst, unpair_fst_orCode] at hu
      dsimp only at hu
      omega
    | imp φ₁ φ₂ =>
      rw [encodeBoundedFormula_imp, orCode_def, negCode_def, impCode_def, impCode_def] at h
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
      cases φ₁ with
      | falsum | equal _ _ | rel _ _ | all _ =>
        have hu := congrArg (·.unpair.1) h₁
        rw [encodeBoundedFormula_unpair_fst, impCode_def, Nat.unpair_pair] at hu
        dsimp only at hu
        omega
      | imp ψ₁ ψ₂ =>
        rw [encodeBoundedFormula_imp, impCode_def] at h₁
        obtain ⟨h1, hbot⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h₁).2
        obtain rfl : ψ₂ = ⊥ := (encodeBoundedFormula_eq_falsumCode_iff ψ₂).mp hbot
        exact ⟨ψ₁, φ₂, rfl, h1, h₂⟩
  · rintro ⟨ψ₁, ψ₂, rfl, rfl, rfl⟩
    exact encodeBoundedFormula_sup ψ₁ ψ₂

private lemma encodeBoundedFormula_eq_exCode_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} (φ : L.BoundedFormula Empty k) (a : ℕ) :
    encodeBoundedFormula φ = exCode a ↔
      ∃ ψ : L.BoundedFormula Empty (k + 1),
        φ = ψ.ex ∧ encodeBoundedFormula ψ = a := by
  constructor
  · intro h
    cases φ with
    | falsum | equal _ _ | rel _ _ | all _ =>
      have hu := congrArg (·.unpair.1) h
      rw [encodeBoundedFormula_unpair_fst, unpair_fst_exCode] at hu
      dsimp only at hu
      omega
    | imp φ₁ φ₂ =>
      rw [encodeBoundedFormula_imp, exCode_def, negCode_def, impCode_def] at h
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
      obtain rfl : φ₂ = ⊥ := (encodeBoundedFormula_eq_falsumCode_iff φ₂).mp h₂
      cases φ₁ with
      | falsum | equal _ _ | rel _ _ | imp _ _ =>
        have hu := congrArg (·.unpair.1) h₁
        rw [encodeBoundedFormula_unpair_fst, allCode_def, Nat.unpair_pair] at hu
        dsimp only at hu
        omega
      | all ψ =>
        rw [encodeBoundedFormula_all, allCode_def] at h₁
        have h' := (Nat.pair_eq_pair.mp h₁).2
        cases ψ with
        | falsum | equal _ _ | rel _ _ | all _ =>
          have hu := congrArg (·.unpair.1) h'
          rw [encodeBoundedFormula_unpair_fst, negCode_def, impCode_def, Nat.unpair_pair] at hu
          dsimp only at hu
          omega
        | imp θ₁ θ₂ =>
          rw [encodeBoundedFormula_imp, negCode_def, impCode_def] at h'
          obtain ⟨ha, hbot⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h').2
          obtain rfl : θ₂ = ⊥ := (encodeBoundedFormula_eq_falsumCode_iff θ₂).mp hbot
          exact ⟨θ₁, rfl, ha⟩
  · rintro ⟨ψ, rfl, rfl⟩
    exact encodeBoundedFormula_ex ψ

private lemma orCode_ne_andCode (a b c d : ℕ) : orCode a b ≠ andCode c d := by
  simp [orCode_def, andCode_def, negCode_def, impCode_def, falsumCode_def, Nat.pair_eq_pair]

private lemma exCode_ne_andCode (a c d : ℕ) : exCode a ≠ andCode c d := by
  simp [exCode_def, andCode_def, negCode_def, impCode_def, allCode_def, Nat.pair_eq_pair]

private lemma exCode_ne_orCode (a c d : ℕ) : exCode a ≠ orCode c d := by
  simp [exCode_def, orCode_def, negCode_def, impCode_def, allCode_def, Nat.pair_eq_pair]

private lemma andCode_ne_falsumCode (a b : ℕ) : andCode a b ≠ falsumCode := by
  simp [andCode_def, negCode_def, impCode_def, falsumCode_def, Nat.pair_eq_pair]

private lemma andCode_ne_topCode (a b : ℕ) : andCode a b ≠ topCode := by
  simp [andCode_def, topCode_def, negCode_def, impCode_def, falsumCode_def, Nat.pair_eq_pair]

private lemma orCode_ne_falsumCode (a b : ℕ) : orCode a b ≠ falsumCode := by
  simp [orCode_def, negCode_def, impCode_def, falsumCode_def, Nat.pair_eq_pair]

private lemma orCode_ne_topCode (a b : ℕ) : orCode a b ≠ topCode := by
  simp [orCode_def, topCode_def, negCode_def, impCode_def, falsumCode_def, Nat.pair_eq_pair]

private lemma exCode_ne_falsumCode (a : ℕ) : exCode a ≠ falsumCode := by
  simp [exCode_def, negCode_def, impCode_def, falsumCode_def, Nat.pair_eq_pair]

private lemma exCode_ne_topCode (a : ℕ) : exCode a ≠ topCode := by
  simp [exCode_def, topCode_def, negCode_def, impCode_def, allCode_def, falsumCode_def,
    Nat.pair_eq_pair]

private lemma isPECodeBool_andCode (a b : ℕ) :
    isPECodeBool (andCode a b) = (isPECodeBool a && isPECodeBool b) := by
  have h1 : andCode a b ≠ falsumCode := andCode_ne_falsumCode a b
  have h2 : andCode a b ≠ topCode := andCode_ne_topCode a b
  have h3 : (andCode a b).unpair.1 ≠ 1 := by rw [unpair_fst_andCode]; decide
  have h4 : (andCode a b).unpair.1 ≠ 2 := by rw [unpair_fst_andCode]; decide
  have hparts := andParts_eq a b
  have hand : andCode a b = andCode (andLeftPart (andCode a b)) (andRightPart (andCode a b)) := by
    rw [hparts.1, hparts.2]
  have hlt1 : andLeftPart (andCode a b) < andCode a b := by
    rw [hparts.1]; exact lt_andCode_left a b
  have hlt2 : andRightPart (andCode a b) < andCode a b := by
    rw [hparts.2]; exact lt_andCode_right a b
  rw [isPECodeBool]
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_left_of_eq_true _ _ (eq_true hand), dite_eq_left_of_eq_true (eq_true hlt1),
    dite_eq_left_of_eq_true (eq_true hlt2), hparts.1, hparts.2]

private lemma isPECodeBool_orCode (a b : ℕ) :
    isPECodeBool (orCode a b) = (isPECodeBool a && isPECodeBool b) := by
  have h1 : orCode a b ≠ falsumCode := orCode_ne_falsumCode a b
  have h2 : orCode a b ≠ topCode := orCode_ne_topCode a b
  have h3 : (orCode a b).unpair.1 ≠ 1 := by rw [unpair_fst_orCode]; decide
  have h4 : (orCode a b).unpair.1 ≠ 2 := by rw [unpair_fst_orCode]; decide
  have hna : orCode a b ≠ andCode (andLeftPart (orCode a b)) (andRightPart (orCode a b)) :=
    orCode_ne_andCode a b _ _
  have hparts := orParts_eq a b
  have hor : orCode a b = orCode (orLeftPart (orCode a b)) (orRightPart (orCode a b)) := by
    rw [hparts.1, hparts.2]
  have hlt1 : orLeftPart (orCode a b) < orCode a b := by
    rw [hparts.1]; exact lt_orCode_left a b
  have hlt2 : orRightPart (orCode a b) < orCode a b := by
    rw [hparts.2]; exact lt_orCode_right a b
  rw [isPECodeBool]
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_right_of_eq_false _ _ (eq_false hna), ite_eq_left_of_eq_true _ _ (eq_true hor),
    dite_eq_left_of_eq_true (eq_true hlt1), dite_eq_left_of_eq_true (eq_true hlt2),
    hparts.1, hparts.2]

private lemma isPECodeBool_exCode (a : ℕ) :
    isPECodeBool (exCode a) = isPECodeBool a := by
  have h1 : exCode a ≠ falsumCode := exCode_ne_falsumCode a
  have h2 : exCode a ≠ topCode := exCode_ne_topCode a
  have h3 : (exCode a).unpair.1 ≠ 1 := by rw [unpair_fst_exCode]; decide
  have h4 : (exCode a).unpair.1 ≠ 2 := by rw [unpair_fst_exCode]; decide
  have hna : exCode a ≠ andCode (andLeftPart (exCode a)) (andRightPart (exCode a)) :=
    exCode_ne_andCode a _ _
  have hno : exCode a ≠ orCode (orLeftPart (exCode a)) (orRightPart (exCode a)) :=
    exCode_ne_orCode a _ _
  have hpart := exPart_eq a
  have hex : exCode a = exCode (exSubPart (exCode a)) := by rw [hpart]
  have hlt : exSubPart (exCode a) < exCode a := by rw [hpart]; exact lt_exCode a
  rw [isPECodeBool]
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_right_of_eq_false _ _ (eq_false hna), ite_eq_right_of_eq_false _ _ (eq_false hno),
    ite_eq_left_of_eq_true _ _ (eq_true hex), dite_eq_left_of_eq_true (eq_true hlt), hpart]

private lemma isPECodeBool_eq_true_cases {c : ℕ}
    (hbot : c ≠ falsumCode) (htop : c ≠ topCode)
    (heq : c.unpair.1 ≠ 1) (hrel : c.unpair.1 ≠ 2) (htrue : isPECodeBool c = true) :
    (c = andCode (andLeftPart c) (andRightPart c) ∧ andLeftPart c < c ∧ andRightPart c < c ∧
      isPECodeBool (andLeftPart c) = true ∧ isPECodeBool (andRightPart c) = true) ∨
    (c = orCode (orLeftPart c) (orRightPart c) ∧ orLeftPart c < c ∧ orRightPart c < c ∧
      isPECodeBool (orLeftPart c) = true ∧ isPECodeBool (orRightPart c) = true) ∨
    (c = exCode (exSubPart c) ∧ exSubPart c < c ∧ isPECodeBool (exSubPart c) = true) := by
  rw [isPECodeBool] at htrue
  dsimp only at htrue
  rw [ite_eq_right_of_eq_false _ _ (eq_false hbot), ite_eq_right_of_eq_false _ _ (eq_false htop),
    ite_eq_right_of_eq_false _ _ (eq_false heq),
    ite_eq_right_of_eq_false _ _ (eq_false hrel)] at htrue
  by_cases hand : c = andCode (andLeftPart c) (andRightPart c)
  · have hlt1 : andLeftPart c < c := lt_of_lt_of_eq (lt_andCode_left _ _) hand.symm
    have hlt2 : andRightPart c < c := lt_of_lt_of_eq (lt_andCode_right _ _) hand.symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hand), dite_eq_left_of_eq_true (eq_true hlt1),
      dite_eq_left_of_eq_true (eq_true hlt2), Bool.and_eq_true] at htrue
    exact Or.inl ⟨hand, hlt1, hlt2, htrue.1, htrue.2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hand)] at htrue
    by_cases hor : c = orCode (orLeftPart c) (orRightPart c)
    · have hlt1 : orLeftPart c < c := lt_of_lt_of_eq (lt_orCode_left _ _) hor.symm
      have hlt2 : orRightPart c < c := lt_of_lt_of_eq (lt_orCode_right _ _) hor.symm
      rw [ite_eq_left_of_eq_true _ _ (eq_true hor), dite_eq_left_of_eq_true (eq_true hlt1),
        dite_eq_left_of_eq_true (eq_true hlt2), Bool.and_eq_true] at htrue
      exact Or.inr (Or.inl ⟨hor, hlt1, hlt2, htrue.1, htrue.2⟩)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hor)] at htrue
      by_cases hex : c = exCode (exSubPart c)
      · have hlt1 : exSubPart c < c := lt_of_lt_of_eq (lt_exCode _) hex.symm
        rw [ite_eq_left_of_eq_true _ _ (eq_true hex),
          dite_eq_left_of_eq_true (eq_true hlt1)] at htrue
        exact Or.inr (Or.inr ⟨hex, hlt1, htrue⟩)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hex)] at htrue
        cases htrue

private lemma isPECodeBool_eq_true_iff_of_isBoundedFormulaCode {L : Language.{0, 0}}
    [ComputableLanguage L] :
    ∀ (c : ℕ) {k : ℕ} (φ : L.BoundedFormula Empty k),
      encodeBoundedFormula φ = c → (isPECodeBool c = true ↔ φ.IsPositiveExistential) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro k φ hφ
    by_cases hbot : c = falsumCode
    · have hf : φ = ⊥ := encodeBoundedFormula_injective (hφ.trans hbot)
      subst hf
      rw [isPECodeBool]
      simp [hbot]
    · by_cases htop : c = topCode
      · have ht : φ = ⊤ := encodeBoundedFormula_injective (hφ.trans htop)
        subst ht
        rw [isPECodeBool]
        simp [htop]
      · by_cases heq : c.unpair.1 = 1
        · have hf : φ.IsPositiveExistential := isAtomic_of_encode_unpair_one (hφ.symm ▸ heq)
          rw [isPECodeBool]
          simp [hbot, htop, heq, hf]
        · by_cases hrel : c.unpair.1 = 2
          · have hf : φ.IsPositiveExistential := isAtomic_of_encode_unpair_two (hφ.symm ▸ hrel)
            rw [isPECodeBool]
            simp [hbot, htop, hrel, hf]
          · constructor
            · intro htrue
              rcases isPECodeBool_eq_true_cases hbot htop heq hrel htrue with
                ⟨hand, hc₁, hc₂, hb1, hb2⟩ | ⟨hor, hd₁, hd₂, hb1, hb2⟩ | ⟨hex, he₁, hb1⟩
              · obtain ⟨ψ₁, ψ₂, rfl, h1, h2⟩ :=
                  (encodeBoundedFormula_eq_andCode_iff φ _ _).mp (hφ.trans hand)
                exact .inf ((ih _ hc₁ ψ₁ h1).1 hb1) ((ih _ hc₂ ψ₂ h2).1 hb2)
              · obtain ⟨ψ₁, ψ₂, rfl, h1, h2⟩ :=
                  (encodeBoundedFormula_eq_orCode_iff φ _ _).mp (hφ.trans hor)
                exact .sup ((ih _ hd₁ ψ₁ h1).1 hb1) ((ih _ hd₂ ψ₂ h2).1 hb2)
              · obtain ⟨ψ, rfl, h1⟩ :=
                  (encodeBoundedFormula_eq_exCode_iff φ _).mp (hφ.trans hex)
                exact .ex ((ih _ he₁ ψ h1).1 hb1)
            · intro hpos
              cases hpos with
              | bot => rw [encodeBoundedFormula_bot] at hφ; exact (hbot hφ.symm).elim
              | top => rw [encodeBoundedFormula_top] at hφ; exact (htop hφ.symm).elim
              | of_isAtomic ha =>
                cases ha with
                | equal t₁ t₂ =>
                  change encodeBoundedFormula (BoundedFormula.equal t₁ t₂) = c at hφ
                  rw [encodeBoundedFormula_equal, equalCode_def] at hφ
                  subst hφ
                  simp [Nat.unpair_pair] at heq
                | rel R ts =>
                  change encodeBoundedFormula (BoundedFormula.rel R ts) = c at hφ
                  rw [encodeBoundedFormula_rel, relCode_def] at hφ
                  subst hφ
                  simp [Nat.unpair_pair] at hrel
              | @inf _ ψ₁ ψ₂ h₁ h₂ =>
                have hc_eq : c = andCode (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂) :=
                  hφ.symm.trans (encodeBoundedFormula_inf ψ₁ ψ₂)
                rw [hc_eq, isPECodeBool_andCode, Bool.and_eq_true]
                exact ⟨(ih _ (hc_eq ▸ lt_andCode_left _ _) ψ₁ rfl).2 h₁,
                  (ih _ (hc_eq ▸ lt_andCode_right _ _) ψ₂ rfl).2 h₂⟩
              | @sup _ ψ₁ ψ₂ h₁ h₂ =>
                have hc_eq : c = orCode (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂) :=
                  hφ.symm.trans (encodeBoundedFormula_sup ψ₁ ψ₂)
                rw [hc_eq, isPECodeBool_orCode, Bool.and_eq_true]
                exact ⟨(ih _ (hc_eq ▸ lt_orCode_left _ _) ψ₁ rfl).2 h₁,
                  (ih _ (hc_eq ▸ lt_orCode_right _ _) ψ₂ rfl).2 h₂⟩
              | @ex _ ψ h₁ =>
                have hc_eq : c = exCode (encodeBoundedFormula ψ) :=
                  hφ.symm.trans (encodeBoundedFormula_ex ψ)
                rw [hc_eq, isPECodeBool_exCode]
                exact (ih _ (hc_eq ▸ lt_exCode _) ψ rfl).2 h₁

private def peStep (hist : List Bool) : Bool :=
  let c := hist.length
  if c = falsumCode then true
  else if c = topCode then true
  else if c.unpair.1 = 1 then true
  else if c.unpair.1 = 2 then true
  else
    let c₁ := andLeftPart c
    let c₂ := andRightPart c
    if c = andCode c₁ c₂ then hist.getD c₁ false && hist.getD c₂ false
    else
      let d₁ := orLeftPart c
      let d₂ := orRightPart c
      if c = orCode d₁ d₂ then hist.getD d₁ false && hist.getD d₂ false
      else
        let e₁ := exSubPart c
        if c = exCode e₁ then hist.getD e₁ false else false

private lemma peStep_map_eq (c : ℕ) :
    peStep ((List.range c).map isPECodeBool) = isPECodeBool c := by
  have hgetD : ∀ j, ((List.range c).map isPECodeBool).getD j false =
      if j < c then isPECodeBool j else false := by
    intro j
    by_cases hj : j < c <;> simp [hj, List.getD_eq_getElem?_getD]
  rw [peStep]
  conv_rhs => rw [isPECodeBool]
  simp only [List.length_map, List.length_range, hgetD]
  rfl

private lemma primrec_peStep : Primrec peStep := by
  have hlen : Primrec (List.length : List Bool → ℕ) := Primrec.list_length
  let hu1 (f : List Bool → ℕ) (hf : Primrec f) :=
    Primrec.fst.comp (Primrec.unpair.comp hf)
  let hu2 (f : List Bool → ℕ) (hf : Primrec f) :=
    Primrec.snd.comp (Primrec.unpair.comp hf)
  have hc₁ : Primrec fun h : List Bool ↦ andLeftPart h.length :=
    hu1 _ (hu2 _ (hu1 _ (hu2 _ hlen)))
  have hc₂ : Primrec fun h : List Bool ↦ andRightPart h.length :=
    hu1 _ (hu2 _ (hu2 _ (hu2 _ (hu1 _ (hu2 _ hlen)))))
  have hd₁ : Primrec fun h : List Bool ↦ orLeftPart h.length :=
    hu1 _ (hu2 _ (hu1 _ (hu2 _ hlen)))
  have hd₂ : Primrec fun h : List Bool ↦ orRightPart h.length :=
    hu2 _ (hu2 _ hlen)
  have he₁ : Primrec fun h : List Bool ↦ exSubPart h.length :=
    hu1 _ (hu2 _ (hu2 _ (hu1 _ (hu2 _ hlen))))
  have hget (f : List Bool → ℕ) (hf : Primrec f) :
      Primrec fun h : List Bool ↦ h.getD (f h) false :=
    (Primrec.list_getD false).comp Primrec.id hf
  refine (Primrec.ite (Primrec.eq.comp hlen (Primrec.const falsumCode)) (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp hlen (Primrec.const topCode)) (Primrec.const true)
      (Primrec.ite (Primrec.eq.comp (hu1 _ hlen) (Primrec.const 1)) (Primrec.const true)
        (Primrec.ite (Primrec.eq.comp (hu1 _ hlen) (Primrec.const 2)) (Primrec.const true)
          (Primrec.ite (Primrec.eq.comp hlen (primrec₂_andCode.comp hc₁ hc₂))
            (Primrec.and.comp (hget _ hc₁) (hget _ hc₂))
            (Primrec.ite (Primrec.eq.comp hlen (primrec₂_orCode.comp hd₁ hd₂))
              (Primrec.and.comp (hget _ hd₁) (hget _ hd₂))
              (Primrec.ite (Primrec.eq.comp hlen (primrec_exCode.comp he₁))
                (hget _ he₁) (Primrec.const false)))))))).of_eq fun h ↦ rfl

private lemma primrec_isPECodeBool : Primrec isPECodeBool := by
  have hstep : Primrec₂ fun (_ : Unit) (hist : List Bool) ↦ some (peStep hist) :=
    (Primrec.option_some.comp (primrec_peStep.comp Primrec.snd)).to₂
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) c ↦ isPECodeBool c) hstep fun _ c ↦ by
    simp only [peStep_map_eq]
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- Over any computable language `L`, the set of Gödel codes of positive-existential `L`-sentences
is computable (`ComputablePred`). -/
theorem computablePred_isPosExistSentenceCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred (isPosExistSentenceCode L) := by
  have hpred : ComputablePred fun c ↦ isSentenceCode L c ∧ isPECodeBool c = true := by
    have hpe : ComputablePred fun c ↦ isPECodeBool c = true :=
      Computable.computablePred (primrec_isPECodeBool.to_comp.of_eq fun _ ↦ by simp)
    classical
    exact Computable.computablePred <|
      (Primrec.and.to_comp.comp (computablePred_isSentenceCode L).decide hpe.decide).of_eq
        fun _ ↦ by simp
  refine hpred.of_eq fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨σ, rfl⟩, hpe⟩
    exact ⟨σ, (isPECodeBool_eq_true_iff_of_isBoundedFormulaCode _ σ rfl).1 hpe, rfl⟩
  · rintro ⟨σ, hpe, rfl⟩
    exact ⟨⟨σ, rfl⟩, (isPECodeBool_eq_true_iff_of_isBoundedFormulaCode _ σ rfl).2 hpe⟩

/-- If `L.completeTheory M` is decidable for a nonempty `L`-structure `M` over a computable
language `L`, then `theoryCodes L (L.posExistTheory M)` is computable. -/
theorem Theory.computablePred_posExistTheory_of_isDecidable (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M]
    (hdec : (L.completeTheory M).IsDecidable) :
    ComputablePred (theoryCodes L (L.posExistTheory M)) := by
  have hth : ComputablePred (theoryCodes L (L.completeTheory M)) :=
    (Theory.completeTheory_isDeductivelyClosed M).isDecidable_iff.mp hdec
  have hand : ComputablePred fun c ↦
      isPosExistSentenceCode L c ∧ theoryCodes L (L.completeTheory M) c := by
    classical
    exact Computable.computablePred <|
      (Primrec.and.to_comp.comp
        (computablePred_isPosExistSentenceCode L).decide hth.decide).of_eq fun _ ↦ by simp
  refine hand.of_eq fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨σ, hpe, rfl⟩, ⟨τ, hτ, heq⟩⟩
    have hts : τ = σ := encodeSentence_injective heq
    subst hts
    exact ⟨τ, ⟨hpe, Language.mem_completeTheory.mp hτ⟩, rfl⟩
  · rintro ⟨σ, ⟨hpe, hsat⟩, rfl⟩
    exact ⟨⟨σ, hpe, rfl⟩, ⟨σ, Language.mem_completeTheory.mpr hsat, rfl⟩⟩

/-- Contrapositively, if `theoryCodes L (L.posExistTheory M)` is not computable for a nonempty
`L`-structure `M`, then `L.completeTheory M` is undecidable. -/
theorem Theory.isUndecidable_completeTheory_of_not_computablePred_posExistTheory
    (L : Language.{0, 0}) [ComputableLanguage L] (M : Type*) [Nonempty M] [L.Structure M]
    (hund : ¬ ComputablePred (theoryCodes L (L.posExistTheory M))) :
    (L.completeTheory M).IsUndecidable :=
  fun hdec ↦ hund (Theory.computablePred_posExistTheory_of_isDecidable L M hdec)

end EffectivePosExistSyntax

end FirstOrder.Language

end
