module

public import PaperLib.ModelTheory.Arithmetic.SyntaxCoding
public import PaperLib.ModelTheory.Arithmetic.SubstCoding

import PaperLib.Computability.Primrec.Arithmetic

/-!
# Primitive-Recursive Coding of Logical Axioms and Peano Arithmetic Axioms

This module proves that the Gödel-code recognizers `IsLogicalAxiomCode` (for Hilbert logical
axioms `IsLogicalAxiom` in `Language.arithmetic`) and `IsPeanoAxiomCode` (for `peanoTheory`
axioms) are primitive recursive, and exports their strong `IsOrderSigma1` arithmetical
representations.

## Main declarations

- `FirstOrder.Arithmetic.IsLogicalAxiomCode`,
  `FirstOrder.Arithmetic.primrecRel_isLogicalAxiomCode`: exact binary primitive-recursive
  recognizer for Hilbert logical axioms of arity `k` in `Language.arithmetic`.
- `FirstOrder.Arithmetic.IsPeanoAxiomCode`,
  `FirstOrder.Arithmetic.primrecPred_isPeanoAxiomCode`: exact unary primitive-recursive
  recognizer for `peanoTheory` axioms.
- `FirstOrder.Arithmetic.logicalAxiomFormula`, `FirstOrder.Arithmetic.peanoAxiomFormula`,
  `FirstOrder.Arithmetic.shiftFormulaCodeFormula`,
  `FirstOrder.Arithmetic.weakenZeroCodeFormula`: canonical `IsOrderSigma1` formulas in
  `Language.arithmetic` representing logical axioms, `peanoTheory` axioms, `shiftFormulaCode`,
  and `weakenZeroCode`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula
open PaperLib.FirstOrder.Language (IsLogicalAxiom)
open PaperLib.FirstOrder.Language.BoundedFormula (weakenLast substLast)

/-! ### 1. Primitive-Recursive Recognizer for Logical Axioms -/

section LogicalAxiomCoding

/-- Predicate asserting that `c` is the Gödel code of a logical axiom of bound arity `k` in
`Language.arithmetic`. -/
def IsLogicalAxiomCode (k c : ℕ) : Prop :=
  ∃ φ : Language.arithmetic.BoundedFormula Empty k,
    IsLogicalAxiom φ ∧ encodeBoundedFormula φ = c

/-- Definitional equation unfolding `IsLogicalAxiomCode`. -/
theorem isLogicalAxiomCode_def (k c : ℕ) :
    IsLogicalAxiomCode k c =
      ∃ φ : Language.arithmetic.BoundedFormula Empty k,
        IsLogicalAxiom φ ∧ encodeBoundedFormula φ = c := rfl

private lemma nat_pair_le_left (a b : ℕ) : a ≤ Nat.pair a b := by
  have h := Nat.unpair_left_le (Nat.pair a b); simpa using h

private lemma nat_pair_le_right (a b : ℕ) : b ≤ Nat.pair a b := by
  have h := Nat.unpair_right_le (Nat.pair a b); simpa using h

private lemma le_impCode_left (a b : ℕ) : a ≤ impCode a b :=
  le_trans (nat_pair_le_left a b) (nat_pair_le_right 3 _)

private lemma le_impCode_right (a b : ℕ) : b ≤ impCode a b :=
  le_trans (nat_pair_le_right a b) (nat_pair_le_right 3 _)

private lemma le_allCode (a : ℕ) : a ≤ allCode a := nat_pair_le_right 4 a

private lemma le_eqCode_left (a b : ℕ) : a ≤ Nat.pair 1 (Nat.pair a b) :=
  le_trans (nat_pair_le_left a b) (nat_pair_le_right 1 _)

private lemma le_eqCode_right (a b : ℕ) : b ≤ Nat.pair 1 (Nat.pair a b) :=
  le_trans (nat_pair_le_right a b) (nat_pair_le_right 1 _)

private lemma substVarTermCode_eq_or_le (k s t : ℕ) :
    substVarTermCode k s t = substVarTermCode k (Nat.pair 1 0) t ∨
      s ≤ substVarTermCode k s t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [substVarTermCode_unfold k s t, substVarTermCode_unfold k (Nat.pair 1 0) t]
    by_cases h0 : t.unpair.1 = 0
    · simp only [h0, ↓reduceIte]
      by_cases heq : t.unpair.2 = k
      · right; simp [heq]
      · left; simp [heq]
    · by_cases h34 : t.unpair.1 = 3 ∨ t.unpair.1 = 4
      · have h1lt : t.unpair.2.unpair.1 < t :=
          lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have h2lt : t.unpair.2.unpair.2 < t :=
          lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        simp only [h0, h34, ↓reduceIte]
        rcases ih _ h1lt with h1 | h1
        · rcases ih _ h2lt with h2 | h2
          · left; rw [h1, h2]
          · right; exact le_trans h2 (le_trans (nat_pair_le_right _ _) (nat_pair_le_right _ _))
        · right; exact le_trans h1 (le_trans (nat_pair_le_left _ _) (nat_pair_le_right _ _))
      · left; simp [h0, h34]

private lemma substVarFormulaCode_eq_or_le (k s c : ℕ) :
    substVarFormulaCode k s c = substVarFormulaCode k (Nat.pair 1 0) c ∨
      s ≤ substVarFormulaCode k s c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rw [substVarFormulaCode_unfold k s c, substVarFormulaCode_unfold k (Nat.pair 1 0) c]
    by_cases h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2
    · simp only [h12, ↓reduceIte]
      rcases substVarTermCode_eq_or_le k s c.unpair.2.unpair.1 with h1 | h1
      · rcases substVarTermCode_eq_or_le k s c.unpair.2.unpair.2 with h2 | h2
        · left; rw [h1, h2]
        · right; exact le_trans h2 (le_trans (nat_pair_le_right _ _) (nat_pair_le_right _ _))
      · right; exact le_trans h1 (le_trans (nat_pair_le_left _ _) (nat_pair_le_right _ _))
    · by_cases h3 : c.unpair.1 = 3
      · have h1lt : c.unpair.2.unpair.1 < c :=
          lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have h2lt : c.unpair.2.unpair.2 < c :=
          lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        simp only [h3, show ¬ (3 = 1 ∨ 3 = 2) by decide, ↓reduceIte]
        rcases ih _ h1lt with h1 | h1
        · rcases ih _ h2lt with h2 | h2
          · left; rw [h1, h2]
          · right; exact le_trans h2 (le_trans (nat_pair_le_right _ _) (nat_pair_le_right _ _))
        · right; exact le_trans h1 (le_trans (nat_pair_le_left _ _) (nat_pair_le_right _ _))
      · by_cases h4 : c.unpair.1 = 4
        · have hlt : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
          simp only [h4, show ¬ (4 = 1 ∨ 4 = 2) by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
          rcases ih _ hlt with h | h
          · left; rw [h]
          · right; exact le_trans h (nat_pair_le_right _ _)
        · left; simp [h12, h3, h4]

private def IsEqCongCode (k c : ℕ) : Prop :=
  (c = Nat.pair 1 (Nat.pair (Nat.pair 1 0) (Nat.pair 1 0))) ∨
  (c = Nat.pair 1 (Nat.pair (Nat.pair 2 0) (Nat.pair 2 0))) ∨
  (∃ u₁ ≤ c, ∃ u₂ ≤ c, ∃ v₁ ≤ c, ∃ v₂ ≤ c,
    IsTermCode k u₁ ∧ IsTermCode k u₂ ∧ IsTermCode k v₁ ∧ IsTermCode k v₂ ∧
    (c = impCode (Nat.pair 1 (Nat.pair u₁ v₁)) (impCode (Nat.pair 1 (Nat.pair u₂ v₂))
        (Nat.pair 1 (Nat.pair (Nat.pair 3 (Nat.pair u₁ u₂)) (Nat.pair 3 (Nat.pair v₁ v₂))))) ∨
     c = impCode (Nat.pair 1 (Nat.pair u₁ v₁)) (impCode (Nat.pair 1 (Nat.pair u₂ v₂))
        (Nat.pair 1 (Nat.pair (Nat.pair 4 (Nat.pair u₁ u₂)) (Nat.pair 4 (Nat.pair v₁ v₂))))) ∨
     c = impCode (Nat.pair 1 (Nat.pair u₁ v₁)) (impCode (Nat.pair 1 (Nat.pair u₂ v₂))
        (impCode (Nat.pair 2 (Nat.pair u₁ u₂)) (Nat.pair 2 (Nat.pair v₁ v₂))))))

private def IsPropAxCode (k c : ℕ) : Prop :=
  (∃ φ ≤ c, ∃ ψ ≤ c, IsFormulaCode k φ ∧ IsFormulaCode k ψ ∧
    c = impCode φ (impCode ψ φ)) ∨
  (∃ φ ≤ c, ∃ ψ ≤ c, ∃ χ ≤ c, IsFormulaCode k φ ∧ IsFormulaCode k ψ ∧ IsFormulaCode k χ ∧
    c = impCode (impCode φ (impCode ψ χ)) (impCode (impCode φ ψ) (impCode φ χ))) ∨
  (∃ φ ≤ c, IsFormulaCode k φ ∧ c = impCode (negCode (negCode φ)) φ)

private def IsQuantAxCode (k c : ℕ) : Prop :=
  (∃ φ ≤ c, ∃ ψ ≤ c, IsFormulaCode (k + 1) φ ∧ IsFormulaCode (k + 1) ψ ∧
    c = impCode (allCode (impCode φ ψ)) (impCode (allCode φ) (allCode ψ))) ∨
  (∃ φ ≤ c, IsFormulaCode k φ ∧ c = impCode φ (allCode (shiftFormulaCode k φ))) ∨
  (∃ φ ≤ c, IsFormulaCode k φ ∧ c = impCode (allCode (shiftFormulaCode k φ)) φ) ∨
  (∃ φ ≤ c, ∃ t ≤ c + Nat.pair 1 0, IsFormulaCode (k + 1) φ ∧ IsTermCode k t ∧
    c = impCode (allCode φ) (substVarFormulaCode k t φ))

private def IsEqBasicAxCode (k c : ℕ) : Prop :=
  (∃ t ≤ c, IsTermCode k t ∧ c = Nat.pair 1 (Nat.pair t t)) ∨
  (∃ t₁ ≤ c, ∃ t₂ ≤ c, IsTermCode k t₁ ∧ IsTermCode k t₂ ∧
    c = impCode (Nat.pair 1 (Nat.pair t₁ t₂)) (Nat.pair 1 (Nat.pair t₂ t₁))) ∨
  (∃ t₁ ≤ c, ∃ t₂ ≤ c, ∃ t₃ ≤ c, IsTermCode k t₁ ∧ IsTermCode k t₂ ∧ IsTermCode k t₃ ∧
    c = impCode (Nat.pair 1 (Nat.pair t₁ t₂))
      (impCode (Nat.pair 1 (Nat.pair t₂ t₃)) (Nat.pair 1 (Nat.pair t₁ t₃))))

private lemma isLogicalAxiomCode_iff_cases (k c : ℕ) :
    IsLogicalAxiomCode k c ↔
      IsPropAxCode k c ∨ IsQuantAxCode k c ∨ IsEqBasicAxCode k c ∨ IsEqCongCode k c := by
  constructor
  · rintro ⟨φ, hax, rfl⟩
    cases hax with
    | propK φ ψ =>
      exact Or.inl (Or.inl ⟨encodeBoundedFormula φ, le_impCode_left _ _,
        encodeBoundedFormula ψ, le_trans (le_impCode_left _ _) (le_impCode_right _ _),
        ⟨φ, rfl⟩, ⟨ψ, rfl⟩, rfl⟩)
    | propS φ ψ χ =>
      exact Or.inl (Or.inr (Or.inl ⟨encodeBoundedFormula φ,
        le_trans (le_impCode_left _ _) (le_impCode_left _ _),
        encodeBoundedFormula ψ,
        le_trans (le_trans (le_impCode_left _ _) (le_impCode_right _ _)) (le_impCode_left _ _),
        encodeBoundedFormula χ,
        le_trans (le_trans (le_impCode_right _ _) (le_impCode_right _ _)) (le_impCode_left _ _),
        ⟨φ, rfl⟩, ⟨ψ, rfl⟩, ⟨χ, rfl⟩, rfl⟩))
    | propDN φ =>
      exact Or.inl (Or.inr (Or.inr ⟨encodeBoundedFormula φ, le_impCode_right _ _, ⟨φ, rfl⟩, rfl⟩))
    | allDist φ ψ =>
      exact Or.inr (Or.inl (Or.inl ⟨encodeBoundedFormula φ,
        le_trans (le_trans (le_impCode_left _ _) (le_allCode _)) (le_impCode_left _ _),
        encodeBoundedFormula ψ,
        le_trans (le_trans (le_impCode_right _ _) (le_allCode _)) (le_impCode_left _ _),
        ⟨φ, rfl⟩, ⟨ψ, rfl⟩, rfl⟩))
    | allVac φ =>
      exact Or.inr (Or.inl (Or.inr (Or.inl ⟨encodeBoundedFormula φ, le_impCode_left _ _, ⟨φ, rfl⟩,
        by rw [shiftFormulaCode_encodeBoundedFormula_weakenLast, allCode_encodeBoundedFormula,
            impCode_encodeBoundedFormula]⟩)))
    | allNonempty φ =>
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨encodeBoundedFormula φ, le_impCode_right _ _,
        ⟨φ, rfl⟩, by
          rw [shiftFormulaCode_encodeBoundedFormula_weakenLast, allCode_encodeBoundedFormula,
            impCode_encodeBoundedFormula]⟩))))
    | allInst φ t =>
      refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ?_))))
      rcases substVarFormulaCode_eq_or_le k (encodeTerm t) (encodeBoundedFormula φ) with heq | hle
      · refine ⟨encodeBoundedFormula φ, le_trans (le_allCode _) (le_impCode_left _ _),
          Nat.pair 1 0, Nat.le_add_left _ _, ⟨φ, rfl⟩, ⟨0, rfl⟩, ?_⟩
        rw [← heq, substVarFormulaCode_encodeBoundedFormula_substLast,
          allCode_encodeBoundedFormula, impCode_encodeBoundedFormula]
      · refine ⟨encodeBoundedFormula φ, le_trans (le_allCode _) (le_impCode_left _ _),
          encodeTerm t, ?_, ⟨φ, rfl⟩, ⟨t, rfl⟩, ?_⟩
        · have h1 : encodeTerm t ≤ encodeBoundedFormula
              (PaperLib.FirstOrder.Language.BoundedFormula.substLast φ t) := by
            rwa [substVarFormulaCode_encodeBoundedFormula_substLast] at hle
          exact le_trans (le_trans h1 (le_impCode_right _ _)) (Nat.le_add_right _ _)
        · rw [substVarFormulaCode_encodeBoundedFormula_substLast,
            allCode_encodeBoundedFormula, impCode_encodeBoundedFormula]
    | eqRefl t =>
      exact Or.inr (Or.inr (Or.inl (Or.inl ⟨encodeTerm t, le_eqCode_left _ _, ⟨t, rfl⟩, rfl⟩)))
    | eqSymm t₁ t₂ =>
      exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl
        ⟨encodeTerm t₁, le_trans (le_eqCode_left _ _) (le_impCode_left _ _),
         encodeTerm t₂, le_trans (le_eqCode_right _ _) (le_impCode_left _ _),
         ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, rfl⟩))))
    | eqTrans t₁ t₂ t₃ =>
      exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr
        ⟨encodeTerm t₁, le_trans (le_eqCode_left _ _) (le_impCode_left _ _),
         encodeTerm t₂, le_trans (le_eqCode_right _ _) (le_impCode_left _ _),
         encodeTerm t₃,
         le_trans (le_trans (le_eqCode_right _ _) (le_impCode_left _ _)) (le_impCode_right _ _),
         ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, ⟨t₃, rfl⟩, rfl⟩))))
    | eqFunc f ts₁ ts₂ =>
      refine Or.inr (Or.inr (Or.inr ?_))
      rcases f with f | f
      · cases f with
        | zero => exact Or.inl rfl
        | one => exact Or.inr (Or.inl rfl)
        | add =>
          exact Or.inr (Or.inr ⟨encodeTerm (ts₁ 0),
            le_trans (le_eqCode_left _ _) (le_impCode_left _ _),
            encodeTerm (ts₁ 1),
              le_trans (le_trans (le_eqCode_left _ _) (le_impCode_left _ _)) (le_impCode_right _ _),
            encodeTerm (ts₂ 0), le_trans (le_eqCode_right _ _) (le_impCode_left _ _),
            encodeTerm (ts₂ 1),
              le_trans (le_trans (le_eqCode_right _ _) (le_impCode_left _ _))
                (le_impCode_right _ _),
            ⟨ts₁ 0, rfl⟩, ⟨ts₁ 1, rfl⟩, ⟨ts₂ 0, rfl⟩, ⟨ts₂ 1, rfl⟩, Or.inl rfl⟩)
        | mul =>
          exact Or.inr (Or.inr ⟨encodeTerm (ts₁ 0),
            le_trans (le_eqCode_left _ _) (le_impCode_left _ _),
            encodeTerm (ts₁ 1),
              le_trans (le_trans (le_eqCode_left _ _) (le_impCode_left _ _)) (le_impCode_right _ _),
            encodeTerm (ts₂ 0), le_trans (le_eqCode_right _ _) (le_impCode_left _ _),
            encodeTerm (ts₂ 1),
              le_trans (le_trans (le_eqCode_right _ _) (le_impCode_left _ _))
                (le_impCode_right _ _),
            ⟨ts₁ 0, rfl⟩, ⟨ts₁ 1, rfl⟩, ⟨ts₂ 0, rfl⟩, ⟨ts₂ 1, rfl⟩, Or.inr (Or.inl rfl)⟩)
      · exact f.elim
    | eqRel R ts₁ ts₂ =>
      refine Or.inr (Or.inr (Or.inr ?_))
      rcases R with r | r; · exact r.elim
      cases r
      exact Or.inr (Or.inr ⟨encodeTerm (ts₁ 0),
        le_trans (le_eqCode_left _ _) (le_impCode_left _ _),
        encodeTerm (ts₁ 1),
          le_trans (le_trans (le_eqCode_left _ _) (le_impCode_left _ _)) (le_impCode_right _ _),
        encodeTerm (ts₂ 0), le_trans (le_eqCode_right _ _) (le_impCode_left _ _),
        encodeTerm (ts₂ 1),
          le_trans (le_trans (le_eqCode_right _ _) (le_impCode_left _ _)) (le_impCode_right _ _),
        ⟨ts₁ 0, rfl⟩, ⟨ts₁ 1, rfl⟩, ⟨ts₂ 0, rfl⟩, ⟨ts₂ 1, rfl⟩, Or.inr (Or.inr rfl)⟩)
  · rintro ((⟨_, _, _, _, ⟨φ, rfl⟩, ⟨ψ, rfl⟩, rfl⟩ |
      ⟨_, _, _, _, _, _, ⟨φ, rfl⟩, ⟨ψ, rfl⟩, ⟨χ, rfl⟩, rfl⟩ |
      ⟨_, _, ⟨φ, rfl⟩, rfl⟩) |
      (⟨_, _, _, _, ⟨φ, rfl⟩, ⟨ψ, rfl⟩, rfl⟩ |
      ⟨_, _, ⟨φ, rfl⟩, rfl⟩ |
      ⟨_, _, ⟨φ, rfl⟩, rfl⟩ |
      ⟨_, _, _, _, ⟨φ, rfl⟩, ⟨t, rfl⟩, rfl⟩) |
      (⟨_, _, ⟨t, rfl⟩, rfl⟩ |
      ⟨_, _, _, _, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, rfl⟩ |
      ⟨_, _, _, _, _, _, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, ⟨t₃, rfl⟩, rfl⟩) |
      (rfl | rfl | ⟨_, _, _, _, _, _, _, _, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩, ⟨v₁, rfl⟩, ⟨v₂, rfl⟩, h⟩))
    · exact ⟨_, .propK φ ψ, rfl⟩
    · exact ⟨_, .propS φ ψ χ, rfl⟩
    · exact ⟨_, .propDN φ, rfl⟩
    · exact ⟨_, .allDist φ ψ, rfl⟩
    · exact ⟨_, .allVac φ, by
        rw [shiftFormulaCode_encodeBoundedFormula_weakenLast, allCode_encodeBoundedFormula,
          impCode_encodeBoundedFormula]⟩
    · exact ⟨_, .allNonempty φ, by
        rw [shiftFormulaCode_encodeBoundedFormula_weakenLast, allCode_encodeBoundedFormula,
          impCode_encodeBoundedFormula]⟩
    · exact ⟨_, .allInst φ t, by
        rw [substVarFormulaCode_encodeBoundedFormula_substLast, allCode_encodeBoundedFormula,
          impCode_encodeBoundedFormula]⟩
    · exact ⟨_, .eqRefl t, rfl⟩
    · exact ⟨_, .eqSymm t₁ t₂, rfl⟩
    · exact ⟨_, .eqTrans t₁ t₂ t₃, rfl⟩
    · exact ⟨_, .eqFunc (Sum.inl semiringFunc.zero) finZeroElim finZeroElim, rfl⟩
    · exact ⟨_, .eqFunc (Sum.inl semiringFunc.one) finZeroElim finZeroElim, rfl⟩
    · rcases h with rfl | rfl | rfl
      · exact ⟨_, .eqFunc (Sum.inl semiringFunc.add) ![u₁, u₂] ![v₁, v₂], rfl⟩
      · exact ⟨_, .eqFunc (Sum.inl semiringFunc.mul) ![u₁, u₂] ![v₁, v₂], rfl⟩
      · exact ⟨_, .eqRel (Sum.inr Language.orderRel.le) ![u₁, u₂] ![v₁, v₂], rfl⟩

private lemma primrecPred_bddExists {α : Type*} [Primcodable α] {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : Primrec b) (hP : PrimrecPred (fun p : α × ℕ ↦ P p.1 p.2)) :
    PrimrecPred (fun a ↦ ∃ x ≤ b a, P a x) :=
  PrimrecRel.exists_le_bound hb hP

private lemma primrecPred_eq_comp {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : PrimrecPred (fun x : α ↦ f x = g x) :=
  PrimrecRel.comp Primrec.eq hf hg

private lemma primrecRel_isPropAxCode : PrimrecRel IsPropAxCode := by
  have h1 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ φ ≤ p.2, ∃ ψ ≤ p.2, IsFormulaCode p.1 φ ∧ IsFormulaCode p.1 ψ ∧
        p.2 = impCode φ (impCode ψ φ)) :=
    primrecPred_bddExists Primrec.snd <| primrecPred_bddExists (Primrec.snd.comp Primrec.fst) <|
      PrimrecPred.and (primrecRel_isFormulaCode.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        (PrimrecPred.and (primrecRel_isFormulaCode.comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (primrecPred_eq_comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (primrec₂_impCode.comp (Primrec.snd.comp Primrec.fst)
              (primrec₂_impCode.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))))
  have h2 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ φ ≤ p.2, ∃ ψ ≤ p.2, ∃ χ ≤ p.2,
        IsFormulaCode p.1 φ ∧ IsFormulaCode p.1 ψ ∧ IsFormulaCode p.1 χ ∧
        p.2 = impCode (impCode φ (impCode ψ χ)) (impCode (impCode φ ψ) (impCode φ χ))) := by
    refine primrecPred_bddExists Primrec.snd <|
      primrecPred_bddExists (Primrec.snd.comp Primrec.fst) <|
      primrecPred_bddExists (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) ?_
    let T := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ
    have hk : Primrec (fun x : T ↦ x.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hc : Primrec (fun x : T ↦ x.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hφ : Primrec (fun x : T ↦ x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hψ : Primrec (fun x : T ↦ x.1.2) := Primrec.snd.comp Primrec.fst
    have hχ : Primrec (fun x : T ↦ x.2) := Primrec.snd
    exact PrimrecPred.and (primrecRel_isFormulaCode.comp hk hφ)
      (PrimrecPred.and (primrecRel_isFormulaCode.comp hk hψ)
      (PrimrecPred.and (primrecRel_isFormulaCode.comp hk hχ)
        (primrecPred_eq_comp hc
          (primrec₂_impCode.comp (primrec₂_impCode.comp hφ (primrec₂_impCode.comp hψ hχ))
            (primrec₂_impCode.comp (primrec₂_impCode.comp hφ hψ)
              (primrec₂_impCode.comp hφ hχ))))))
  have h3 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ φ ≤ p.2, IsFormulaCode p.1 φ ∧ p.2 = impCode (negCode (negCode φ)) φ) :=
    primrecPred_bddExists Primrec.snd <|
      PrimrecPred.and (primrecRel_isFormulaCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrecPred_eq_comp (Primrec.snd.comp Primrec.fst)
          (primrec₂_impCode.comp (primrec_negCode.comp (primrec_negCode.comp Primrec.snd))
            Primrec.snd))
  exact PrimrecPred.or h1 (PrimrecPred.or h2 h3)

private lemma primrecPred_allInstAx : PrimrecPred (fun p : ℕ × ℕ ↦
    ∃ φ ≤ p.2, ∃ t ≤ p.2 + Nat.pair 1 0, IsFormulaCode (p.1 + 1) φ ∧ IsTermCode p.1 t ∧
      p.2 = impCode (allCode φ) (substVarFormulaCode p.1 t φ)) := by
  refine primrecPred_bddExists Primrec.snd <|
    primrecPred_bddExists (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.const (Nat.pair 1 0))) ?_
  have hbody : PrimrecPred (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦
      IsFormulaCode (x.1.1.1 + 1) x.1.2 ∧ IsTermCode x.1.1.1 x.2 ∧
      x.1.1.2 = impCode (allCode x.1.2) (substVarFormulaCode x.1.1.1 x.2 x.1.2)) := by
    have hk : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hc : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hφ : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.1.2) := Primrec.snd.comp Primrec.fst
    have ht : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.2) := Primrec.snd
    have hsub : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ substVarFormulaCode x.1.1.1 x.2 x.1.2) :=
      (primrec_substVarFormulaCode.comp (Primrec.pair (Primrec.pair hk ht) hφ)).of_eq
        fun _ ↦ rfl
    have hrhs : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦
        impCode (allCode x.1.2) (substVarFormulaCode x.1.1.1 x.2 x.1.2)) :=
      primrec₂_impCode.comp (primrec_allCode.comp hφ) hsub
    exact PrimrecPred.and (primrecRel_isFormulaCode.comp (Primrec.succ.comp hk) hφ)
      (PrimrecPred.and (primrecRel_isTermCode.comp hk ht) (primrecPred_eq_comp hc hrhs))
  exact hbody

private lemma primrecRel_isQuantAxCode : PrimrecRel IsQuantAxCode := by
  have h4 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ φ ≤ p.2, ∃ ψ ≤ p.2, IsFormulaCode (p.1 + 1) φ ∧ IsFormulaCode (p.1 + 1) ψ ∧
        p.2 = impCode (allCode (impCode φ ψ)) (impCode (allCode φ) (allCode ψ))) :=
    primrecPred_bddExists Primrec.snd <| primrecPred_bddExists (Primrec.snd.comp Primrec.fst) <|
      PrimrecPred.and
        (primrecRel_isFormulaCode.comp
          (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        (PrimrecPred.and
          (primrecRel_isFormulaCode.comp
            (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
          (primrecPred_eq_comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (primrec₂_impCode.comp
              (primrec_allCode.comp (primrec₂_impCode.comp (Primrec.snd.comp Primrec.fst)
                Primrec.snd))
              (primrec₂_impCode.comp (primrec_allCode.comp (Primrec.snd.comp Primrec.fst))
                (primrec_allCode.comp Primrec.snd)))))
  have h5 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ φ ≤ p.2, IsFormulaCode p.1 φ ∧ p.2 = impCode φ (allCode (shiftFormulaCode p.1 φ))) :=
    primrecPred_bddExists Primrec.snd <|
      PrimrecPred.and (primrecRel_isFormulaCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrecPred_eq_comp (Primrec.snd.comp Primrec.fst)
          (primrec₂_impCode.comp Primrec.snd
            (primrec_allCode.comp
              (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))))
  have h6 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ φ ≤ p.2, IsFormulaCode p.1 φ ∧ p.2 = impCode (allCode (shiftFormulaCode p.1 φ)) φ) :=
    primrecPred_bddExists Primrec.snd <|
      PrimrecPred.and (primrecRel_isFormulaCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrecPred_eq_comp (Primrec.snd.comp Primrec.fst)
          (primrec₂_impCode.comp
            (primrec_allCode.comp
              (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
            Primrec.snd))
  exact PrimrecPred.or h4 (PrimrecPred.or h5 (PrimrecPred.or h6 primrecPred_allInstAx))

private lemma primrecRel_isEqBasicAxCode : PrimrecRel IsEqBasicAxCode := by
  have h8 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ t ≤ p.2, IsTermCode p.1 t ∧ p.2 = Nat.pair 1 (Nat.pair t t)) :=
    primrecPred_bddExists Primrec.snd <|
      PrimrecPred.and (primrecRel_isTermCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrecPred_eq_comp (Primrec.snd.comp Primrec.fst)
          (Primrec₂.natPair.comp (Primrec.const 1)
            (Primrec₂.natPair.comp Primrec.snd Primrec.snd)))
  have h9 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ t₁ ≤ p.2, ∃ t₂ ≤ p.2, IsTermCode p.1 t₁ ∧ IsTermCode p.1 t₂ ∧
        p.2 = impCode (Nat.pair 1 (Nat.pair t₁ t₂)) (Nat.pair 1 (Nat.pair t₂ t₁))) := by
    refine primrecPred_bddExists Primrec.snd <|
      primrecPred_bddExists (Primrec.snd.comp Primrec.fst) ?_
    let T := ((ℕ × ℕ) × ℕ) × ℕ
    have hk : Primrec (fun x : T ↦ x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hc : Primrec (fun x : T ↦ x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have ht₁ : Primrec (fun x : T ↦ x.1.2) := Primrec.snd.comp Primrec.fst
    have ht₂ : Primrec (fun x : T ↦ x.2) := Primrec.snd
    exact PrimrecPred.and (primrecRel_isTermCode.comp hk ht₁)
      (PrimrecPred.and (primrecRel_isTermCode.comp hk ht₂)
        (primrecPred_eq_comp hc
          (primrec₂_impCode.comp
            (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp ht₁ ht₂))
            (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp ht₂ ht₁)))))
  have h10 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ t₁ ≤ p.2, ∃ t₂ ≤ p.2, ∃ t₃ ≤ p.2,
        IsTermCode p.1 t₁ ∧ IsTermCode p.1 t₂ ∧ IsTermCode p.1 t₃ ∧
        p.2 = impCode (Nat.pair 1 (Nat.pair t₁ t₂))
          (impCode (Nat.pair 1 (Nat.pair t₂ t₃)) (Nat.pair 1 (Nat.pair t₁ t₃)))) := by
    refine primrecPred_bddExists Primrec.snd <|
      primrecPred_bddExists (Primrec.snd.comp Primrec.fst) <|
      primrecPred_bddExists (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) ?_
    let T := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ
    have hk : Primrec (fun x : T ↦ x.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hc : Primrec (fun x : T ↦ x.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have ht₁ : Primrec (fun x : T ↦ x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have ht₂ : Primrec (fun x : T ↦ x.1.2) := Primrec.snd.comp Primrec.fst
    have ht₃ : Primrec (fun x : T ↦ x.2) := Primrec.snd
    exact PrimrecPred.and (primrecRel_isTermCode.comp hk ht₁)
      (PrimrecPred.and (primrecRel_isTermCode.comp hk ht₂)
      (PrimrecPred.and (primrecRel_isTermCode.comp hk ht₃)
        (primrecPred_eq_comp hc
          (primrec₂_impCode.comp
            (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp ht₁ ht₂))
            (primrec₂_impCode.comp
              (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp ht₂ ht₃))
              (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp ht₁ ht₃)))))))
  exact PrimrecPred.or h8 (PrimrecPred.or h9 h10)

private lemma primrecRel_isEqCongCode : PrimrecRel IsEqCongCode := by
  have h11 : PrimrecPred (fun p : ℕ × ℕ ↦
      p.2 = Nat.pair 1 (Nat.pair (Nat.pair 1 0) (Nat.pair 1 0))) :=
    primrecPred_eq_comp Primrec.snd
      (Primrec.const (Nat.pair 1 (Nat.pair (Nat.pair 1 0) (Nat.pair 1 0))))
  have h12 : PrimrecPred (fun p : ℕ × ℕ ↦
      p.2 = Nat.pair 1 (Nat.pair (Nat.pair 2 0) (Nat.pair 2 0))) :=
    primrecPred_eq_comp Primrec.snd
      (Primrec.const (Nat.pair 1 (Nat.pair (Nat.pair 2 0) (Nat.pair 2 0))))
  have h13 : PrimrecPred (fun p : ℕ × ℕ ↦
      ∃ u₁ ≤ p.2, ∃ u₂ ≤ p.2, ∃ v₁ ≤ p.2, ∃ v₂ ≤ p.2,
        IsTermCode p.1 u₁ ∧ IsTermCode p.1 u₂ ∧ IsTermCode p.1 v₁ ∧ IsTermCode p.1 v₂ ∧
        (p.2 = impCode (Nat.pair 1 (Nat.pair u₁ v₁)) (impCode (Nat.pair 1 (Nat.pair u₂ v₂))
            (Nat.pair 1 (Nat.pair (Nat.pair 3 (Nat.pair u₁ u₂)) (Nat.pair 3 (Nat.pair v₁ v₂))))) ∨
         p.2 = impCode (Nat.pair 1 (Nat.pair u₁ v₁)) (impCode (Nat.pair 1 (Nat.pair u₂ v₂))
            (Nat.pair 1 (Nat.pair (Nat.pair 4 (Nat.pair u₁ u₂)) (Nat.pair 4 (Nat.pair v₁ v₂))))) ∨
         p.2 = impCode (Nat.pair 1 (Nat.pair u₁ v₁)) (impCode (Nat.pair 1 (Nat.pair u₂ v₂))
            (impCode (Nat.pair 2 (Nat.pair u₁ u₂)) (Nat.pair 2 (Nat.pair v₁ v₂)))))) := by
    refine primrecPred_bddExists Primrec.snd <|
      primrecPred_bddExists (Primrec.snd.comp Primrec.fst) <|
      primrecPred_bddExists (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) <|
      primrecPred_bddExists (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
    let T := ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ
    have hk : Primrec (fun x : T ↦ x.1.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hc : Primrec (fun x : T ↦ x.1.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hu₁ : Primrec (fun x : T ↦ x.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hu₂ : Primrec (fun x : T ↦ x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hv₁ : Primrec (fun x : T ↦ x.1.2) := Primrec.snd.comp Primrec.fst
    have hv₂ : Primrec (fun x : T ↦ x.2) := Primrec.snd
    have heq1 := Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp hu₁ hv₁)
    have heq2 := Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp hu₂ hv₂)
    exact PrimrecPred.and (primrecRel_isTermCode.comp hk hu₁)
      (PrimrecPred.and (primrecRel_isTermCode.comp hk hu₂)
      (PrimrecPred.and (primrecRel_isTermCode.comp hk hv₁)
      (PrimrecPred.and (primrecRel_isTermCode.comp hk hv₂)
        (PrimrecPred.or
          (primrecPred_eq_comp hc
            (primrec₂_impCode.comp heq1 (primrec₂_impCode.comp heq2
              (Primrec₂.natPair.comp (Primrec.const 1)
                (Primrec₂.natPair.comp
                  (Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp hu₁ hu₂))
                  (Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp hv₁ hv₂)))))))
          (PrimrecPred.or
            (primrecPred_eq_comp hc
              (primrec₂_impCode.comp heq1 (primrec₂_impCode.comp heq2
                (Primrec₂.natPair.comp (Primrec.const 1)
                  (Primrec₂.natPair.comp
                    (Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp hu₁ hu₂))
                    (Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp hv₁ hv₂)))))))
            (primrecPred_eq_comp hc
              (primrec₂_impCode.comp heq1 (primrec₂_impCode.comp heq2
                (primrec₂_impCode.comp
                  (Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp hu₁ hu₂))
                  (Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp hv₁ hv₂)))))))))))
  exact PrimrecPred.or h11 (PrimrecPred.or h12 h13)

/-- `IsLogicalAxiomCode` is a binary primitive recursive relation. -/
theorem primrecRel_isLogicalAxiomCode : PrimrecRel IsLogicalAxiomCode :=
  (PrimrecPred.or primrecRel_isPropAxCode (PrimrecPred.or primrecRel_isQuantAxCode
    (PrimrecPred.or primrecRel_isEqBasicAxCode primrecRel_isEqCongCode))).of_eq fun p ↦
    (isLogicalAxiomCode_iff_cases p.1 p.2).symm

end LogicalAxiomCoding

/-! ### 2. Primitive-Recursive Recognizer for `peanoTheory` Axioms -/

section PeanoAxiomCoding

/-- Predicate asserting that `c` is the Gödel code of an axiom of `peanoTheory`. -/
def IsPeanoAxiomCode (c : ℕ) : Prop :=
  ∃ σ ∈ peanoTheory, encodeSentence σ = c

/-- Definitional equation unfolding `IsPeanoAxiomCode`. -/
theorem isPeanoAxiomCode_def (c : ℕ) :
    IsPeanoAxiomCode c = ∃ σ ∈ peanoTheory, encodeSentence σ = c := rfl

private lemma lt_allCode (c : ℕ) : c < allCode c := by
  have h := nat_unpair_right_lt_of_pos_left (n := allCode c) (by simp [allCode_def])
  simpa [allCode_def] using h

private lemma add_le_allsCode (k c : ℕ) : k + c ≤ allsCode k c := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [allsCode_succ]; have h1 := ih (allCode c); have h2 : c + 1 ≤ allCode c := lt_allCode c
    omega

private lemma paMinusTheory_codes :
    ∀ σ : Language.arithmetic.Sentence, σ ∈ paMinusTheory ↔
      σ ∈ ({Language.leSymb.total, Language.leSymb.antisymmetric, Language.leSymb.reflexive,
            Language.leSymb.transitive, addAssocSentence, addCommSentence, addZeroSentence,
            mulAssocSentence, mulCommSentence, mulOneSentence, mulZeroSentence,
            leftDistribSentence, zeroNeOneSentence, addLtAddRightSentence,
            mulLtMulRightPosSentence, leIffExistsAddSentence,
            discreteArithSentence} : Set Language.arithmetic.Sentence) := by
  intro σ
  simp only [paMinusTheory_def, Language.linearOrderTheory, Language.partialOrderTheory,
    Language.preorderTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private def paMinusCodeList : List ℕ :=
  [encodeSentence (Language.leSymb.total (L := Language.arithmetic)),
   encodeSentence (Language.leSymb.antisymmetric (L := Language.arithmetic)),
   encodeSentence (Language.leSymb.reflexive (L := Language.arithmetic)),
   encodeSentence (Language.leSymb.transitive (L := Language.arithmetic)),
   encodeSentence addAssocSentence, encodeSentence addCommSentence,
   encodeSentence addZeroSentence, encodeSentence mulAssocSentence,
   encodeSentence mulCommSentence, encodeSentence mulOneSentence,
   encodeSentence mulZeroSentence, encodeSentence leftDistribSentence,
   encodeSentence zeroNeOneSentence, encodeSentence addLtAddRightSentence,
   encodeSentence mulLtMulRightPosSentence, encodeSentence leIffExistsAddSentence,
   encodeSentence discreteArithSentence]

private lemma encodeSentence_inductionSentence {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    encodeSentence (inductionSentence φ) =
      allsCode k (impCode (infCode (substVarFormulaCode k (Nat.pair 1 0) (encodeBoundedFormula φ))
        (allCode (impCode (encodeBoundedFormula φ)
          (substLastSuccFormulaCode k (encodeBoundedFormula φ)))))
        (allCode (encodeBoundedFormula φ))) := by
  rw [inductionSentence_def, ← allsCode_encodeBoundedFormula,
    substVarFormulaCode_encodeBoundedFormula_substLastZero,
    substLastSuccFormulaCode_encodeBoundedFormula, impCode_encodeBoundedFormula,
    allCode_encodeBoundedFormula, infCode_encodeBoundedFormula, allCode_encodeBoundedFormula,
    impCode_encodeBoundedFormula]

private lemma isPeanoAxiomCode_iff_bounded (c : ℕ) :
    IsPeanoAxiomCode c ↔
      c ∈ paMinusCodeList ∨
      (∃ k ≤ c, ∃ φ ≤ c, IsFormulaCode (k + 1) φ ∧
        c = allsCode k (impCode (infCode (substVarFormulaCode k (Nat.pair 1 0) φ)
          (allCode (impCode φ (substLastSuccFormulaCode k φ)))) (allCode φ))) := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [peanoTheory_def] at hσ
    rcases hσ with hpm | hind
    · left
      rw [paMinusTheory_codes] at hpm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpm
      simp only [paMinusCodeList, List.mem_cons, List.not_mem_nil, or_false]
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> tauto
    · right
      obtain ⟨k, φ, rfl⟩ := hind
      have hcode := encodeSentence_inductionSentence φ
      refine ⟨k, ?_, encodeBoundedFormula φ, ?_, ⟨φ, rfl⟩, hcode⟩
      · rw [hcode]; exact le_trans (Nat.le_add_right _ _) (add_le_allsCode k _)
      · rw [hcode]
        exact le_trans (le_trans (le_allCode _) (le_impCode_right _ _))
          (le_trans (Nat.le_add_left _ _) (add_le_allsCode k _))
  · rintro (hpm | ⟨k, _, φ, _, ⟨ψ, rfl⟩, rfl⟩)
    · simp only [paMinusCodeList, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, paMinusTheory_subset_peanoTheory ((paMinusTheory_codes _).mpr (by simp)), rfl⟩
    · exact ⟨inductionSentence ψ, inductionSentence_mem_peanoTheory ψ,
        encodeSentence_inductionSentence ψ⟩

/-- `IsPeanoAxiomCode` is a primitive recursive predicate. -/
theorem primrecPred_isPeanoAxiomCode : PrimrecPred IsPeanoAxiomCode := by
  have hfin : PrimrecPred (fun c : ℕ ↦ c ∈ paMinusCodeList) := by
    have hmem : ∀ (l : List ℕ), PrimrecPred (fun c : ℕ ↦ c ∈ l) := by
      intro l; induction l with
      | nil => exact (PrimrecPred.of_eq (p := fun _ : ℕ ↦ False)
          ((Primrec.const false).comp Primrec.id |> fun h ↦ by
            simpa using Primrec.eq.comp h (Primrec.const true)) fun _ ↦ by simp)
      | cons a tl ih =>
        exact (PrimrecPred.or (primrecPred_eq_comp Primrec.id (Primrec.const a)) ih).of_eq
          fun c ↦ by simp
    exact hmem paMinusCodeList
  have hfn : Primrec (fun x : (ℕ × ℕ) × ℕ ↦
      allsCode x.1.2 (impCode (infCode (substVarFormulaCode x.1.2 (Nat.pair 1 0) x.2)
        (allCode (impCode x.2 (substLastSuccFormulaCode x.1.2 x.2)))) (allCode x.2))) := by
    have hk : Primrec (fun x : (ℕ × ℕ) × ℕ ↦ x.1.2) := Primrec.snd.comp Primrec.fst
    have hφ : Primrec (fun x : (ℕ × ℕ) × ℕ ↦ x.2) := Primrec.snd
    have hs0 : Primrec (fun x : (ℕ × ℕ) × ℕ ↦
        substVarFormulaCode x.1.2 (Nat.pair 1 0) x.2) :=
      (primrec_substVarFormulaCode.comp
        (Primrec.pair (Primrec.pair hk (Primrec.const (Nat.pair 1 0))) hφ)).of_eq fun _ ↦ rfl
    have hss := primrec₂_substLastSuccFormulaCode.comp hk hφ
    have hstep := primrec_allCode.comp (primrec₂_impCode.comp hφ hss)
    exact primrec₂_allsCode.comp hk
      (primrec₂_impCode.comp (primrec₂_infCode.comp hs0 hstep) (primrec_allCode.comp hφ))
  have hind : PrimrecPred (fun c : ℕ ↦
      ∃ k ≤ c, ∃ φ ≤ c, IsFormulaCode (k + 1) φ ∧
        c = allsCode k (impCode (infCode (substVarFormulaCode k (Nat.pair 1 0) φ)
          (allCode (impCode φ (substLastSuccFormulaCode k φ)))) (allCode φ))) :=
    primrecPred_bddExists Primrec.id <| primrecPred_bddExists (Primrec.fst (α := ℕ) (β := ℕ)) <|
      PrimrecPred.and
        (primrecRel_isFormulaCode.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd)
        (primrecPred_eq_comp (Primrec.fst.comp Primrec.fst) hfn)
  exact (PrimrecPred.or hfin hind).of_eq fun c ↦ (isPeanoAxiomCode_iff_bounded c).symm

end PeanoAxiomCoding

/-! ### 3. Canonical $\Sigma_1$ Formulas for Axiom Recognition and Code Operations -/

section Sigma1AxiomFormulas

/-- An `IsOrderSigma1` binary formula (`&0 = k`, `&1 = c`) strongly representing
`IsLogicalAxiomCode k c` in `peanoTheory`. -/
noncomputable def logicalAxiomFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  (exists_isOrderSigma1_strong_of_primrecRel primrecRel_isLogicalAxiomCode).choose

/-- `logicalAxiomFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_logicalAxiomFormula : logicalAxiomFormula.IsOrderSigma1 :=
  (exists_isOrderSigma1_strong_of_primrecRel
    primrecRel_isLogicalAxiomCode).choose_spec.choose_spec.1

/-- Over `ℕ`, `logicalAxiomFormula` defines `IsLogicalAxiomCode`. -/
@[simp, grind =]
theorem realize_logicalAxiomFormula_iff (k c : ℕ) :
    logicalAxiomFormula.Realize Empty.elim ![k, c] ↔ IsLogicalAxiomCode k c :=
  (exists_isOrderSigma1_strong_of_primrecRel
    primrecRel_isLogicalAxiomCode).choose_spec.choose_spec.2.2.2.2.2 k c

/-- An `IsOrderSigma1` unary formula (`&0 = c`) strongly representing `IsPeanoAxiomCode c` in
`peanoTheory`. -/
noncomputable def peanoAxiomFormula : Language.arithmetic.BoundedFormula Empty 1 :=
  (exists_isOrderSigma1_strong_of_primrecPred primrecPred_isPeanoAxiomCode).choose

/-- `peanoAxiomFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_peanoAxiomFormula : peanoAxiomFormula.IsOrderSigma1 :=
  (exists_isOrderSigma1_strong_of_primrecPred
    primrecPred_isPeanoAxiomCode).choose_spec.choose_spec.1

/-- Over `ℕ`, `peanoAxiomFormula` defines `IsPeanoAxiomCode`. -/
@[simp, grind =]
theorem realize_peanoAxiomFormula_iff (c : ℕ) :
    peanoAxiomFormula.Realize Empty.elim ![c] ↔ IsPeanoAxiomCode c :=
  (exists_isOrderSigma1_strong_of_primrecPred
    primrecPred_isPeanoAxiomCode).choose_spec.choose_spec.2.2.2.2.2 c

/-- An `IsOrderSigma1` formula (`&0 = d`, `&1 = c`, `&2 = y`) defining the graph of
`shiftFormulaCode d c = y`, provably total and functional in every compatible `M ⊨ peanoTheory`. -/
noncomputable def shiftFormulaCodeFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' (pairFormula.substBound ![&0, &1, &3] ⊓
    (exists_isOrderSigma1_provablyFunctional_of_primrec
      (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))).choose.substBound ![&3, &2])

/-- `shiftFormulaCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_shiftFormulaCodeFormula : shiftFormulaCodeFormula.IsOrderSigma1 :=
  ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    ((exists_isOrderSigma1_provablyFunctional_of_primrec
      (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))).choose_spec.1.substBound _)).ex

/-- `shiftFormulaCodeFormula` is provably total and functional in every compatible
`M ⊨ peanoTheory`. -/
theorem existsUnique_shiftFormulaCodeFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (d c : M) :
    ∃! y : M, shiftFormulaCodeFormula.Realize Empty.elim ![d, c, y] := by
  have hfun := (exists_isOrderSigma1_provablyFunctional_of_primrec
    (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))).choose_spec.2.1
  obtain ⟨p, hp, hp_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory d c
  obtain ⟨y, hy, hy_uniq⟩ := hfun.existsUnique (M := M) p
  refine ⟨y, ?_, fun y' hy' ↦ ?_⟩
  · simp only [shiftFormulaCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_substBound]
    refine ⟨p, ?_, ?_⟩
    · convert hp using 1; ext i; fin_cases i <;> simp
    · convert hy using 1; ext i; fin_cases i <;> simp
  · simp only [shiftFormulaCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_substBound] at hy'
    obtain ⟨p', hp', hy''⟩ := hy'
    have hp'' : pairFormula.Realize Empty.elim ![d, c, p'] := by
      convert hp' using 1; ext i; fin_cases i <;> simp
    have hy''' : (exists_isOrderSigma1_provablyFunctional_of_primrec
        (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp Primrec.unpair))).choose.Realize Empty.elim ![p', y'] := by
      convert hy'' using 1; ext i; fin_cases i <;> simp
    rw [hp_uniq p' hp''] at hy'''; exact hy_uniq y' hy'''

/-- Over `ℕ`, `shiftFormulaCodeFormula` defines the exact graph `shiftFormulaCode d c = y`. -/
@[simp, grind =]
theorem realize_shiftFormulaCodeFormula_iff (d c y : ℕ) :
    shiftFormulaCodeFormula.Realize Empty.elim ![d, c, y] ↔ shiftFormulaCode d c = y := by
  have hnat := (exists_isOrderSigma1_provablyFunctional_of_primrec
    (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))).choose_spec.2.2
  simp only [shiftFormulaCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_substBound]
  constructor
  · rintro ⟨p, hp, hy⟩
    have hp' : Nat.pair d c = p := by
      rw [← realize_pairFormula_iff]; convert hp using 1; ext i; fin_cases i <;> simp
    have hy' : shiftFormulaCode p.unpair.1 p.unpair.2 = y := by
      rw [← hnat]; convert hy using 1; ext i; fin_cases i <;> simp
    rw [← hp', Nat.unpair_pair] at hy'; exact hy'
  · intro hy
    refine ⟨Nat.pair d c, ?_, ?_⟩
    · have : pairFormula.Realize Empty.elim ![d, c, Nat.pair d c] := by simp
      convert this using 1; ext i; fin_cases i <;> simp
    · have : (exists_isOrderSigma1_provablyFunctional_of_primrec
          (primrec₂_shiftFormulaCode.comp (Primrec.fst.comp Primrec.unpair)
            (Primrec.snd.comp Primrec.unpair))).choose.Realize Empty.elim ![Nat.pair d c, y] := by
        rw [hnat]; simpa [Nat.unpair_pair] using hy
      convert this using 1; ext i; fin_cases i <;> simp

/-- An `IsOrderSigma1` formula (`&0 = k`, `&1 = c`, `&2 = y`) defining the graph of
`weakenZeroCode k c = y`, provably total and functional in every compatible `M ⊨ peanoTheory`. -/
noncomputable def weakenZeroCodeFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' (pairFormula.substBound ![&0, &1, &3] ⊓
    (exists_isOrderSigma1_provablyFunctional_of_primrec
      (primrec₂_weakenZeroCode.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))).choose.substBound ![&3, &2])

/-- `weakenZeroCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_weakenZeroCodeFormula : weakenZeroCodeFormula.IsOrderSigma1 :=
  ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    ((exists_isOrderSigma1_provablyFunctional_of_primrec
      (primrec₂_weakenZeroCode.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))).choose_spec.1.substBound _)).ex

/-- `weakenZeroCodeFormula` is provably total and functional in every compatible
`M ⊨ peanoTheory`. -/
theorem existsUnique_weakenZeroCodeFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (k c : M) :
    ∃! y : M, weakenZeroCodeFormula.Realize Empty.elim ![k, c, y] := by
  have hfun := (exists_isOrderSigma1_provablyFunctional_of_primrec
    (primrec₂_weakenZeroCode.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))).choose_spec.2.1
  obtain ⟨p, hp, hp_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory k c
  obtain ⟨y, hy, hy_uniq⟩ := hfun.existsUnique (M := M) p
  refine ⟨y, ?_, fun y' hy' ↦ ?_⟩
  · simp only [weakenZeroCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_substBound]
    refine ⟨p, ?_, ?_⟩
    · convert hp using 1; ext i; fin_cases i <;> simp
    · convert hy using 1; ext i; fin_cases i <;> simp
  · simp only [weakenZeroCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_substBound] at hy'
    obtain ⟨p', hp', hy''⟩ := hy'
    have hp'' : pairFormula.Realize Empty.elim ![k, c, p'] := by
      convert hp' using 1; ext i; fin_cases i <;> simp
    have hy''' : (exists_isOrderSigma1_provablyFunctional_of_primrec
        (primrec₂_weakenZeroCode.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp Primrec.unpair))).choose.Realize Empty.elim ![p', y'] := by
      convert hy'' using 1; ext i; fin_cases i <;> simp
    rw [hp_uniq p' hp''] at hy'''; exact hy_uniq y' hy'''

/-- Over `ℕ`, `weakenZeroCodeFormula` defines the exact graph `weakenZeroCode k c = y`. -/
@[simp, grind =]
theorem realize_weakenZeroCodeFormula_iff (k c y : ℕ) :
    weakenZeroCodeFormula.Realize Empty.elim ![k, c, y] ↔ weakenZeroCode k c = y := by
  have hnat := (exists_isOrderSigma1_provablyFunctional_of_primrec
    (primrec₂_weakenZeroCode.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))).choose_spec.2.2
  simp only [weakenZeroCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_substBound]
  constructor
  · rintro ⟨p, hp, hy⟩
    have hp' : Nat.pair k c = p := by
      rw [← realize_pairFormula_iff]; convert hp using 1; ext i; fin_cases i <;> simp
    have hy' : weakenZeroCode p.unpair.1 p.unpair.2 = y := by
      rw [← hnat]; convert hy using 1; ext i; fin_cases i <;> simp
    rw [← hp', Nat.unpair_pair] at hy'; exact hy'
  · intro hy
    refine ⟨Nat.pair k c, ?_, ?_⟩
    · have : pairFormula.Realize Empty.elim ![k, c, Nat.pair k c] := by simp
      convert this using 1; ext i; fin_cases i <;> simp
    · have : (exists_isOrderSigma1_provablyFunctional_of_primrec
          (primrec₂_weakenZeroCode.comp (Primrec.fst.comp Primrec.unpair)
            (Primrec.snd.comp Primrec.unpair))).choose.Realize Empty.elim ![Nat.pair k c, y] := by
        rw [hnat]; simpa [Nat.unpair_pair] using hy
      convert this using 1; ext i; fin_cases i <;> simp

/-- Explicit `IsOrderSigma1` binary formula (`&0 = k`, `&1 = u`) defining `IsTermCode k u` via a
bottom-up $\beta$-coded witness sequence of subterm codes, closed under constants, variables `< k`,
and binary `+`/`*` inside every compatible model `M ⊨ peanoTheory`. -/
def isTermCodeFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' ∃'
    (betaFormula.substBound ![&3, &2, &1] ⊓
     bdAllLe (&2) (∃'
       (betaFormula.substBound ![&3, &4, &5] ⊓
        ((∃' (Term.lt (&6) (&0) ⊓ pairFormula.substBound ![0, &6, &5])) ⊔
         pairFormula.substBound ![1, 0, &5] ⊔
         pairFormula.substBound ![1 + 1, 0, &5] ⊔
         (∃' ∃' ∃' ∃'
           ((&6 =' (1 + 1 + 1) ⊔ &6 =' (1 + 1 + 1 + 1)) ⊓
            pairFormula.substBound ![&7, &8, &9] ⊓
            pairFormula.substBound ![&6, &9, &5] ⊓
            bdExLt (&4) (betaFormula.substBound ![&3, &10, &7]) ⊓
            bdExLt (&4) (betaFormula.substBound ![&3, &10, &8])))))))

/-- Definitional equation unfolding `isTermCodeFormula`. -/
theorem isTermCodeFormula_def : isTermCodeFormula =
    ∃' ∃'
      (betaFormula.substBound ![&3, &2, &1] ⊓
       bdAllLe (&2) (∃'
         (betaFormula.substBound ![&3, &4, &5] ⊓
          ((∃' (Term.lt (&6) (&0) ⊓ pairFormula.substBound ![0, &6, &5])) ⊔
           pairFormula.substBound ![1, 0, &5] ⊔
           pairFormula.substBound ![1 + 1, 0, &5] ⊔
           (∃' ∃' ∃' ∃'
             ((&6 =' (1 + 1 + 1) ⊔ &6 =' (1 + 1 + 1 + 1)) ⊓
              pairFormula.substBound ![&7, &8, &9] ⊓
              pairFormula.substBound ![&6, &9, &5] ⊓
              bdExLt (&4) (betaFormula.substBound ![&3, &10, &7]) ⊓
              bdExLt (&4) (betaFormula.substBound ![&3, &10, &8]))))))) := rfl

/-- `isTermCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_isTermCodeFormula : isTermCodeFormula.IsOrderSigma1 := by
  have heq : ∀ {n} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)),
      (t₁ =' t₂).IsOrderSigma1 := fun _ _ ↦
    (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1
  have hlt : ∀ {n} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)),
      (Term.lt t₁ t₂).IsOrderSigma1 := fun _ _ ↦
    ((BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.inf
      (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.not).isOrderSigma1
  have hp : ∀ {n} (σ : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin n)),
      (pairFormula.substBound σ).IsOrderSigma1 := fun _ ↦
    (isOrderDelta0_pairFormula.substBound _).isOrderSigma1
  have hb : ∀ {n} (σ : Fin 3 → Language.arithmetic.Term (Empty ⊕ Fin n)),
      (betaFormula.substBound σ).IsOrderSigma1 := fun _ ↦
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1
  have hbdLt : ∀ {n} {t : Language.arithmetic.Term (Empty ⊕ Fin n)}
      {φ : Language.arithmetic.BoundedFormula Empty (n + 1)},
      φ.IsOrderSigma1 → (bdExLt t φ).IsOrderSigma1 := fun hφ ↦ by
    rw [bdExLt_def]; exact ((hlt _ _).inf hφ).ex
  exact ((hb _).inf (.bdAllLe _ ((hb _).inf
    (((((hlt _ _).inf (hp _)).ex.sup (hp _)).sup (hp _)).sup
      ((((((heq _ _).sup (heq _ _)).inf (hp _)).inf (hp _)).inf
        (hbdLt (hb _))).inf (hbdLt (hb _))).ex.ex.ex.ex)).ex)).ex.ex

/-- Semantic characterization of `isTermCodeFormula` in any compatible arithmetic structure `M`. -/
theorem realize_isTermCodeFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k u : M) :
    isTermCodeFormula.Realize Empty.elim ![k, u] ↔
      ∃ L c : M,
        betaFormula.Realize Empty.elim ![c, L, u] ∧
        ∀ i ≤ L, ∃ x : M, betaFormula.Realize Empty.elim ![c, i, x] ∧
          ((∃ v < k, pairFormula.Realize Empty.elim ![0, v, x]) ∨
           pairFormula.Realize Empty.elim ![1, 0, x] ∨
           pairFormula.Realize Empty.elim ![1 + 1, 0, x] ∨
           ∃ tag a₁ a₂ p : M,
             (tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1) ∧
             pairFormula.Realize Empty.elim ![a₁, a₂, p] ∧
             pairFormula.Realize Empty.elim ![tag, p, x] ∧
             (∃ j₁ < i, betaFormula.Realize Empty.elim ![c, j₁, a₁]) ∧
             (∃ j₂ < i, betaFormula.Realize Empty.elim ![c, j₂, a₂])) := by
  simp only [isTermCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bdAllLe, realize_bdExLt,
    Term.realize_lt, realize_substBound]
  refine exists_congr fun L ↦ exists_congr fun c ↦ and_congr ?_
    (forall₂_congr fun i _ ↦ exists_congr fun x ↦ and_congr ?_ ?_)
  · refine iff_of_eq (congrArg (betaFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp
  · refine iff_of_eq (congrArg (betaFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp
  · simp only [or_assoc, and_assoc]
    refine or_congr (exists_congr fun v ↦ and_congr (by simp) ?_)
      (or_congr ?_ (or_congr ?_ (exists_congr fun tag ↦ exists_congr fun a₁ ↦
        exists_congr fun a₂ ↦ exists_congr fun p ↦ and_congr (by simp)
          (and_congr ?_ (and_congr ?_ (and_congr
            (exists_congr fun j₁ ↦ and_congr (by simp) ?_)
            (exists_congr fun j₂ ↦ and_congr (by simp) ?_)))))))
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp
    · refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp
    · refine iff_of_eq (congrArg (betaFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp
    · refine iff_of_eq (congrArg (betaFormula.Realize Empty.elim) ?_); ext j; fin_cases j <;> simp

/-- `isTermCodeFormula` contains every variable `< k` in any compatible `M ⊨ peanoTheory`. -/
theorem isTermCodeFormula_var {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k v u : M} (hv : v < k)
    (hu : pairFormula.Realize Empty.elim ![0, v, u]) :
    isTermCodeFormula.Realize Empty.elim ![k, u] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory u
  refine (realize_isTermCodeFormula_M k u).mpr ⟨0, c, hc, fun i hi ↦ ?_⟩
  rcases le_antisymm hi zero_le
  exact ⟨u, hc, Or.inl ⟨v, hv, hu⟩⟩

/-- `isTermCodeFormula` contains constant `0` (`Nat.pair 1 0`) and `1` (`Nat.pair 2 0`) in any
compatible `M ⊨ peanoTheory`. -/
theorem isTermCodeFormula_const {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k u : M}
    (hu : pairFormula.Realize Empty.elim ![1, 0, u] ∨
          pairFormula.Realize Empty.elim ![1 + 1, 0, u]) :
    isTermCodeFormula.Realize Empty.elim ![k, u] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory u
  refine (realize_isTermCodeFormula_M k u).mpr ⟨0, c, hc, fun i hi ↦ ?_⟩
  rcases le_antisymm hi zero_le
  exact ⟨u, hc, hu.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)⟩

/-- `isTermCodeFormula` is closed under binary term constructors (`+` with tag `3`, `*` with
tag `4`) in every compatible `M ⊨ peanoTheory`. -/
theorem isTermCodeFormula_bin {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k tag a₁ a₂ p u : M}
    (htag : tag = 1 + 1 + 1 ∨ tag = 1 + 1 + 1 + 1)
    (h1 : isTermCodeFormula.Realize Empty.elim ![k, a₁])
    (h2 : isTermCodeFormula.Realize Empty.elim ![k, a₂])
    (hp : pairFormula.Realize Empty.elim ![a₁, a₂, p])
    (hu : pairFormula.Realize Empty.elim ![tag, p, u]) :
    isTermCodeFormula.Realize Empty.elim ![k, u] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨L₁, c₁, hβ₁, hst₁⟩ := (realize_isTermCodeFormula_M k a₁).mp h1
  obtain ⟨L₂, c₂, hβ₂, hst₂⟩ := (realize_isTermCodeFormula_M k a₂).mp h2
  let N₁ : M := L₁ + 1; let N₂ : M := N₁ + L₂ + 1
  obtain ⟨c', hc'₁, hc'₂⟩ := exists_betaFormula_concat_of_models_peanoTheory L₁ L₂ c₁ c₂
  obtain ⟨c, hc_pres, hc_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c' N₂ u
  have hagree₁ : ∀ j ≤ L₁, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c, j, e] := fun j hj e he ↦
    (hc_pres j (lt_of_le_of_lt (hj.trans le_self_add)
      (lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ zero_lt_one))) e).mpr (hc'₁ j hj e he)
  have hagree₂ : ∀ j ≤ L₂, ∀ e : M, betaFormula.Realize Empty.elim ![c₂, j, e] →
      betaFormula.Realize Empty.elim ![c, N₁ + j, e] := fun j hj e he ↦
    (hc_pres (N₁ + j) (lt_of_le_of_lt (add_le_add_right hj N₁)
      (lt_add_of_pos_right _ zero_lt_one)) e).mpr (hc'₂ j hj e he)
  refine (realize_isTermCodeFormula_M k u).mpr ⟨N₂, c, hc_at, fun i hi ↦ ?_⟩
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hi' : i ≤ N₁ + L₂ := Order.lt_add_one_iff.mp hlt
    rcases lt_or_ge i N₁ with hlt1 | hge1
    · have hi1 : i ≤ L₁ := Order.lt_add_one_iff.mp hlt1
      obtain ⟨x, hβx, hcase⟩ := hst₁ i hi1
      refine ⟨x, hagree₁ i hi1 x hβx, ?_⟩
      rcases hcase with hvar | hc0 | hc1 | ⟨t', b₁, b₂, q, ht', hpq, htx, ⟨j₁, hj₁, hβj₁⟩,
        ⟨j₂, hj₂, hβj₂⟩⟩
      · exact Or.inl hvar
      · exact Or.inr (Or.inl hc0)
      · exact Or.inr (Or.inr (Or.inl hc1))
      · exact Or.inr (Or.inr (Or.inr ⟨t', b₁, b₂, q, ht', hpq, htx,
          ⟨j₁, hj₁, hagree₁ j₁ (hj₁.le.trans hi1) b₁ hβj₁⟩,
          ⟨j₂, hj₂, hagree₁ j₂ (hj₂.le.trans hi1) b₂ hβj₂⟩⟩))
    · obtain ⟨j, hj⟩ := exists_add_of_le hge1
      have hjL : j ≤ L₂ := (add_le_add_iff_left N₁).mp (hj ▸ hi')
      obtain ⟨x, hβx, hcase⟩ := hst₂ j hjL
      subst hj
      refine ⟨x, hagree₂ j hjL x hβx, ?_⟩
      rcases hcase with hvar | hc0 | hc1 | ⟨t', b₁, b₂, q, ht', hpq, htx, ⟨j₁, hj₁, hβj₁⟩,
        ⟨j₂, hj₂, hβj₂⟩⟩
      · exact Or.inl hvar
      · exact Or.inr (Or.inl hc0)
      · exact Or.inr (Or.inr (Or.inl hc1))
      · exact Or.inr (Or.inr (Or.inr ⟨t', b₁, b₂, q, ht', hpq, htx,
          ⟨N₁ + j₁, add_lt_add_right hj₁ N₁, hagree₂ j₁ (hj₁.le.trans hjL) b₁ hβj₁⟩,
          ⟨N₁ + j₂, add_lt_add_right hj₂ N₁, hagree₂ j₂ (hj₂.le.trans hjL) b₂ hβj₂⟩⟩))
  · exact ⟨u, hc_at, Or.inr (Or.inr (Or.inr ⟨tag, a₁, a₂, p, htag, hp, hu,
      ⟨L₁, lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_add_of_pos_right _ zero_lt_one),
        hagree₁ L₁ le_rfl a₁ hβ₁⟩,
      ⟨N₁ + L₂, lt_add_of_pos_right _ zero_lt_one, hagree₂ L₂ le_rfl a₂ hβ₂⟩⟩))⟩

/-- Every numeral code generated by `numeralCodeFormula` is a valid closed term code
(`isTermCodeFormula(k, s)`) in every compatible `M ⊨ peanoTheory`. -/
theorem isTermCodeFormula_of_numeralCode {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {n s : M} (k : M)
    (hs : numeralCodeFormula.Realize Empty.elim ![n, s]) :
    isTermCodeFormula.Realize Empty.elim ![k, s] := by
  have hp0 : pairFormula.Realize Empty.elim ![(1 : M), 0, (Nat.pair 1 0 : M)] := by
    have h := (realize_isOrderDelta0_standardEmbedding_iff (M := M) isOrderDelta0_pairFormula
      (v := Empty.elim) (xs := ![1, 0, Nat.pair 1 0])).mpr (by simp)
    convert h using 1; ext i; fin_cases i <;> simp
  have hp1 : pairFormula.Realize Empty.elim ![(1 : M) + 1, 0, (Nat.pair 2 0 : M)] := by
    have h := (realize_isOrderDelta0_standardEmbedding_iff (M := M) isOrderDelta0_pairFormula
      (v := Empty.elim) (xs := ![2, 0, Nat.pair 2 0])).mpr (by simp)
    convert h using 1; ext i; fin_cases i <;> simp [one_add_one_eq_two]
  let indF : Language.arithmetic.BoundedFormula Empty 2 :=
    ∀' (numeralCodeFormula.substBound ![&1, &2] ⟹ isTermCodeFormula.substBound ![&0, &2])
  have hindF : ∀ m : M, indF.Realize Empty.elim (Fin.snoc ![k] m) ↔
      ∀ u : M, numeralCodeFormula.Realize Empty.elim ![m, u] →
        isTermCodeFormula.Realize Empty.elim ![k, u] := fun m ↦ by
    simp only [indF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_substBound]
    refine forall_congr' fun u ↦ imp_congr ?_ ?_
    · refine iff_of_eq (congrArg (numeralCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
    · refine iff_of_eq (congrArg (isTermCodeFormula.Realize Empty.elim) ?_)
      ext i; fin_cases i <;> simp
  have hind : M ⊨ inductionSentence indF :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory indF)
  rw [realize_inductionSentence] at hind
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hemp] at hind
  have h0 : indF.Realize Empty.elim (Fin.snoc ![k] 0) := (hindF 0).mpr fun u hu ↦ by
    obtain ⟨_, _, huniq⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (0 : M)
    have hu_eq : u = (Nat.pair 1 0 : M) :=
      (huniq u hu).trans (huniq _ realize_numeralCodeFormula_zero).symm
    subst hu_eq; exact isTermCodeFormula_const (Or.inl hp0)
  have hstep : ∀ m : M, indF.Realize Empty.elim (Fin.snoc ![k] m) →
      indF.Realize Empty.elim (Fin.snoc ![k] (m + 1)) := fun m hm ↦
    (hindF (m + 1)).mpr fun u hu ↦ by
      obtain ⟨u₀, hu₀, _⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory m
      obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory u₀ (Nat.pair 2 0 : M)
      obtain ⟨u₁, hu₁, _⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) p
      obtain ⟨_, _, huniq⟩ := existsUnique_numeralCodeFormula_of_models_peanoTheory (m + 1)
      have hu_eq : u = u₁ :=
        (huniq u hu).trans (huniq _ (realize_numeralCodeFormula_succ hu₀ hp hu₁)).symm
      subst hu_eq
      exact isTermCodeFormula_bin (Or.inl rfl) ((hindF m).mp hm u₀ hu₀)
        (isTermCodeFormula_const (Or.inr hp1)) hp hu₁
  exact (hindF n).mp (hind ![k] ⟨h0, hstep⟩ n) s hs

/-- Over `ℕ`, `isTermCodeFormula` defines `IsTermCode`. -/
@[simp, grind =]
theorem realize_isTermCodeFormula_iff (k u : ℕ) :
    isTermCodeFormula.Realize Empty.elim ![k, u] ↔ IsTermCode k u := by
  constructor
  · intro h
    obtain ⟨L, c, hβL, hst⟩ := (realize_isTermCodeFormula_M k u).mp h
    have hall : ∀ i ≤ L, IsTermCode k (Nat.beta c i) := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        obtain ⟨x, hβi, hcase⟩ := hst i hi
        simp only [realize_betaFormula_iff] at hβi; subst hβi
        rcases hcase with ⟨v, hv, hp⟩ | hp0 | hp1 |
          ⟨tag, a₁, a₂, p, htag, hp, htx, ⟨j₁, hj₁, hβ₁⟩, ⟨j₂, hj₂, hβ₂⟩⟩
        · simp only [realize_pairFormula_iff] at hp; rw [← hp]
          exact ⟨&(⟨v, hv⟩ : Fin k), rfl⟩
        · simp only [realize_pairFormula_iff] at hp0; rw [← hp0]; exact ⟨0, rfl⟩
        · simp only [realize_pairFormula_iff] at hp1; rw [← hp1]; exact ⟨1, rfl⟩
        · simp only [realize_pairFormula_iff, realize_betaFormula_iff] at hp htx hβ₁ hβ₂
          subst hβ₁; subst hβ₂; subst hp; rw [← htx]
          obtain ⟨t₁, ht₁⟩ := ih j₁ hj₁ (hj₁.le.trans hi)
          obtain ⟨t₂, ht₂⟩ := ih j₂ hj₂ (hj₂.le.trans hi)
          rcases htag with rfl | rfl
          · exact ⟨t₁ + t₂, by simp [encodeTerm_add, ht₁, ht₂]⟩
          · exact ⟨t₁ * t₂, by simp [encodeTerm_mul, ht₁, ht₂]⟩
    simp only [realize_betaFormula_iff] at hβL; rw [← hβL]; exact hall L le_rfl
  · rintro ⟨t, rfl⟩
    induction t with
    | var x =>
      rcases x with e | i; · exact e.elim
      exact isTermCodeFormula_var i.isLt (by rw [realize_pairFormula_iff]; rfl)
    | func f ts ih =>
      rcases f with f | f; swap; · exact f.elim
      cases f with
      | zero => exact isTermCodeFormula_const (Or.inl (by rw [realize_pairFormula_iff]; rfl))
      | one => exact isTermCodeFormula_const (Or.inr (by rw [realize_pairFormula_iff]; rfl))
      | add =>
        exact isTermCodeFormula_bin (p := Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
          (Or.inl rfl) (ih 0) (ih 1) (by simp) (by rw [realize_pairFormula_iff]; rfl)
      | mul =>
        exact isTermCodeFormula_bin (p := Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
          (Or.inr rfl) (ih 0) (ih 1) (by simp) (by rw [realize_pairFormula_iff]; rfl)

/-- Explicit `IsOrderSigma1` formula (`&0 = k, &1 = s, &2 = a, &3 = b`) defining
`substVarFormulaCode k s a = b`, provably total, functional, and structurally recursive in every
compatible `M ⊨ peanoTheory`. -/
def substVarFormulaCodeFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  substVarFormulaExplicit

/-- Definitional equation unfolding `substVarFormulaCodeFormula`. -/
theorem substVarFormulaCodeFormula_def :
    substVarFormulaCodeFormula = substVarFormulaExplicit := rfl

/-- `substVarFormulaCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_substVarFormulaCodeFormula : substVarFormulaCodeFormula.IsOrderSigma1 :=
  isOrderSigma1_substVarFormulaExplicit

/-- `substVarFormulaCodeFormula` is provably total and functional in every compatible
`M ⊨ peanoTheory`. -/
theorem existsUnique_substVarFormulaCodeFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (k s a : M) :
    ∃! b : M, substVarFormulaCodeFormula.Realize Empty.elim ![k, s, a, b] :=
  existsUnique_substVarFormulaExplicit_of_models_peanoTheory k s a

/-- Over `ℕ`, `substVarFormulaCodeFormula` defines `substVarFormulaCode k s a = b`. -/
@[simp, grind =]
theorem realize_substVarFormulaCodeFormula_iff (k s a b : ℕ) :
    substVarFormulaCodeFormula.Realize Empty.elim ![k, s, a, b] ↔
      substVarFormulaCode k s a = b :=
  realize_substVarFormulaExplicit_iff k s a b

end Sigma1AxiomFormulas

end FirstOrder.Arithmetic
