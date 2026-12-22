/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.OMinimality.DyadicExtension
public import PaperLib.ModelTheory.Saturation.Defs

import PaperLib.FieldTheory.IsRealClosed.RealClosure
import PaperLib.ModelTheory.Algebra.IsRealClosed.OrderedRingDecidability
import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Data.Finset.Max
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Order

/-!
# Model Completeness, Completeness, and Decidability of Real Closed Dyadic Fields

Completes the first-principles proof of van den Dries's (1985) theorem that the complete
first-order theory of `(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)` is decidable:

1. **First-order axiomatization (`IsSingletonUnaryPred`, `dyadicGroupAxiomSentences`,
   `dyadicRCFTheory`)**: axiomatizes real closed ordered fields expanded by a single unary
   predicate symbol `predSym` defining a discrete dyadic subgroup (`IsDyadicSubgroup`), with
   bidirectional model extraction (`dyadicRCFTheory_iff_models`) and realization on `(ℝ, 2^ℤ)`
   (`real_models_dyadicRCFTheory`).
2. **Saturated cut realization and Zorn embedding
   (`exists_orderedRingUnary_embedding_into_saturated`)**: proves finite satisfiability of
   dyadic-cut-and-congruence `1`-types and Dedekind-cut `1`-types, and applies Zorn's lemma to
   extend any real closed dyadic-closed subfield embedding into an `(Order.succ #M₁)`-saturated
   model to a full first-order embedding.
3. **Model completeness, completeness, and decidability (`dyadicRCFTheory_isModelComplete`,
   `dyadicRCFTheory_isComplete`, `dyadicRCFTheory_isDecidable`,
   `completeTheory_real_pow2_isDecidable`)**: applies Robinson's existential-reflection test,
   prime real-closure rigidity over `algebraicClosure ℚ M`, recursive enumerability from
   `isDecidable_rcfTheory`, and Post's theorem (`Theory.isDecidable_of_isComplete_of_isRE`).

## Main definitions

- `PaperLib.ModelTheory.OMinimality.IsSingletonUnaryPred`: predicate characterizing a purely
  relational language `L_P` with a unique unary relation symbol `predSym`.
- `PaperLib.ModelTheory.OMinimality.dyadicGroupAxiomSentences`: the finite six-sentence axiom set
  for discrete dyadic subgroups in `(Language.ring.sum Language.order).sum L_P`
  (`dyadicGroupAxiomSentences_nonempty`).
- `PaperLib.ModelTheory.OMinimality.dyadicRCFTheory`: the first-order theory `T_{2^ℤ}` combining
  `Theory.RCF` with `dyadicGroupAxiomSentences`.

## Main results

- `PaperLib.ModelTheory.OMinimality.exists_orderedRingUnary_embedding_into_saturated`: Zorn
  extension of partial embeddings into `(Order.succ #M₁)`-saturated models of `dyadicRCFTheory`.
- `PaperLib.ModelTheory.OMinimality.dyadicRCFTheory_isModelComplete`: model completeness of
  `dyadicRCFTheory`.
- `PaperLib.ModelTheory.OMinimality.dyadicRCFTheory_isComplete`: completeness of `dyadicRCFTheory`.
- `PaperLib.ModelTheory.OMinimality.dyadicRCFTheory_isDecidable`,
  `PaperLib.ModelTheory.OMinimality.completeTheory_real_pow2_isDecidable`: decidability of
  `dyadicRCFTheory` and of `Th(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)`.

## References

- Lou van den Dries, "The field of reals with a predicate for the powers of two",
  *Manuscripta Mathematica* **54** (1985), 187–195 (DOI: 10.1007/BF01171706).

## Tags

o-minimality, powers of two, model completeness, decidability, saturation, Zorn's lemma
-/

public section

namespace PaperLib.ModelTheory.OMinimality

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open FirstOrder.Language.Structure FirstOrder.OrderedRing FirstOrder.Ring IntermediateField
open Polynomial Set
open scoped Polynomial

/-! ### 1. Parametric Unary-Predicate Signature and First-Order Axiomatization -/

/-- Hypothesis asserting that `L_P : Language.{0, 0}` has no function symbols and a unique relation
symbol `predSym` of arity `1`. -/
structure IsSingletonUnaryPred (L_P : Language.{0, 0}) (predSym : L_P.Relations 1) : Prop where
  /-- `L_P` has no function symbols at any arity. -/
  isEmpty_functions : ∀ n : ℕ, IsEmpty (L_P.Functions n)
  /-- Every relation symbol of `L_P` has arity `1` and equals `predSym`. -/
  eq_predSym : ∀ {n : ℕ} (r : L_P.Relations n), n = 1 ∧ HEq r predSym

private abbrev oringLang : Language.{0, 0} := Language.ring.sum Language.order
private abbrev unaryRingLang (L_P : Language.{0, 0}) : Language.{0, 0} := oringLang.sum L_P

private noncomputable def uZero {L_P : Language.{0, 0}} {α : Type*} : (unaryRingLang L_P).Term α :=
  Term.func (Sum.inl (Sum.inl Ring.zeroFunc) : (unaryRingLang L_P).Functions 0) Fin.elim0

private noncomputable def uOne {L_P : Language.{0, 0}} {α : Type*} : (unaryRingLang L_P).Term α :=
  Term.func (Sum.inl (Sum.inl Ring.oneFunc) : (unaryRingLang L_P).Functions 0) Fin.elim0

private noncomputable def uAdd {L_P : Language.{0, 0}} {α : Type*}
    (t₁ t₂ : (unaryRingLang L_P).Term α) : (unaryRingLang L_P).Term α :=
  Term.func (Sum.inl (Sum.inl Ring.addFunc) : (unaryRingLang L_P).Functions 2) ![t₁, t₂]

private noncomputable def uMul {L_P : Language.{0, 0}} {α : Type*}
    (t₁ t₂ : (unaryRingLang L_P).Term α) : (unaryRingLang L_P).Term α :=
  Term.func (Sum.inl (Sum.inl Ring.mulFunc) : (unaryRingLang L_P).Functions 2) ![t₁, t₂]

private noncomputable def uTwo {L_P : Language.{0, 0}} {α : Type*} : (unaryRingLang L_P).Term α :=
  uAdd uOne uOne

private noncomputable def uPow {L_P : Language.{0, 0}} {α : Type*}
    (t : (unaryRingLang L_P).Term α) : ℕ → (unaryRingLang L_P).Term α
  | 0 => uOne
  | d + 1 => uMul (uPow t d) t

private noncomputable def uLe {L_P : Language.{0, 0}} {α : Type*} {n : ℕ}
    (t₁ t₂ : (unaryRingLang L_P).Term (α ⊕ Fin n)) : (unaryRingLang L_P).BoundedFormula α n :=
  BoundedFormula.rel
    (Sum.inl (Sum.inr Language.orderRel.le) : (unaryRingLang L_P).Relations 2) ![t₁, t₂]

private noncomputable def uLt {L_P : Language.{0, 0}} {α : Type*} {n : ℕ}
    (t₁ t₂ : (unaryRingLang L_P).Term (α ⊕ Fin n)) : (unaryRingLang L_P).BoundedFormula α n :=
  ∼(uLe t₂ t₁)

private noncomputable def uPred {L_P : Language.{0, 0}} (predSym : L_P.Relations 1) {α : Type*}
    {n : ℕ} (t : (unaryRingLang L_P).Term (α ⊕ Fin n)) : (unaryRingLang L_P).BoundedFormula α n :=
  BoundedFormula.rel (Sum.inr predSym : (unaryRingLang L_P).Relations 1) ![t]

private noncomputable def axOneMem {L_P : Language.{0, 0}} (predSym : L_P.Relations 1) :
    (unaryRingLang L_P).Sentence := uPred predSym uOne

private noncomputable def axPos {L_P : Language.{0, 0}} (predSym : L_P.Relations 1) :
    (unaryRingLang L_P).Sentence := ∀' (uPred predSym (&0) ⟹ uLt uZero (&0))

private noncomputable def axMulMem {L_P : Language.{0, 0}} (predSym : L_P.Relations 1) :
    (unaryRingLang L_P).Sentence :=
  ∀' ∀' ((uPred predSym (&0) ⊓ uPred predSym (&1)) ⟹ uPred predSym (uMul (&0) (&1)))

private noncomputable def axInvMem {L_P : Language.{0, 0}} (predSym : L_P.Relations 1) :
    (unaryRingLang L_P).Sentence :=
  ∀' (uPred predSym (&0) ⟹ ∃' (uPred predSym (&1) ⊓ (uMul (&0) (&1)).bdEqual uOne))

private noncomputable def axTwoStep {L_P : Language.{0, 0}} (predSym : L_P.Relations 1) :
    (unaryRingLang L_P).Sentence :=
  uPred predSym uTwo ⊓ ∀' ((uPred predSym (&0) ⊓ uLt uOne (&0)) ⟹ uLe uTwo (&0))

private noncomputable def axFloor {L_P : Language.{0, 0}} (predSym : L_P.Relations 1) :
    (unaryRingLang L_P).Sentence :=
  ∀' (uLt uZero (&0) ⟹ ∃' (uPred predSym (&1) ⊓ (uLe (&1) (&0) ⊓ uLt (&0) (uMul uTwo (&1)))))

/-- Finite six-sentence axiomatization of a discrete dyadic subgroup in
`((Language.ring.sum Language.order).sum L_P)`. -/
noncomputable def dyadicGroupAxiomSentences (L_P : Language.{0, 0})
    (predSym : L_P.Relations 1) : ((Language.ring.sum Language.order).sum L_P).Theory :=
  {axOneMem predSym, axPos predSym, axMulMem predSym, axInvMem predSym,
   axTwoStep predSym, axFloor predSym}

/-- `dyadicGroupAxiomSentences` is nonempty. -/
@[simp]
theorem dyadicGroupAxiomSentences_nonempty (L_P : Language.{0, 0}) (predSym : L_P.Relations 1) :
    (dyadicGroupAxiomSentences L_P predSym).Nonempty :=
  ⟨axOneMem predSym, Or.inl rfl⟩

/-- First-order theory `T_{2^ℤ}` of real closed ordered fields expanded by a discrete dyadic
subgroup in `((Language.ring.sum Language.order).sum L_P)`. -/
noncomputable def dyadicRCFTheory (L_P : Language.{0, 0}) (predSym : L_P.Relations 1) :
    ((Language.ring.sum Language.order).sum L_P).Theory :=
  (LHom.sumInl : (Language.ring.sum Language.order) →ᴸ
      (Language.ring.sum Language.order).sum L_P).onTheory Theory.RCF ∪
    dyadicGroupAxiomSentences L_P predSym

private def predSet (L_P : Language.{0, 0}) (predSym : L_P.Relations 1) (M : Type*)
    [inst : ((Language.ring.sum Language.order).sum L_P).Structure M] : Set M :=
  {x : M | @Structure.RelMap ((Language.ring.sum Language.order).sum L_P) M inst 1
    (Sum.inr predSym) ![x]}

@[instance_reducible]
private def reductOR (L_P : Language.{0, 0}) (M : Type*)
    [((Language.ring.sum Language.order).sum L_P).Structure M] :
    (Language.ring.sum Language.order).Structure M :=
  (LHom.sumInl : oringLang →ᴸ unaryRingLang L_P).reduct M

@[instance_reducible]
private def reductP (L_P : Language.{0, 0}) (M : Type*)
    [((Language.ring.sum Language.order).sum L_P).Structure M] : L_P.Structure M :=
  (LHom.sumInr : L_P →ᴸ unaryRingLang L_P).reduct M

private lemma sum_eq_reduct_unary (L_P : Language.{0, 0}) (M : Type*)
    [inst : ((Language.ring.sum Language.order).sum L_P).Structure M] :
    inst = @Language.sumStructure oringLang L_P M (reductOR L_P M) (reductP L_P M) := by
  cases inst
  congr <;> funext n s x <;> rcases s with s | s <;> rfl

section SyntaxRealize

variable {L_P : Language.{0, 0}} {R : Type*}
  [inst : ((Language.ring.sum Language.order).sum L_P).Structure R]

private lemma realize_uPred (predSym : L_P.Relations 1) {α : Type*} {n : ℕ}
    (v : α → R) (xs : Fin n → R) (t : (unaryRingLang L_P).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (unaryRingLang L_P) R inst α n (uPred predSym t) v xs ↔
      @Term.realize (unaryRingLang L_P) R inst _ (Sum.elim v xs) t ∈ predSet L_P predSym R := by
  change @Structure.RelMap (unaryRingLang L_P) R inst 1 (Sum.inr predSym)
    (fun i ↦ @Term.realize (unaryRingLang L_P) R inst _ (Sum.elim v xs) (![t] i)) ↔ _
  have hvec : (fun i : Fin 1 ↦
      @Term.realize (unaryRingLang L_P) R inst _ (Sum.elim v xs) (![t] i)) =
      ![@Term.realize (unaryRingLang L_P) R inst _ (Sum.elim v xs) t] := by
    ext i; fin_cases i; rfl
  rw [hvec]; rfl

section RingTerms
variable [Ring R]

private lemma realize_uZero_of_sum {S_P : L_P.Structure R} [CompatibleRing R]
    [Language.order.Structure R] (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P)
    {α : Type*} (v : α → R) : @Term.realize (unaryRingLang L_P) R inst α v uZero = 0 := by
  subst hinst; exact CompatibleRing.funMap_zero _

private lemma realize_uOne_of_sum {S_P : L_P.Structure R} [CompatibleRing R]
    [Language.order.Structure R] (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P)
    {α : Type*} (v : α → R) : @Term.realize (unaryRingLang L_P) R inst α v uOne = 1 := by
  subst hinst; exact CompatibleRing.funMap_one _

private lemma realize_uAdd_of_sum {S_P : L_P.Structure R} [CompatibleRing R]
    [Language.order.Structure R] (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P)
    {α : Type*} (v : α → R) (t₁ t₂ : (unaryRingLang L_P).Term α) :
    @Term.realize (unaryRingLang L_P) R inst α v (uAdd t₁ t₂) =
      @Term.realize (unaryRingLang L_P) R inst α v t₁ +
      @Term.realize (unaryRingLang L_P) R inst α v t₂ := by
  subst hinst
  let S_full := @Language.sumStructure oringLang L_P R
    (@Language.sumStructure Language.ring Language.order R _ _) S_P
  change @Structure.funMap Language.ring R _ 2 Ring.addFunc
    (fun i ↦ @Term.realize (unaryRingLang L_P) R S_full α v (![t₁, t₂] i)) = _
  simp [CompatibleRing.funMap_add]

private lemma realize_uMul_of_sum {S_P : L_P.Structure R} [CompatibleRing R]
    [Language.order.Structure R] (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P)
    {α : Type*} (v : α → R) (t₁ t₂ : (unaryRingLang L_P).Term α) :
    @Term.realize (unaryRingLang L_P) R inst α v (uMul t₁ t₂) =
      @Term.realize (unaryRingLang L_P) R inst α v t₁ *
      @Term.realize (unaryRingLang L_P) R inst α v t₂ := by
  subst hinst
  let S_full := @Language.sumStructure oringLang L_P R
    (@Language.sumStructure Language.ring Language.order R _ _) S_P
  change @Structure.funMap Language.ring R _ 2 Ring.mulFunc
    (fun i ↦ @Term.realize (unaryRingLang L_P) R S_full α v (![t₁, t₂] i)) = _
  simp [CompatibleRing.funMap_mul]

private lemma realize_uTwo_of_sum {S_P : L_P.Structure R} [CompatibleRing R]
    [Language.order.Structure R] (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P)
    {α : Type*} (v : α → R) : @Term.realize (unaryRingLang L_P) R inst α v uTwo = 2 := by
  rw [uTwo, realize_uAdd_of_sum hinst, realize_uOne_of_sum hinst, one_add_one_eq_two]

private lemma realize_uPow_of_sum {S_P : L_P.Structure R} [CompatibleRing R]
    [Language.order.Structure R] (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P)
    {α : Type*} (v : α → R) (t : (unaryRingLang L_P).Term α) (d : ℕ) :
    @Term.realize (unaryRingLang L_P) R inst α v (uPow t d) =
      (@Term.realize (unaryRingLang L_P) R inst α v t) ^ d := by
  induction d with
  | zero => rw [uPow, pow_zero, realize_uOne_of_sum hinst]
  | succ d ih => rw [uPow, pow_succ, realize_uMul_of_sum hinst, ih]

variable [LinearOrder R]

private lemma realize_uLe_of_sum {S_P : L_P.Structure R} [CompatibleRing R]
    [Language.order.Structure R]
    [hOrd : @Language.OrderedStructure (Language.ring.sum Language.order) R _ _
      (@Language.sumStructure Language.ring Language.order R _ _)]
    (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P) {α : Type*} {n : ℕ}
    (v : α → R) (xs : Fin n → R) (t₁ t₂ : (unaryRingLang L_P).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (unaryRingLang L_P) R inst α n (uLe t₁ t₂) v xs ↔
      @Term.realize (unaryRingLang L_P) R inst _ (Sum.elim v xs) t₁ ≤
      @Term.realize (unaryRingLang L_P) R inst _ (Sum.elim v xs) t₂ := by
  subst hinst
  let S_or := @Language.sumStructure Language.ring Language.order R _ _
  let S_full := @Language.sumStructure oringLang L_P R S_or S_P
  change @Structure.RelMap oringLang R S_or 2 leSymb
    (fun i ↦ @Term.realize (unaryRingLang L_P) R S_full _ (Sum.elim v xs) (![t₁, t₂] i)) ↔ _
  exact (@relMap_leSymb oringLang R _ _ S_or hOrd _).trans (by simp)

private lemma realize_uLt_of_sum {S_P : L_P.Structure R} [CompatibleRing R]
    [Language.order.Structure R]
    [hOrd : @Language.OrderedStructure (Language.ring.sum Language.order) R _ _
      (@Language.sumStructure Language.ring Language.order R _ _)]
    (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P) {α : Type*} {n : ℕ}
    (v : α → R) (xs : Fin n → R) (t₁ t₂ : (unaryRingLang L_P).Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize (unaryRingLang L_P) R inst α n (uLt t₁ t₂) v xs ↔
      @Term.realize (unaryRingLang L_P) R inst _ (Sum.elim v xs) t₁ <
      @Term.realize (unaryRingLang L_P) R inst _ (Sum.elim v xs) t₂ := by
  rw [uLt, BoundedFormula.realize_not, realize_uLe_of_sum hinst, not_le]

end RingTerms
end SyntaxRealize

private lemma dyadicGroupAxioms_iff_isDyadicSubgroup {L_P : Language.{0, 0}}
    (predSym : L_P.Relations 1) {R : Type*} [Field R] [LinearOrder R]
    [CompatibleRing R] [Language.order.Structure R]
    [hOrd : @Language.OrderedStructure (Language.ring.sum Language.order) R _ _
      (@Language.sumStructure Language.ring Language.order R _ _)]
    {S_P : L_P.Structure R} [inst : ((Language.ring.sum Language.order).sum L_P).Structure R]
    (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P) :
    (R ⊨ dyadicGroupAxiomSentences L_P predSym) ↔
      IsDyadicSubgroup R (predSet L_P predSym R) := by
  have hmem_set : ∀ σ : (unaryRingLang L_P).Sentence,
      σ ∈ dyadicGroupAxiomSentences L_P predSym ↔
        σ = axOneMem predSym ∨ σ = axPos predSym ∨ σ = axMulMem predSym ∨
        σ = axInvMem predSym ∨ σ = axTwoStep predSym ∨ σ = axFloor predSym :=
    fun σ ↦ by simp [dyadicGroupAxiomSentences]
  rw [Theory.model_iff]; simp only [hmem_set, forall_eq_or_imp, forall_eq]
  have h1 : (R ⊨ axOneMem predSym) ↔ (1 : R) ∈ predSet L_P predSym R := by
    simp [axOneMem, Sentence.Realize, Formula.Realize, realize_uPred, realize_uOne_of_sum hinst]
  have h2 : (R ⊨ axPos predSym) ↔ ∀ a ∈ predSet L_P predSym R, 0 < a := by
    simp [axPos, Sentence.Realize, Formula.Realize, realize_uPred, realize_uLt_of_sum hinst,
      realize_uZero_of_sum hinst, Fin.snoc]
  have h3 : (R ⊨ axMulMem predSym) ↔ ∀ a b : R, a ∈ predSet L_P predSym R →
      b ∈ predSet L_P predSym R → a * b ∈ predSet L_P predSym R := by
    simp [axMulMem, Sentence.Realize, Formula.Realize, realize_uPred, realize_uMul_of_sum hinst,
      Fin.snoc, and_imp]
  have h4 : (R ⊨ axInvMem predSym) ↔
      (∀ a ∈ predSet L_P predSym R, ∃ b ∈ predSet L_P predSym R, a * b = 1) := by
    simp [axInvMem, Sentence.Realize, Formula.Realize, realize_uPred, realize_uMul_of_sum hinst,
      realize_uOne_of_sum hinst, Fin.snoc]
  have h5 : (R ⊨ axTwoStep predSym) ↔ (2 : R) ∈ predSet L_P predSym R ∧
      ∀ a : R, a ∈ predSet L_P predSym R → 1 < a → (2 : R) ≤ a := by
    simp [axTwoStep, Sentence.Realize, Formula.Realize, realize_uPred, realize_uTwo_of_sum hinst,
      realize_uLt_of_sum hinst, realize_uLe_of_sum hinst, realize_uOne_of_sum hinst,
      Fin.snoc, and_imp]
  have h6 : (R ⊨ axFloor predSym) ↔
      ∀ x : R, 0 < x → ∃ a ∈ predSet L_P predSym R, a ≤ x ∧ x < 2 * a := by
    simp [axFloor, Sentence.Realize, Formula.Realize, realize_uPred, realize_uLt_of_sum hinst,
      realize_uLe_of_sum hinst, realize_uZero_of_sum hinst, realize_uMul_of_sum hinst,
      realize_uTwo_of_sum hinst, Fin.snoc]
  rw [h1, h2, h3, h4, h5, h6, isDyadicSubgroup_iff]
  refine ⟨fun ⟨hone, hpos, hmul, hinv, ⟨htwo, hstep⟩, hfl⟩ ↦
      ⟨hone, fun _ ha ↦ hpos _ ha, fun _ _ ha hb ↦ hmul _ _ ha hb, fun a ha ↦ ?_,
       htwo, fun _ ha h1a ↦ hstep _ ha h1a, fun _ hx ↦ hfl _ hx⟩,
    fun ⟨hone, hpos, hmul, hinv, htwo, hstep, hfl⟩ ↦
      ⟨hone, fun a ha ↦ hpos ha, fun a b ha hb ↦ hmul ha hb, fun a ha ↦
        ⟨a⁻¹, hinv ha, mul_inv_cancel₀ (hpos ha).ne'⟩,
       ⟨htwo, fun a ha h1a ↦ hstep ha h1a⟩, fun x hx ↦ hfl hx⟩⟩
  obtain ⟨b, hb, hab⟩ := hinv a ha; exact (inv_eq_of_mul_eq_one_right hab) ▸ hb

/-- Characterization of models of `dyadicRCFTheory` on canonical sum structures over compatible
strictly ordered fields. -/
theorem dyadicRCFTheory_iff_models {L_P : Language.{0, 0}} (predSym : L_P.Relations 1)
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [CompatibleRing R] [Language.order.Structure R]
    [hOrd : @Language.OrderedStructure (Language.ring.sum Language.order) R _ _
      (@Language.sumStructure Language.ring Language.order R _ _)]
    (S_P : L_P.Structure R) :
    let inst := @Language.sumStructure (Language.ring.sum Language.order) L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P
    @Theory.Model ((Language.ring.sum Language.order).sum L_P) R inst
        (dyadicRCFTheory L_P predSym) ↔
      IsRealClosed R ∧
        IsDyadicSubgroup R {x : R | @Structure.RelMap L_P R S_P 1 predSym ![x]} := by
  dsimp only
  let S_or := @Language.sumStructure Language.ring Language.order R _ _
  let inst := @Language.sumStructure oringLang L_P R S_or S_P
  let _ : (Language.ring.sum Language.order).Structure R := S_or
  let _ : ((Language.ring.sum Language.order).sum L_P).Structure R := inst
  have _ : (LHom.sumInl : oringLang →ᴸ unaryRingLang L_P).IsExpansionOn R :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  rw [dyadicRCFTheory, Theory.model_union_iff, LHom.onTheory_model, models_RCF_iff_isRealClosed,
    dyadicGroupAxioms_iff_isDyadicSubgroup predSym (S_P := S_P) rfl]
  rfl

/-- `(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)` models `dyadicRCFTheory`. -/
theorem real_models_dyadicRCFTheory {L_P : Language.{0, 0}} (predSym : L_P.Relations 1)
    (S_P : L_P.Structure ℝ)
    (hSP : ∀ x : Fin 1 → ℝ,
      @Structure.RelMap L_P ℝ S_P 1 predSym x ↔ ∃ z : ℤ, x 0 = (2 : ℝ) ^ z) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let inst := @Language.sumStructure (Language.ring.sum Language.order) L_P ℝ
      (@Language.sumStructure Language.ring Language.order ℝ _ _) S_P
    @Theory.Model ((Language.ring.sum Language.order).sum L_P) ℝ inst
      (dyadicRCFTheory L_P predSym) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hset : {x : ℝ | @Structure.RelMap L_P ℝ S_P 1 predSym ![x]} =
      {x : ℝ | ∃ z : ℤ, x = (2 : ℝ) ^ z} := by
    ext x; simpa using hSP ![x]
  exact (dyadicRCFTheory_iff_models predSym ℝ S_P).mpr
    ⟨inferInstance, hset ▸ isDyadicSubgroup_realPow2Set⟩

/-! ### 2. Model Extraction and Embeddings for `dyadicRCFTheory` -/

private lemma with_dyadic_model {L_P : Language.{0, 0}} {predSym : L_P.Relations 1}
    (M : Type*) [inst : ((Language.ring.sum Language.order).sum L_P).Structure M]
    [hmod : M ⊨ dyadicRCFTheory L_P predSym] {Q : Prop}
    (H : ∀ [Field M] [LinearOrder M] [IsStrictOrderedRing M] [IsRealClosed M]
      [CompatibleRing M] [Language.order.Structure M]
      [@Language.OrderedStructure (Language.ring.sum Language.order) M _ _
        (@Language.sumStructure Language.ring Language.order M _ _)],
      (inst = @Language.sumStructure oringLang L_P M
        (@Language.sumStructure Language.ring Language.order M _ _) (reductP L_P M)) →
      IsDyadicSubgroup M (predSet L_P predSym M) → Q) : Q := by
  let _ : (Language.ring.sum Language.order).Structure M := reductOR L_P M
  have hsum_u : inst = @Language.sumStructure oringLang L_P M (reductOR L_P M) (reductP L_P M) :=
    sum_eq_reduct_unary L_P M
  have hRCF_inl : M ⊨ (LHom.sumInl : oringLang →ᴸ unaryRingLang L_P).onTheory Theory.RCF :=
    (Theory.model_union_iff.mp hmod).1
  have hdyad_ax : M ⊨ dyadicGroupAxiomSentences L_P predSym :=
    (Theory.model_union_iff.mp hmod).2
  have _ : @Theory.Model oringLang M (reductOR L_P M) Theory.RCF :=
    (@LHom.onTheory_model oringLang (unaryRingLang L_P) M (reductOR L_P M) inst LHom.sumInl
      (LHom.isExpansionOn_reduct LHom.sumInl M) Theory.RCF).mp hRCF_inl
  let _ : Language.ring.Structure M := ringStructureOfOrderedRingStructure M
  let _ : Language.order.Structure M := orderStructureOfOrderedRingStructure M
  let _ : Field M := fieldOfModelOrderedField M
  let _ : LinearOrder M := linearOrderOfModelOrderedField M
  let _ : CompatibleRing M := compatibleRingOfModelOrderedField M
  have _ : IsStrictOrderedRing M := isStrictOrderedRing_of_model_orderedField M
  have _ : IsRealClosed M := isRealClosed_of_model_RCF M
  have hsum_or : reductOR L_P M = @Language.sumStructure Language.ring Language.order M _ _ :=
    sum_eq_reduct_structures M (inst := reductOR L_P M)
  have hord : @Language.OrderedStructure (Language.ring.sum Language.order) M _ _
      (@Language.sumStructure Language.ring Language.order M _ _) :=
    hsum_or ▸ orderedStructure_of_model_orderedField M (inst := reductOR L_P M)
  have hinst_full : inst = @Language.sumStructure oringLang L_P M
      (@Language.sumStructure Language.ring Language.order M _ _) (reductP L_P M) :=
    hsum_u.trans (by rw [hsum_or])
  have hdyad : IsDyadicSubgroup M (predSet L_P predSym M) :=
    (@dyadicGroupAxioms_iff_isDyadicSubgroup L_P predSym M _ _ _ _ hord (reductP L_P M) inst
      hinst_full).mp hdyad_ax
  exact @H _ _ _ _ _ _ hord hinst_full hdyad

private lemma funMap_ring_of_sum {L_P : Language.{0, 0}} {R : Type*} [Ring R] [CompatibleRing R]
    [Language.order.Structure R] {S_P : L_P.Structure R}
    [inst : ((Language.ring.sum Language.order).sum L_P).Structure R]
    (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P)
    {n : ℕ} (fn : Language.ring.Functions n) (v : Fin n → R) :
    @Structure.funMap ((Language.ring.sum Language.order).sum L_P) R inst n
      (Sum.inl (Sum.inl fn)) v = @Structure.funMap Language.ring R _ n fn v := by
  subst hinst; rfl

private lemma relMap_le_of_sum {L_P : Language.{0, 0}} {R : Type*} [Ring R] [LinearOrder R]
    [CompatibleRing R] [Language.order.Structure R]
    [hOrd : @Language.OrderedStructure (Language.ring.sum Language.order) R _ _
      (@Language.sumStructure Language.ring Language.order R _ _)]
    {S_P : L_P.Structure R} [inst : ((Language.ring.sum Language.order).sum L_P).Structure R]
    (hinst : inst = @Language.sumStructure oringLang L_P R
      (@Language.sumStructure Language.ring Language.order R _ _) S_P) (u v : R) :
    @Structure.RelMap ((Language.ring.sum Language.order).sum L_P) R inst 2
      (Sum.inl (Sum.inr Language.orderRel.le)) ![u, v] ↔ u ≤ v := by
  subst hinst
  exact (@relMap_leSymb oringLang R _ _
    (@Language.sumStructure Language.ring Language.order R _ _) hOrd ![u, v]).trans (by simp)

private def unpackUnaryEmbedding {L_P : Language.{0, 0}} {predSym : L_P.Relations 1}
    {R₁ R₂ : Type*} [Field R₁] [LinearOrder R₁] [CompatibleRing R₁] [Language.order.Structure R₁]
    [hOrd₁ : @Language.OrderedStructure (Language.ring.sum Language.order) R₁ _ _
      (@Language.sumStructure Language.ring Language.order R₁ _ _)]
    {S_P₁ : L_P.Structure R₁} [inst₁ : ((Language.ring.sum Language.order).sum L_P).Structure R₁]
    (hinst₁ : inst₁ = @Language.sumStructure oringLang L_P R₁
      (@Language.sumStructure Language.ring Language.order R₁ _ _) S_P₁)
    [Field R₂] [LinearOrder R₂] [CompatibleRing R₂] [Language.order.Structure R₂]
    [hOrd₂ : @Language.OrderedStructure (Language.ring.sum Language.order) R₂ _ _
      (@Language.sumStructure Language.ring Language.order R₂ _ _)]
    {S_P₂ : L_P.Structure R₂} [inst₂ : ((Language.ring.sum Language.order).sum L_P).Structure R₂]
    (hinst₂ : inst₂ = @Language.sumStructure oringLang L_P R₂
      (@Language.sumStructure Language.ring Language.order R₂ _ _) S_P₂)
    (f : R₁ ↪[(Language.ring.sum Language.order).sum L_P] R₂) :
    { g : R₁ →+* R₂ // (∀ x, g x = f x) ∧ StrictMono g ∧
      ∀ x : R₁, f x ∈ predSet L_P predSym R₂ ↔ x ∈ predSet L_P predSym R₁ } := by
  let g : R₁ →+* R₂ :=
    { toFun := f
      map_one' := by
        have h : f (@Structure.funMap (unaryRingLang L_P) R₁ inst₁ 0
            (Sum.inl (Sum.inl Ring.oneFunc)) Fin.elim0) =
          @Structure.funMap (unaryRingLang L_P) R₂ inst₂ 0
            (Sum.inl (Sum.inl Ring.oneFunc)) ((f : R₁ → R₂) ∘ Fin.elim0) := f.map_fun' _ _
        rwa [funMap_ring_of_sum hinst₁, funMap_ring_of_sum hinst₂,
          CompatibleRing.funMap_one, CompatibleRing.funMap_one] at h
      map_zero' := by
        have h : f (@Structure.funMap (unaryRingLang L_P) R₁ inst₁ 0
            (Sum.inl (Sum.inl Ring.zeroFunc)) Fin.elim0) =
          @Structure.funMap (unaryRingLang L_P) R₂ inst₂ 0
            (Sum.inl (Sum.inl Ring.zeroFunc)) ((f : R₁ → R₂) ∘ Fin.elim0) := f.map_fun' _ _
        rwa [funMap_ring_of_sum hinst₁, funMap_ring_of_sum hinst₂,
          CompatibleRing.funMap_zero, CompatibleRing.funMap_zero] at h
      map_mul' := fun x y ↦ by
        have h : f (@Structure.funMap (unaryRingLang L_P) R₁ inst₁ 2
            (Sum.inl (Sum.inl Ring.mulFunc)) ![x, y]) =
          @Structure.funMap (unaryRingLang L_P) R₂ inst₂ 2
            (Sum.inl (Sum.inl Ring.mulFunc)) ((f : R₁ → R₂) ∘ ![x, y]) := f.map_fun' _ _
        have hv : (f : R₁ → R₂) ∘ ![x, y] = ![f x, f y] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hv, funMap_ring_of_sum hinst₁, funMap_ring_of_sum hinst₂,
          CompatibleRing.funMap_mul, CompatibleRing.funMap_mul] at h
        exact h
      map_add' := fun x y ↦ by
        have h : f (@Structure.funMap (unaryRingLang L_P) R₁ inst₁ 2
            (Sum.inl (Sum.inl Ring.addFunc)) ![x, y]) =
          @Structure.funMap (unaryRingLang L_P) R₂ inst₂ 2
            (Sum.inl (Sum.inl Ring.addFunc)) ((f : R₁ → R₂) ∘ ![x, y]) := f.map_fun' _ _
        have hv : (f : R₁ → R₂) ∘ ![x, y] = ![f x, f y] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hv, funMap_ring_of_sum hinst₁, funMap_ring_of_sum hinst₂,
          CompatibleRing.funMap_add, CompatibleRing.funMap_add] at h
        exact h }
  refine ⟨g, fun _ ↦ rfl, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · have hr : @Structure.RelMap (unaryRingLang L_P) R₂ inst₂ 2
        (Sum.inl (Sum.inr Language.orderRel.le)) ((f : R₁ → R₂) ∘ ![x, y]) ↔
      @Structure.RelMap (unaryRingLang L_P) R₁ inst₁ 2
        (Sum.inl (Sum.inr Language.orderRel.le)) ![x, y] := f.map_rel' _ _
    have hv : (f : R₁ → R₂) ∘ ![x, y] = ![f x, f y] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv, relMap_le_of_sum hinst₂, relMap_le_of_sum hinst₁] at hr
    exact lt_of_le_of_ne (hr.mpr hxy.le) fun heq ↦ hxy.ne (f.injective heq)
  · have hr : @Structure.RelMap (unaryRingLang L_P) R₂ inst₂ 1
        (Sum.inr predSym) ((f : R₁ → R₂) ∘ ![x]) ↔
      @Structure.RelMap (unaryRingLang L_P) R₁ inst₁ 1
        (Sum.inr predSym) ![x] := f.map_rel' _ _
    have hv : (f : R₁ → R₂) ∘ ![x] = ![f x] := funext fun i ↦ by fin_cases i; rfl
    rwa [hv] at hr

private def mkUnaryRingEmbedding {L_P : Language.{0, 0}} {predSym : L_P.Relations 1}
    (hLP : IsSingletonUnaryPred L_P predSym) {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [CompatibleRing R₁] [Language.order.Structure R₁]
    [hOrd₁ : @Language.OrderedStructure (Language.ring.sum Language.order) R₁ _ _
      (@Language.sumStructure Language.ring Language.order R₁ _ _)]
    {S_P₁ : L_P.Structure R₁} [inst₁ : ((Language.ring.sum Language.order).sum L_P).Structure R₁]
    (hinst₁ : inst₁ = @Language.sumStructure oringLang L_P R₁
      (@Language.sumStructure Language.ring Language.order R₁ _ _) S_P₁)
    [Field R₂] [LinearOrder R₂] [CompatibleRing R₂] [Language.order.Structure R₂]
    [hOrd₂ : @Language.OrderedStructure (Language.ring.sum Language.order) R₂ _ _
      (@Language.sumStructure Language.ring Language.order R₂ _ _)]
    {S_P₂ : L_P.Structure R₂} [inst₂ : ((Language.ring.sum Language.order).sum L_P).Structure R₂]
    (hinst₂ : inst₂ = @Language.sumStructure oringLang L_P R₂
      (@Language.sumStructure Language.ring Language.order R₂ _ _) S_P₂)
    (f : R₁ →+* R₂) (hf_mono : StrictMono f)
    (hf_pred : ∀ x : R₁, f x ∈ predSet L_P predSym R₂ ↔ x ∈ predSet L_P predSym R₁) :
    R₁ ↪[unaryRingLang L_P] R₂ where
  toFun := f
  inj' := f.injective
  map_fun' {n} fn x := by
    subst hinst₁; subst hinst₂
    rcases fn with (fn | fn) | fn
    · change f (@Structure.funMap Language.ring R₁ _ n fn x) =
        @Structure.funMap Language.ring R₂ _ n fn (f ∘ x)
      cases fn <;> simp
    · exact isEmptyElim fn
    · exact (hLP.isEmpty_functions n).elim fn
  map_rel' {n} rl x := by
    rcases rl with (rl | rl) | rl
    · exact isEmptyElim rl
    · subst hinst₁; subst hinst₂; cases rl
      let S_or₁ := @Language.sumStructure Language.ring Language.order R₁ _ _
      let S_or₂ := @Language.sumStructure Language.ring Language.order R₂ _ _
      change @Structure.RelMap oringLang R₂ S_or₂ 2 leSymb (f ∘ x) ↔
        @Structure.RelMap oringLang R₁ S_or₁ 2 leSymb x
      rw [@relMap_leSymb oringLang R₂ _ _ S_or₂ hOrd₂, @relMap_leSymb oringLang R₁ _ _ S_or₁ hOrd₁]
      exact hf_mono.le_iff_le
    · obtain ⟨rfl, hrl⟩ := hLP.eq_predSym rl; cases hrl
      have hx₁ : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
      have hx₂ : f ∘ x = ![f (x 0)] := funext fun i ↦ by fin_cases i; rfl
      rw [hx₂, hx₁]; exact hf_pred (x 0)

/-! ### 3. Saturated `1`-Type Realization and Zorn Embedding Theorem -/

private lemma exists_dyadic_cut_and_congr_in_saturated {L_P : Language.{0, 0}}
    (predSym : L_P.Relations 1) {R₁ R₂ : Type}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    [CompatibleRing R₂] [Language.order.Structure R₂]
    [hOrd₂ : @Language.OrderedStructure (Language.ring.sum Language.order) R₂ _ _
      (@Language.sumStructure Language.ring Language.order R₂ _ _)]
    {S_P₂ : L_P.Structure R₂} [inst₂ : ((Language.ring.sum Language.order).sum L_P).Structure R₂]
    (hinst₂ : inst₂ = @Language.sumStructure oringLang L_P R₂
      (@Language.sumStructure Language.ring Language.order R₂ _ _) S_P₂)
    {A₁ : Set R₁} (hA₁ : IsDyadicSubgroup R₁ A₁)
    (hA₂ : IsDyadicSubgroup R₂ (predSet L_P predSym R₂))
    (hsat : ((Language.ring.sum Language.order).sum L_P).IsLambdaSaturated R₂ (Order.succ #R₁))
    {E : Subfield R₁} (ι : E →+* R₂) (hι : StrictMono ι)
    (hmem : ∀ c : E, (c : R₁) ∈ A₁ → ι c ∈ predSet L_P predSym R₂)
    {a₁ : R₁} (ha₁ : a₁ ∈ A₁) (ha₁_notE : a₁ ∉ E) :
    ∃ a₂ : R₂, HasSameDyadicCut A₁ (predSet L_P predSym R₂) E ι a₁ a₂ ∧
      ∀ (m r : ℕ), 1 ≤ m → r < m →
        (∃ g ∈ A₁, a₁ = (2 : R₁) ^ r * g ^ m) →
        (∃ g ∈ predSet L_P predSym R₂, a₂ = (2 : R₂) ^ r * g ^ m) := by
  classical
  let A₂ := predSet L_P predSym R₂
  let pVar (c : ↥E) {k : ℕ} : (unaryRingLang L_P).Term ((↥E ⊕ Unit) ⊕ Fin k) :=
    Term.var (Sum.inl (Sum.inl c))
  let wVar {k : ℕ} : (unaryRingLang L_P).Term ((↥E ⊕ Unit) ⊕ Fin k) :=
    Term.var (Sum.inl (Sum.inr ()))
  let bVar0 : (unaryRingLang L_P).Term ((↥E ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let LoIdx := {c : ↥E // (c : R₁) ∈ A₁ ∧ (c : R₁) < a₁}
  let HiIdx := {c : ↥E // (c : R₁) ∈ A₁ ∧ a₁ < (c : R₁)}
  let CgIdx := {mr : ℕ × ℕ // 1 ≤ mr.1 ∧ mr.2 < mr.1 ∧ ∃ g ∈ A₁, a₁ = (2 : R₁) ^ mr.2 * g ^ mr.1}
  let Idx := Unit ⊕ LoIdx ⊕ HiIdx ⊕ CgIdx
  let mkForm : Idx → (unaryRingLang L_P).Formula (↥E ⊕ Unit)
    | .inl () => uPred predSym wVar
    | .inr (.inl c) => uLt (pVar c.val) wVar
    | .inr (.inr (.inl c)) => uLt wVar (pVar c.val)
    | .inr (.inr (.inr mr)) =>
      ∃' (uPred predSym bVar0 ⊓ wVar.bdEqual (uMul (uPow uTwo mr.val.2) (uPow bVar0 mr.val.1)))
  have hrealize_mkForm : ∀ (idx : Idx) (x : R₂),
      (mkForm idx).Realize (Sum.elim (fun c : ↥E ↦ ι c) (fun _ : Unit ↦ x)) ↔
        match idx with
        | .inl () => x ∈ A₂
        | .inr (.inl c) => ι c.val < x
        | .inr (.inr (.inl c)) => x < ι c.val
        | .inr (.inr (.inr mr)) => ∃ g ∈ A₂, x = (2 : R₂) ^ mr.val.2 * g ^ mr.val.1 := by
    intro idx x; rcases idx with ⟨⟩ | c | c | mr
    · simp [mkForm, Formula.Realize, realize_uPred, wVar, A₂]
    · simp [mkForm, Formula.Realize, realize_uLt_of_sum hinst₂, pVar, wVar]
    · simp [mkForm, Formula.Realize, realize_uLt_of_sum hinst₂, pVar, wVar]
    · simp [mkForm, Formula.Realize, realize_uPred, realize_uMul_of_sum hinst₂,
        realize_uPow_of_sum hinst₂, realize_uTwo_of_sum hinst₂, wVar, bVar0, Fin.snoc, A₂]
  have hfin_sat : (unaryRingLang L_P).IsFinitelySatisfiableOver
      (fun c : ↥E ↦ ι c) (Set.range mkForm) := by
    intro s hs
    have hpre : ∀ φ : s, ∃ idx : Idx, mkForm idx = φ.val := fun φ ↦ hs φ.property
    let I₀ : Finset Idx := s.attach.image fun φ ↦ Classical.choose (hpre φ)
    let L_set : Finset ↥E := I₀.biUnion fun | .inr (.inl c) => {c.val} | _ => ∅
    let U_set : Finset ↥E := I₀.biUnion fun | .inr (.inr (.inl c)) => {c.val} | _ => ∅
    let C_set : Finset CgIdx := I₀.biUnion fun | .inr (.inr (.inr mr)) => {mr} | _ => ∅
    have hL_mem : ∀ c ∈ L_set, (c : R₁) ∈ A₁ ∧ (c : R₁) < a₁ := fun c hc ↦ by
      rcases Finset.mem_biUnion.mp hc with ⟨_ | c₀ | _ | _, _, h⟩
      · exact False.elim (Finset.notMem_empty _ h)
      · exact (Finset.mem_singleton.mp h) ▸ c₀.property
      · exact False.elim (Finset.notMem_empty _ h)
      · exact False.elim (Finset.notMem_empty _ h)
    have hU_mem : ∀ c ∈ U_set, (c : R₁) ∈ A₁ ∧ a₁ < (c : R₁) := fun c hc ↦ by
      rcases Finset.mem_biUnion.mp hc with ⟨_ | _ | c₀ | _, _, h⟩
      · exact False.elim (Finset.notMem_empty _ h)
      · exact False.elim (Finset.notMem_empty _ h)
      · exact (Finset.mem_singleton.mp h) ▸ c₀.property
      · exact False.elim (Finset.notMem_empty _ h)
    let M : ℕ := ∏ mr ∈ C_set, mr.val.1
    have hM1 : 1 ≤ M := Finset.one_le_prod fun mr _ ↦ mr.property.1
    obtain ⟨rM, hrM, g₁, hg₁_A₁, ha₁_M⟩ := hA₁.exists_eq_two_pow_mul_pow ha₁ hM1
    have hcongr_from_M : ∀ {h₂ : R₂}, h₂ ∈ A₂ → ∀ mr ∈ C_set,
        ∃ g ∈ A₂, (2 : R₂) ^ rM * h₂ ^ M = (2 : R₂) ^ mr.val.2 * g ^ mr.val.1 := by
      intro h₂ hh₂ mr hmr; obtain ⟨hm1, _, g, hg_A₁, ha₁_mr⟩ := mr.property
      obtain ⟨k, hMk⟩ := Finset.dvd_prod_of_mem (fun x : CgIdx ↦ x.val.1) hmr
      have hMk' : M = mr.val.1 * k := hMk
      have hpow_two : (2 : R₁) ^ ((rM : ℤ) - (mr.val.2 : ℤ)) = (g * (g₁ ^ k)⁻¹) ^ mr.val.1 := by
        have hg₁_ne : (g₁ ^ k) ^ mr.val.1 ≠ 0 :=
          pow_ne_zero _ (pow_ne_zero _ (hA₁.pos hg₁_A₁).ne')
        have h1 : (2 : R₁) ^ rM * (g₁ ^ k) ^ mr.val.1 = (2 : R₁) ^ mr.val.2 * g ^ mr.val.1 :=
          calc (2 : R₁) ^ rM * (g₁ ^ k) ^ mr.val.1
              = (2 : R₁) ^ rM * g₁ ^ M := by rw [← pow_mul, mul_comm k, ← hMk']
            _ = a₁ := ha₁_M.symm
            _ = (2 : R₁) ^ mr.val.2 * g ^ mr.val.1 := ha₁_mr
        rw [zpow_sub₀ (by norm_num : (2 : R₁) ≠ 0), zpow_natCast, zpow_natCast, mul_pow, inv_pow]
        field_simp [hg₁_ne, (pow_pos (by norm_num : (0 : R₁) < 2) mr.val.2).ne']; linarith
      have hcomb_A₁ : g * (g₁ ^ k)⁻¹ ∈ A₁ :=
        hA₁.mul_mem hg_A₁ (hA₁.inv_mem (hA₁.pow_mem hg₁_A₁ k))
      obtain ⟨q, hq⟩ := hA₁.dvd_of_two_zpow_eq_pow hm1 hcomb_A₁ hpow_two
      have hrM_eq : (rM : ℤ) = (mr.val.2 : ℤ) + (mr.val.1 : ℤ) * q := by linarith
      refine ⟨(2 : R₂) ^ q * h₂ ^ k, hA₂.mul_mem (hA₂.zpow_two_mem q) (hA₂.pow_mem hh₂ k), ?_⟩
      rw [← zpow_natCast (2 : R₂) rM, hrM_eq, zpow_add₀ (by norm_num : (2 : R₂) ≠ 0),
        zpow_natCast, hMk', mul_comm mr.val.1 k, pow_mul, mul_pow,
        ← zpow_natCast ((2 : R₂) ^ q) mr.val.1, ← zpow_mul, mul_comm q, mul_assoc]
    have hex_h₂ : ∃ h₂ ∈ A₂, (∀ c ∈ L_set, ι c < (2 : R₂) ^ rM * h₂ ^ M) ∧
        (∀ c ∈ U_set, (2 : R₂) ^ rM * h₂ ^ M < ι c) := by
      rcases L_set.eq_empty_or_nonempty with hLe | hLne
      · rcases U_set.eq_empty_or_nonempty with hUe | hUne
        · exact ⟨1, hA₂.one_mem, by simp [hLe], by simp [hUe]⟩
        · let U : ↥E := U_set.min' hUne
          have hU_in : (U : R₁) ∈ A₁ ∧ a₁ < (U : R₁) := hU_mem U (U_set.min'_mem hUne)
          obtain ⟨u, hu, b₂, hb₂_A₂, hιU⟩ := hA₂.exists_eq_two_pow_mul_pow (hmem U hU_in.1) hM1
          refine ⟨2⁻¹ * b₂, hA₂.mul_mem (hA₂.inv_mem hA₂.two_mem) hb₂_A₂, by simp [hLe],
            fun c hc ↦ ?_⟩
          have hlt_U : (2 : R₂) ^ rM * (2⁻¹ * b₂) ^ M < ι U := by
            have hb₂M_pos : (0 : R₂) < b₂ ^ M := pow_pos (hA₂.pos hb₂_A₂) M
            rw [hιU, mul_pow, inv_pow]
            have hpow_lt : (2 : R₂) ^ rM * ((2 : R₂) ^ M)⁻¹ < (2 : R₂) ^ u := by
              rw [← zpow_natCast (2 : R₂) rM, ← zpow_natCast (2 : R₂) M, ← zpow_neg,
                ← zpow_add₀ (by norm_num : (2 : R₂) ≠ 0), ← zpow_natCast (2 : R₂) u]
              exact zpow_lt_zpow_right₀ (by norm_num : (1 : R₂) < 2) (by omega)
            calc (2 : R₂) ^ rM * (((2 : R₂) ^ M)⁻¹ * b₂ ^ M)
                = ((2 : R₂) ^ rM * ((2 : R₂) ^ M)⁻¹) * b₂ ^ M := by ring
              _ < (2 : R₂) ^ u * b₂ ^ M := mul_lt_mul_of_pos_right hpow_lt hb₂M_pos
          exact hlt_U.trans_le (hι.monotone (U_set.min'_le c hc))
      · let L : ↥E := L_set.max' hLne
        have hL_in : (L : R₁) ∈ A₁ ∧ (L : R₁) < a₁ := hL_mem L (L_set.max'_mem hLne)
        obtain ⟨s_rem, hs_rem, b₂, hb₂_A₂, hιL⟩ :=
          hA₂.exists_eq_two_pow_mul_pow (hmem L hL_in.1) hM1
        have hb₂M_pos : (0 : R₂) < b₂ ^ M := pow_pos (hA₂.pos hb₂_A₂) M
        have hgt_L : ι L < (2 : R₂) ^ rM * (2 * b₂) ^ M := by
          rw [hιL, mul_pow]
          have hpow_gt : (2 : R₂) ^ s_rem < (2 : R₂) ^ rM * (2 : R₂) ^ M := by
            rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num : (1 : R₂) < 2) (by omega)
          calc (2 : R₂) ^ s_rem * b₂ ^ M
              < ((2 : R₂) ^ rM * (2 : R₂) ^ M) * b₂ ^ M := mul_lt_mul_of_pos_right hpow_gt hb₂M_pos
            _ = (2 : R₂) ^ rM * ((2 : R₂) ^ M * b₂ ^ M) := by ring
        rcases U_set.eq_empty_or_nonempty with hUe | hUne
        · exact ⟨2 * b₂, hA₂.mul_mem hA₂.two_mem hb₂_A₂,
            fun c hc ↦ (hι.monotone (L_set.le_max' c hc)).trans_lt hgt_L, by simp [hUe]⟩
        · let U : ↥E := U_set.min' hUne
          have hU_in : (U : R₁) ∈ A₁ ∧ a₁ < (U : R₁) := hU_mem U (U_set.min'_mem hUne)
          have hgap₁ : (2 : R₁) ^ (2 * M) * (L : R₁) < (U : R₁) := by
            by_contra hle; push Not at hle; have hL_pos : 0 < (L : R₁) := hA₁.pos hL_in.1
            have hlo : (2 : R₁) ^ (0 : ℤ) ≤ a₁ / (L : R₁) := by
              rw [zpow_zero]; exact (one_le_div hL_pos).mpr hL_in.2.le
            have hhi : a₁ / (L : R₁) ≤ (2 : R₁) ^ (2 * (M : ℤ)) := by
              rw [show (2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by omega, zpow_natCast]
              exact (div_le_iff₀ hL_pos).mpr (hU_in.2.le.trans hle)
            obtain ⟨z, _, _, hqz⟩ :=
              hA₁.eq_two_zpow_of_zpow_le_zpow (hA₁.div_mem ha₁ hL_in.1) (by omega) hlo hhi
            have ha₁_eq : a₁ = (2 : R₁) ^ z * (L : R₁) := (div_eq_iff hL_pos.ne').mp hqz
            have h2E : (2 : R₁) ∈ E := one_add_one_eq_two (R := R₁) ▸ E.add_mem E.one_mem E.one_mem
            exact ha₁_notE (ha₁_eq ▸ E.mul_mem (E.zpow_mem h2E z) L.property)
          have hgap₂ : (2 : R₂) ^ (2 * M) * ι L < ι U := by
            simpa [map_mul, map_pow, map_ofNat] using hι (show (2 : E) ^ (2 * M) * L < U from hgap₁)
          have hlt_U : (2 : R₂) ^ rM * (2 * b₂) ^ M < ι U := by
            refine lt_trans ?_ hgap₂; rw [hιL, mul_pow]
            have hpow_lt : (2 : R₂) ^ rM * (2 : R₂) ^ M <
                (2 : R₂) ^ (2 * M) * (2 : R₂) ^ s_rem := by
              rw [← pow_add, ← pow_add]
              exact pow_lt_pow_right₀ (by norm_num : (1 : R₂) < 2) (by omega)
            calc (2 : R₂) ^ rM * ((2 : R₂) ^ M * b₂ ^ M)
                = ((2 : R₂) ^ rM * (2 : R₂) ^ M) * b₂ ^ M := by ring
              _ < ((2 : R₂) ^ (2 * M) * (2 : R₂) ^ s_rem) * b₂ ^ M :=
                  mul_lt_mul_of_pos_right hpow_lt hb₂M_pos
              _ = (2 : R₂) ^ (2 * M) * ((2 : R₂) ^ s_rem * b₂ ^ M) := by ring
          exact ⟨2 * b₂, hA₂.mul_mem hA₂.two_mem hb₂_A₂,
            fun c hc ↦ (hι.monotone (L_set.le_max' c hc)).trans_lt hgt_L,
            fun c hc ↦ hlt_U.trans_le (hι.monotone (U_set.min'_le c hc))⟩
    obtain ⟨h₂, hh₂_A₂, hh₂_lo, hh₂_hi⟩ := hex_h₂
    refine ⟨fun _ ↦ (2 : R₂) ^ rM * h₂ ^ M, fun φ hφ ↦ ?_⟩
    let idx := Classical.choose (hpre ⟨φ, hφ⟩)
    have hidx_eq : mkForm idx = φ := Classical.choose_spec (hpre ⟨φ, hφ⟩)
    have hidx_I₀ : idx ∈ I₀ := Finset.mem_image.mpr ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, rfl⟩
    rw [← hidx_eq, hrealize_mkForm]; rcases idx with ⟨⟩ | c | c | mr
    · exact hA₂.mul_mem (hA₂.pow_mem hA₂.two_mem rM) (hA₂.pow_mem hh₂_A₂ M)
    · exact hh₂_lo c.val (Finset.mem_biUnion.mpr ⟨.inr (.inl c), hidx_I₀, by simp⟩)
    · exact hh₂_hi c.val (Finset.mem_biUnion.mpr ⟨.inr (.inr (.inl c)), hidx_I₀, by simp⟩)
    · exact hcongr_from_M hh₂_A₂ mr
        (Finset.mem_biUnion.mpr ⟨.inr (.inr (.inr mr)), hidx_I₀, by simp⟩)
  have hcard_lt : #(↥E) < Order.succ #R₁ :=
    lt_of_le_of_lt (Cardinal.mk_subtype_le _) (Order.lt_succ #R₁)
  obtain ⟨a₂, ha₂_all⟩ := (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hcard_lt
    (fun c : ↥E ↦ ι c) (Set.range mkForm) hfin_sat
  have ha₂_A₂ : a₂ ∈ A₂ := by
    simpa [hrealize_mkForm] using ha₂_all (mkForm (.inl ())) ⟨.inl (), rfl⟩
  exact ⟨a₂, ⟨ha₁, ha₁_notE, ha₂_A₂,
    fun c hc hlt ↦ (hrealize_mkForm (.inr (.inl ⟨c, hc, hlt⟩)) a₂).mp
      (ha₂_all _ ⟨.inr (.inl ⟨c, hc, hlt⟩), rfl⟩),
    fun c hc hgt ↦ (hrealize_mkForm (.inr (.inr (.inl ⟨c, hc, hgt⟩))) a₂).mp
      (ha₂_all _ ⟨.inr (.inr (.inl ⟨c, hc, hgt⟩)), rfl⟩)⟩,
    fun m r hm hr hcg ↦ (hrealize_mkForm (.inr (.inr (.inr ⟨(m, r), hm, hr, hcg⟩))) a₂).mp
      (ha₂_all _ ⟨.inr (.inr (.inr ⟨(m, r), hm, hr, hcg⟩)), rfl⟩)⟩

private lemma exists_field_cut_in_saturated {L_P : Language.{0, 0}} {R₁ R₂ : Type}
    [Field R₁] [LinearOrder R₁] [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    [CompatibleRing R₂] [Language.order.Structure R₂]
    [hOrd₂ : @Language.OrderedStructure (Language.ring.sum Language.order) R₂ _ _
      (@Language.sumStructure Language.ring Language.order R₂ _ _)]
    {S_P₂ : L_P.Structure R₂} [inst₂ : ((Language.ring.sum Language.order).sum L_P).Structure R₂]
    (hinst₂ : inst₂ = @Language.sumStructure oringLang L_P R₂
      (@Language.sumStructure Language.ring Language.order R₂ _ _) S_P₂)
    (hsat : ((Language.ring.sum Language.order).sum L_P).IsLambdaSaturated R₂ (Order.succ #R₁))
    {E : Subfield R₁} (ι : E →+* R₂) (hι : StrictMono ι) {x₁ : R₁} :
    ∃ x₂ : R₂, ∀ e : E, ((e : R₁) < x₁ → ι e < x₂) ∧ (x₁ < (e : R₁) → x₂ < ι e) := by
  classical
  let pVar (e : ↥E) : (unaryRingLang L_P).Term ((↥E ⊕ Unit) ⊕ Fin 0) :=
    Term.var (Sum.inl (Sum.inl e))
  let wVar : (unaryRingLang L_P).Term ((↥E ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let Idx := {e : ↥E // (e : R₁) < x₁} ⊕ {e : ↥E // x₁ < (e : R₁)}
  let mkForm : Idx → (unaryRingLang L_P).Formula (↥E ⊕ Unit)
    | .inl e => uLt (pVar e.val) wVar | .inr e => uLt wVar (pVar e.val)
  have hrealize : ∀ (idx : Idx) (x : R₂),
      (mkForm idx).Realize (Sum.elim (fun e : ↥E ↦ ι e) (fun _ : Unit ↦ x)) ↔
        match idx with | .inl e => ι e.val < x | .inr e => x < ι e.val := by
    rintro (e | e) x <;> simp [mkForm, Formula.Realize, realize_uLt_of_sum hinst₂, pVar, wVar]
  have hfin_sat : (unaryRingLang L_P).IsFinitelySatisfiableOver
      (fun e : ↥E ↦ ι e) (Set.range mkForm) := by
    intro s hs; have hpre : ∀ φ : s, ∃ idx : Idx, mkForm idx = φ.val := fun φ ↦ hs φ.property
    let I₀ : Finset Idx := s.attach.image fun φ ↦ Classical.choose (hpre φ)
    let L_set : Finset ↥E := I₀.biUnion fun | .inl e => {e.val} | .inr _ => ∅
    let U_set : Finset ↥E := I₀.biUnion fun | .inl _ => ∅ | .inr e => {e.val}
    have hL_lt : ∀ e ∈ L_set, (e : R₁) < x₁ := fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨e₀ | _, _, h⟩
      · exact (Finset.mem_singleton.mp h) ▸ e₀.property
      · exact False.elim (Finset.notMem_empty _ h)
    have hU_gt : ∀ e ∈ U_set, x₁ < (e : R₁) := fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨_ | e₀, _, h⟩
      · exact False.elim (Finset.notMem_empty _ h)
      · exact (Finset.mem_singleton.mp h) ▸ e₀.property
    have hex_x : ∃ x₀ : R₂, (∀ e ∈ L_set, ι e < x₀) ∧ (∀ e ∈ U_set, x₀ < ι e) := by
      rcases L_set.eq_empty_or_nonempty with hLe | hLne
      · rcases U_set.eq_empty_or_nonempty with hUe | hUne
        · exact ⟨0, by simp [hLe], by simp [hUe]⟩
        · exact ⟨ι (U_set.min' hUne) - 1, by simp [hLe],
            fun e he ↦ by linarith [hι.monotone (U_set.min'_le e he)]⟩
      · rcases U_set.eq_empty_or_nonempty with hUe | hUne
        · exact ⟨ι (L_set.max' hLne) + 1,
            fun e he ↦ by linarith [hι.monotone (L_set.le_max' e he)], by simp [hUe]⟩
        · let e₁ := L_set.max' hLne; let e₂ := U_set.min' hUne
          have he₁₂ : ι e₁ < ι e₂ := hι (show e₁ < e₂ from
            (hL_lt e₁ (L_set.max'_mem hLne)).trans (hU_gt e₂ (U_set.min'_mem hUne)))
          exact ⟨(ι e₁ + ι e₂) / 2, fun e he ↦ by linarith [hι.monotone (L_set.le_max' e he)],
            fun e he ↦ by linarith [hι.monotone (U_set.min'_le e he)]⟩
    obtain ⟨x₀, hlo, hhi⟩ := hex_x; refine ⟨fun _ ↦ x₀, fun φ hφ ↦ ?_⟩
    let idx := Classical.choose (hpre ⟨φ, hφ⟩)
    have hidx_eq : mkForm idx = φ := Classical.choose_spec (hpre ⟨φ, hφ⟩)
    have hidx_I₀ : idx ∈ I₀ := Finset.mem_image.mpr ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, rfl⟩
    rw [← hidx_eq, hrealize]; rcases idx with e | e
    · exact hlo e.val (Finset.mem_biUnion.mpr ⟨.inl e, hidx_I₀, by simp⟩)
    · exact hhi e.val (Finset.mem_biUnion.mpr ⟨.inr e, hidx_I₀, by simp⟩)
  have hcard_lt : #(↥E) < Order.succ #R₁ :=
    lt_of_le_of_lt (Cardinal.mk_subtype_le _) (Order.lt_succ #R₁)
  obtain ⟨x₂, hx₂_all⟩ := (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hcard_lt
    (fun e : ↥E ↦ ι e) (Set.range mkForm) hfin_sat
  exact ⟨x₂, fun e ↦
    ⟨fun hlt ↦ (hrealize (.inl ⟨e, hlt⟩) x₂).mp (hx₂_all _ ⟨.inl ⟨e, hlt⟩, rfl⟩),
     fun hgt ↦ (hrealize (.inr ⟨e, hgt⟩) x₂).mp (hx₂_all _ ⟨.inr ⟨e, hgt⟩, rfl⟩)⟩⟩

private structure DyadicPartialEmb (R₁ R₂ : Type) [Field R₁] [LinearOrder R₁]
    [Field R₂] [LinearOrder R₂] (A₁ : Set R₁) (A₂ : Set R₂) where
  carrier : Subfield R₁
  isRealClosed : IsRealClosed carrier
  dyadicClosed : IsDyadicClosedSubfield R₁ A₁ carrier
  hom : carrier →+* R₂
  strictMono : StrictMono hom
  maps_dyadic : ∀ a : carrier, (a : R₁) ∈ A₁ → hom a ∈ A₂

private instance instPartialOrderDyadicPartialEmb {R₁ R₂ : Type} [Field R₁] [LinearOrder R₁]
    [Field R₂] [LinearOrder R₂] {A₁ : Set R₁} {A₂ : Set R₂} :
    PartialOrder (DyadicPartialEmb R₁ R₂ A₁ A₂) where
  le p q := ∃ h : p.carrier ≤ q.carrier, ∀ x : p.carrier, q.hom ⟨x.val, h x.property⟩ = p.hom x
  le_refl p := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans p q r := fun ⟨hpq, hhom₁⟩ ⟨hqr, hhom₂⟩ ↦
    ⟨hpq.trans hqr, fun x ↦ (hhom₂ ⟨x.val, hpq x.property⟩).trans (hhom₁ x)⟩
  le_antisymm p q := by
    rintro ⟨hpq, hhom₁⟩ ⟨hqp, _⟩; have hcar : p.carrier = q.carrier := le_antisymm hpq hqp
    cases p; cases q; dsimp only at hcar hpq hhom₁; subst hcar; congr; ext x; exact (hhom₁ x).symm

/-- **Zorn Embedding Theorem**: any real closed, dyadic-closed subfield embedding from `R₁` into an
`(Order.succ #R₁)`-saturated model `R₂` of `dyadicRCFTheory` extends to a full first-order
embedding `R₁ ↪[(Language.ring.sum Language.order).sum L_P] R₂`. -/
theorem exists_orderedRingUnary_embedding_into_saturated {L_P : Language.{0, 0}}
    {predSym : L_P.Relations 1} (hLP : IsSingletonUnaryPred L_P predSym)
    {R₁ R₂ : Type} [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [CompatibleRing R₁] [Language.order.Structure R₁]
    [hOrd₁ : @Language.OrderedStructure (Language.ring.sum Language.order) R₁ _ _
      (@Language.sumStructure Language.ring Language.order R₁ _ _)]
    {S_P₁ : L_P.Structure R₁} [inst₁ : ((Language.ring.sum Language.order).sum L_P).Structure R₁]
    (hinst₁ : inst₁ = @Language.sumStructure (Language.ring.sum Language.order) L_P R₁
      (@Language.sumStructure Language.ring Language.order R₁ _ _) S_P₁)
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    [CompatibleRing R₂] [Language.order.Structure R₂]
    [hOrd₂ : @Language.OrderedStructure (Language.ring.sum Language.order) R₂ _ _
      (@Language.sumStructure Language.ring Language.order R₂ _ _)]
    {S_P₂ : L_P.Structure R₂} [inst₂ : ((Language.ring.sum Language.order).sum L_P).Structure R₂]
    (hinst₂ : inst₂ = @Language.sumStructure (Language.ring.sum Language.order) L_P R₂
      (@Language.sumStructure Language.ring Language.order R₂ _ _) S_P₂)
    (hA₁ : IsDyadicSubgroup R₁ {x : R₁ |
      @Structure.RelMap ((Language.ring.sum Language.order).sum L_P) R₁ inst₁ 1
        (Sum.inr predSym) ![x]})
    (hA₂ : IsDyadicSubgroup R₂ {x : R₂ |
      @Structure.RelMap ((Language.ring.sum Language.order).sum L_P) R₂ inst₂ 1
        (Sum.inr predSym) ![x]})
    (hsat : ((Language.ring.sum Language.order).sum L_P).IsLambdaSaturated R₂ (Order.succ #R₁))
    {E₀ : Subfield R₁} [hrc₀ : IsRealClosed E₀]
    (hE₀ : IsDyadicClosedSubfield R₁ {x : R₁ |
      @Structure.RelMap ((Language.ring.sum Language.order).sum L_P) R₁ inst₁ 1
        (Sum.inr predSym) ![x]} E₀)
    (ι₀ : E₀ →+* R₂) (hι₀ : StrictMono ι₀)
    (hmem₀ : ∀ c : E₀,
      @Structure.RelMap ((Language.ring.sum Language.order).sum L_P) R₁ inst₁ 1
        (Sum.inr predSym) ![(c : R₁)] →
      @Structure.RelMap ((Language.ring.sum Language.order).sum L_P) R₂ inst₂ 1
        (Sum.inr predSym) ![ι₀ c]) :
    ∃ g : R₁ ↪[(Language.ring.sum Language.order).sum L_P] R₂, ∀ e : E₀, g e.val = ι₀ e := by
  classical
  let A₁ := predSet L_P predSym R₁; let A₂ := predSet L_P predSym R₂
  let p₀ : DyadicPartialEmb R₁ R₂ A₁ A₂ := ⟨E₀, hrc₀, hE₀, ι₀, hι₀, hmem₀⟩
  let S_ext : Set (DyadicPartialEmb R₁ R₂ A₁ A₂) := {p | p₀ ≤ p}
  have hchain_ub : ∀ c ⊆ S_ext, IsChain (· ≤ ·) c → ∃ ub ∈ S_ext, ∀ p ∈ c, p ≤ ub := by
    intro c hcS hchain; rcases c.eq_empty_or_nonempty with rfl | ⟨p_base, hp_base⟩
    · exact ⟨p₀, show p₀ ≤ p₀ from le_rfl, fun _ h ↦ False.elim h⟩
    · have hpair : ∀ p ∈ c, ∀ q ∈ c, ∃ r ∈ c, p ≤ r ∧ q ≤ r := fun p hp q hq ↦
        (hchain.total hp hq).elim (fun hpq ↦ ⟨q, hq, hpq, le_rfl⟩) (fun hqp ↦ ⟨p, hp, le_rfl, hqp⟩)
      let E_sup : Subfield R₁ :=
        { carrier := {x : R₁ | ∃ p ∈ c, x ∈ p.carrier}
          mul_mem' := fun ⟨px, hpx, hx⟩ ⟨py, hpy, hy⟩ ↦
            let ⟨r, hrc, hxr, hyr⟩ := hpair px hpx py hpy
            ⟨r, hrc, r.carrier.mul_mem (hxr.1 hx) (hyr.1 hy)⟩
          one_mem' := ⟨p_base, hp_base, p_base.carrier.one_mem⟩
          add_mem' := fun ⟨px, hpx, hx⟩ ⟨py, hpy, hy⟩ ↦
            let ⟨r, hrc, hxr, hyr⟩ := hpair px hpx py hpy
            ⟨r, hrc, r.carrier.add_mem (hxr.1 hx) (hyr.1 hy)⟩
          zero_mem' := ⟨p_base, hp_base, p_base.carrier.zero_mem⟩
          neg_mem' := fun ⟨px, hpx, hx⟩ ↦ ⟨px, hpx, px.carrier.neg_mem hx⟩
          inv_mem' := fun _ ⟨px, hpx, hx⟩ ↦ ⟨px, hpx, px.carrier.inv_mem hx⟩ }
      have hpick : ∀ x : E_sup, ∃ p ∈ c, x.val ∈ p.carrier := fun x ↦ x.property
      let hom_fun (x : E_sup) : R₂ :=
        (Classical.choose (hpick x)).hom ⟨x.val, (Classical.choose_spec (hpick x)).2⟩
      have hhom_eq : ∀ (p : DyadicPartialEmb R₁ R₂ A₁ A₂) (hp : p ∈ c) (x : p.carrier),
          hom_fun ⟨x.val, ⟨p, hp, x.property⟩⟩ = p.hom x := fun p hp x ↦ by
        dsimp only [hom_fun]; set q := Classical.choose (hpick ⟨x.val, ⟨p, hp, x.property⟩⟩)
        obtain ⟨hqc, hxq⟩ := Classical.choose_spec (hpick ⟨x.val, ⟨p, hp, x.property⟩⟩)
        obtain ⟨r, _, hqr, hpr⟩ := hpair q hqc p hp
        exact (hqr.2 ⟨x.val, hxq⟩).symm.trans (hpr.2 x)
      let hom_sup : E_sup →+* R₂ :=
        { toFun := hom_fun, map_one' := (hhom_eq p_base hp_base 1).trans (map_one _),
          map_zero' := (hhom_eq p_base hp_base 0).trans (map_zero _),
          map_mul' := fun x y ↦ by
            obtain ⟨r, hrc, hxr, hyr⟩ := hpair _ x.property.choose_spec.1 _ y.property.choose_spec.1
            exact (hhom_eq r hrc ⟨x.val * y.val, r.carrier.mul_mem (hxr.1 x.property.choose_spec.2)
              (hyr.1 y.property.choose_spec.2)⟩).trans
                  ((map_mul r.hom ⟨x.val, hxr.1 x.property.choose_spec.2⟩
                ⟨y.val, hyr.1 y.property.choose_spec.2⟩).trans
                (congrArg₂ (· * ·) (hhom_eq r hrc _).symm (hhom_eq r hrc _).symm))
          map_add' := fun x y ↦ by
            obtain ⟨r, hrc, hxr, hyr⟩ := hpair _ x.property.choose_spec.1 _ y.property.choose_spec.1
            exact (hhom_eq r hrc ⟨x.val + y.val, r.carrier.add_mem (hxr.1 x.property.choose_spec.2)
              (hyr.1 y.property.choose_spec.2)⟩).trans
                  ((map_add r.hom ⟨x.val, hxr.1 x.property.choose_spec.2⟩
                ⟨y.val, hyr.1 y.property.choose_spec.2⟩).trans
                (congrArg₂ (· + ·) (hhom_eq r hrc _).symm (hhom_eq r hrc _).symm)) }
      have _ : IsStrictOrderedRing E_sup := E_sup.toSubring.toIsStrictOrderedRing
      have hfin_mem : ∀ (d : ℕ) (g : ℕ → E_sup), ∃ r ∈ c, ∀ i ≤ d, (g i).val ∈ r.carrier := by
        intro d g; induction d with
        | zero =>
          obtain ⟨r, hrc, h0⟩ := (g 0).property; exact ⟨r, hrc, fun i hi ↦ (Nat.le_zero.mp hi) ▸ h0⟩
        | succ d ih =>
          obtain ⟨r₁, hr₁c, hr₁⟩ := ih; obtain ⟨r₂, hr₂c, hr₂⟩ := (g (d + 1)).property
          obtain ⟨r, hrc, h₁r, h₂r⟩ := hpair r₁ hr₁c r₂ hr₂c
          exact ⟨r, hrc, fun i hi ↦ (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ h₂r.1 hr₂)
            (fun _ ↦ h₁r.1 (hr₁ i (by omega)))⟩
      have hrc_sup : IsRealClosed E_sup := by
        refine IsRealClosed.of_linearOrderedField (fun {x} hx ↦ ?_) (fun {f} hf_odd ↦ ?_)
        · obtain ⟨p, hpc, hxp⟩ := x.property; have _ := p.isRealClosed
          have _ : IsStrictOrderedRing p.carrier := p.carrier.toSubring.toIsStrictOrderedRing
          obtain ⟨s, hs⟩ := IsSquare.of_nonneg (show (0 : p.carrier) ≤ ⟨x.val, hxp⟩ from hx)
          exact ⟨⟨s.val, ⟨p, hpc, s.property⟩⟩, Subtype.ext (show x.val = s.val * s.val from
            congrArg Subtype.val hs)⟩
        · obtain ⟨r, hrc, hcoeffs⟩ := hfin_mem f.natDegree (fun i ↦ f.coeff i)
          have _ := r.isRealClosed
          have hsum_coeff : ∀ (n : ℕ) (g : ℕ → r.carrier) (k : ℕ),
              (∑ i ∈ Finset.range n, Polynomial.monomial i (g i)).coeff k =
                if k < n then g k else 0 := fun n g k ↦ by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_monomial]
              rcases lt_trichotomy k n with hlt | rfl | hgt
              · simp [hlt, hlt.trans (Nat.lt_succ_self n), hlt.ne']
              · simp
              · simp [not_lt.mpr hgt.le, not_lt.mpr (Nat.succ_le_of_lt hgt), hgt.ne]
          let c_r (i : ℕ) : r.carrier := ⟨(f.coeff i).val, if hi : i ≤ f.natDegree then hcoeffs i hi
            else (congrArg Subtype.val (show f.coeff i = 0 from
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))) ▸ r.carrier.zero_mem⟩
          let f_r : r.carrier[X] :=
            ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (c_r i)
          let ι_r : r.carrier →+* E_sup :=
            { toFun := fun x ↦ ⟨x.val, ⟨r, hrc, x.property⟩⟩, map_one' := rfl, map_zero' := rfl,
              map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
          have hmap_fr : f_r.map ι_r = f := by
            ext i; rw [Polynomial.coeff_map, hsum_coeff]
            by_cases hi : i < f.natDegree + 1
            · simp [hi, c_r, ι_r]
            · simp only [hi, ↓reduceIte, map_zero]
              rw [show f.coeff i = 0 from Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          have hdeg_fr : f_r.natDegree = f.natDegree := by
            have hd := Polynomial.natDegree_map_eq_of_injective ι_r.injective f_r
            exact (hmap_fr ▸ hd).symm
          obtain ⟨y_r, hy_r⟩ :=
            IsRealClosed.exists_isRoot_of_odd_natDegree (f := f_r) (hdeg_fr.symm ▸ hf_odd)
          refine ⟨ι_r y_r, ?_⟩
          rw [← hmap_fr, Polynomial.IsRoot.def, Polynomial.eval_map_apply, hy_r.eq_zero, map_zero]
      have hdyad_sup : IsDyadicClosedSubfield R₁ A₁ E_sup :=
        isDyadicClosedSubfield_iff.mpr fun _ ⟨p, hpc, hxp⟩ hx_pos ↦
          ⟨p, hpc, (isDyadicClosedSubfield_iff.mp p.dyadicClosed) hxp hx_pos⟩
      have hmono_sup : StrictMono hom_sup := fun x y hxy ↦ by
        obtain ⟨r, hrc, hxr, hyr⟩ := hpair _ x.property.choose_spec.1 _ y.property.choose_spec.1
        exact (hhom_eq r hrc ⟨x.val, hxr.1 x.property.choose_spec.2⟩).trans_lt
          ((r.strictMono hxy).trans_eq (hhom_eq r hrc ⟨y.val, hyr.1 y.property.choose_spec.2⟩).symm)
      have hmaps_sup : ∀ a : E_sup, (a : R₁) ∈ A₁ → hom_sup a ∈ A₂ := fun a ha ↦ by
        obtain ⟨p, hpc, hap⟩ := a.property
        have heq : hom_sup a = p.hom ⟨a.val, hap⟩ := hhom_eq p hpc ⟨a.val, hap⟩
        exact heq ▸ p.maps_dyadic ⟨a.val, hap⟩ ha
      let ub : DyadicPartialEmb R₁ R₂ A₁ A₂ :=
        ⟨E_sup, hrc_sup, hdyad_sup, hom_sup, hmono_sup, hmaps_sup⟩
      have hub_le : ∀ p ∈ c, p ≤ ub := fun p hpc ↦
        ⟨fun _ hx ↦ ⟨p, hpc, hx⟩, fun x ↦ hhom_eq p hpc x⟩
      exact ⟨ub, (hcS hp_base).trans (hub_le p_base hp_base), hub_le⟩
  obtain ⟨p_max, hp₀_max, hmax⟩ := zorn_le₀ S_ext hchain_ub
  have hA₁_sub : A₁ ⊆ (p_max.carrier : Set R₁) := fun a₁ ha₁ ↦ by
    by_contra ha₁_not; have _ := p_max.isRealClosed
    obtain ⟨a₂, hcut, hcongr⟩ := exists_dyadic_cut_and_congr_in_saturated predSym hinst₂ hA₁ hA₂
      hsat p_max.hom p_max.strictMono p_max.maps_dyadic ha₁ ha₁_not
    obtain ⟨E', hrc', ι', hle, ha₁_E', hclosed', hmono', hext', hmem'⟩ :=
      hA₁.extend_by_dyadic_element hA₂ p_max.dyadicClosed p_max.hom p_max.strictMono
        p_max.maps_dyadic hcut hcongr
    have hpq : p_max ≤ ⟨E', hrc', hclosed', ι', hmono', hmem'⟩ := ⟨hle, hext'⟩
    exact ha₁_not ((hmax (hp₀_max.trans hpq) hpq).1 ha₁_E')
  have htop : p_max.carrier = ⊤ := by
    rw [eq_top_iff]; intro x₁ _; by_contra hx₁_not; have _ := p_max.isRealClosed
    obtain ⟨x₂, hcut⟩ :=
      exists_field_cut_in_saturated hinst₂ hsat p_max.hom p_max.strictMono (x₁ := x₁)
    obtain ⟨E', hrc', ι', hle, hx₁_E', hclosed', hmono', hext', hmem'⟩ :=
      hA₁.extend_by_field_cut hA₁_sub p_max.hom p_max.strictMono p_max.maps_dyadic hx₁_not hcut
    have hpq : p_max ≤ ⟨E', hrc', hclosed', ι', hmono', hmem'⟩ := ⟨hle, hext'⟩
    exact hx₁_not ((hmax (hp₀_max.trans hpq) hpq).1 hx₁_E')
  let topInv : R₁ →+* p_max.carrier :=
    { toFun := fun x ↦ ⟨x, htop.symm ▸ Subfield.mem_top x⟩, map_one' := rfl,
      map_zero' := rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let f : R₁ →+* R₂ := p_max.hom.comp topInv
  have hf_mono : StrictMono f := p_max.strictMono.comp (fun _ _ h ↦ h)
  have hf_pred : ∀ x : R₁, f x ∈ A₂ ↔ x ∈ A₁ := fun x ↦
    hA₁.map_mem_iff_of_strictMono hA₂ p_max.dyadicClosed p_max.strictMono p_max.maps_dyadic
      (topInv x)
  exact ⟨mkUnaryRingEmbedding hLP hinst₁ hinst₂ f hf_mono hf_pred, fun e ↦ hp₀_max.2 e⟩

/-! ### 4. Model Completeness, Completeness, and Decidability -/

/-- **Model Completeness of `dyadicRCFTheory`**: every embedding between models of
`dyadicRCFTheory` is elementary. -/
theorem dyadicRCFTheory_isModelComplete {L_P : Language.{0, 0}} {predSym : L_P.Relations 1}
    (hLP : IsSingletonUnaryPred L_P predSym) :
    (dyadicRCFTheory L_P predSym).IsModelComplete := by
  rw [Theory.isModelComplete_iff_reflect_isExistential]
  intro M N f k ψ hψ a hreal_N
  obtain ⟨M_star, sM_star, elem, hsat⟩ :=
    (unaryRingLang L_P).exists_elementaryEmbedding_isLambdaSaturated.{0, 0, 0} M (Order.succ #N)
  have _ : M_star ⊨ dyadicRCFTheory L_P predSym :=
    (elem.theory_model_iff (dyadicRCFTheory L_P predSym)).mp M.is_model
  refine with_dyadic_model (L_P := L_P) (predSym := predSym) (M : Type) fun hinst_M hA_M ↦ ?_
  refine with_dyadic_model (L_P := L_P) (predSym := predSym) (N : Type) fun hinst_N hA_N ↦ ?_
  refine with_dyadic_model (L_P := L_P) (predSym := predSym) M_star fun hinst_S hA_S ↦ ?_
  obtain ⟨hf_ring, hfg_eq, hf_mono, hf_pred⟩ :=
    unpackUnaryEmbedding (predSym := predSym) hinst_M hinst_N f
  obtain ⟨helem_ring, helem_eq, helem_mono, helem_pred⟩ :=
    unpackUnaryEmbedding (predSym := predSym) hinst_M hinst_S elem.toEmbedding
  let E₀ : Subfield N := hf_ring.fieldRange
  let f_E₀ : M →+* E₀ :=
    { toFun := fun x ↦ ⟨hf_ring x, x, rfl⟩, map_one' := Subtype.ext hf_ring.map_one,
      map_zero' := Subtype.ext hf_ring.map_zero,
      map_mul' := fun x y ↦ Subtype.ext (hf_ring.map_mul x y),
      map_add' := fun x y ↦ Subtype.ext (hf_ring.map_add x y) }
  let e_M_E₀ : M ≃+* E₀ := RingEquiv.ofBijective f_E₀
    ⟨fun a b h ↦ hf_ring.injective (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have _ : IsRealClosed E₀ := e_M_E₀.isRealClosed
  have hE₀_closed : IsDyadicClosedSubfield N (predSet L_P predSym N) E₀ :=
    isDyadicClosedSubfield_iff.mpr fun y ⟨x, hy⟩ hy_pos ↦ by
      subst hy
      have hx_pos : (0 : M) < x := by
        by_contra hle; push Not at hle
        have := hf_mono.monotone hle; rw [map_zero] at this; linarith
      let aM : M := dyadicFloor M (predSet L_P predSym M) x
      have haM_mem : aM ∈ predSet L_P predSym M := hA_M.dyadicFloor_mem hx_pos
      have hfl_eq : dyadicFloor N (predSet L_P predSym N) (hf_ring x) = hf_ring aM :=
        (hA_N.dyadicFloor_eq_iff hy_pos).mpr
          ⟨by rw [hfg_eq]; exact (hf_pred aM).mpr haM_mem,
           hf_mono.monotone (hA_M.dyadicFloor_le hx_pos),
           by simpa [map_mul, map_ofNat] using hf_mono (hA_M.lt_two_mul_dyadicFloor hx_pos)⟩
      exact hfl_eq ▸ ⟨aM, rfl⟩
  let ι₀ : E₀ →+* M_star := helem_ring.comp e_M_E₀.symm.toRingHom
  have hι₀_mono : StrictMono ι₀ := fun u v huv ↦ by
    refine helem_mono ?_
    by_contra hge; push Not at hge
    have h1 : (e_M_E₀ (e_M_E₀.symm v)).val ≤ (e_M_E₀ (e_M_E₀.symm u)).val := hf_mono.monotone hge
    rw [e_M_E₀.apply_symm_apply, e_M_E₀.apply_symm_apply] at h1
    exact not_le_of_gt huv h1
  have hmem₀ : ∀ c : E₀, (c : N) ∈ predSet L_P predSym N → ι₀ c ∈ predSet L_P predSym M_star := by
    intro c hc
    have hfx : f (e_M_E₀.symm c) = (c : N) := by
      rw [← hfg_eq]; exact congrArg Subtype.val (e_M_E₀.apply_symm_apply c)
    change helem_ring (e_M_E₀.symm c) ∈ predSet L_P predSym M_star
    rw [helem_eq]
    exact (helem_pred _).mpr ((hf_pred _).mp (hfx.symm ▸ hc))
  obtain ⟨g, hg_ext⟩ :=
    exists_orderedRingUnary_embedding_into_saturated hLP hinst_N hinst_S hA_N hA_S hsat
      hE₀_closed ι₀ hι₀_mono hmem₀
  have hgf : (g : N → M_star) ∘ (f : M → N) = (elem : M → M_star) := funext fun x ↦ by
    have h1 := hg_ext (e_M_E₀ x)
    have hsymm : e_M_E₀.symm (e_M_E₀ x) = x := e_M_E₀.symm_apply_apply x
    have h2 : (e_M_E₀ x).val = f x := hfg_eq x
    rw [h2] at h1; simpa [ι₀, hsymm, helem_eq] using h1
  have hreal_S : Formula.Realize ψ (elem ∘ a) := by
    have h1 : BoundedFormula.Realize ψ (g ∘ f ∘ a) (g ∘ default) := hψ.realize_embedding g hreal_N
    have hdef : (g ∘ (default : Fin 0 → N)) = default := Subsingleton.elim _ _
    rw [hdef, show (g : N → M_star) ∘ f ∘ a = elem ∘ a from congrArg (· ∘ a) hgf] at h1
    exact h1
  exact (elem.map_formula ψ a).mp hreal_S

/-- **Completeness of `dyadicRCFTheory`**: any two models of `dyadicRCFTheory` are elementarily
equivalent via their isomorphic real algebraic prime submodels `algebraicClosure ℚ M`. -/
theorem dyadicRCFTheory_isComplete {L_P : Language.{0, 0}} {predSym : L_P.Relations 1}
    (hLP : IsSingletonUnaryPred L_P predSym) :
    (dyadicRCFTheory L_P predSym).IsComplete := by
  have hsat : (dyadicRCFTheory L_P predSym).IsSatisfiable := by
    let _ := compatibleRingOfRing ℝ; let _ := Language.orderStructure ℝ
    let S_P : L_P.Structure ℝ :=
      { funMap := fun {n} fn _ ↦ (hLP.isEmpty_functions n).elim fn
        RelMap := fun {n} _ x ↦ if hn : n = 1 then ∃ z : ℤ, x (hn ▸ 0) = (2 : ℝ) ^ z else False }
    let inst := @Language.sumStructure oringLang L_P ℝ
      (@Language.sumStructure Language.ring Language.order ℝ _ _) S_P
    let _ : ((Language.ring.sum Language.order).sum L_P).Structure ℝ := inst
    have _ : ℝ ⊨ dyadicRCFTheory L_P predSym :=
      real_models_dyadicRCFTheory predSym S_P fun _ ↦ Iff.rfl
    exact Theory.Model.isSatisfiable ℝ
  have hMC := dyadicRCFTheory_isModelComplete hLP
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine ⟨hsat, fun M₁ M₂ ↦ ?_⟩
  refine with_dyadic_model (L_P := L_P) (predSym := predSym) (M₁ : Type) fun hinst₁ hA₁ ↦ ?_
  refine with_dyadic_model (L_P := L_P) (predSym := predSym) (M₂ : Type) fun hinst₂ hA₂ ↦ ?_
  let E₁ := algebraicClosure ℚ (M₁ : Type); let E₂ := algebraicClosure ℚ (M₂ : Type)
  have _ : IsStrictOrderedRing E₁ := E₁.toSubalgebra.toIsStrictOrderedRing
  have _ : IsStrictOrderedRing E₂ := E₂.toSubalgebra.toIsStrictOrderedRing
  let _ : CompatibleRing E₁ := compatibleRingOfRing E₁
  let _ : CompatibleRing E₂ := compatibleRingOfRing E₂
  let _ : Language.order.Structure E₁ := Language.orderStructure E₁
  let _ : Language.order.Structure E₂ := Language.orderStructure E₂
  let S_P_E₁ : L_P.Structure E₁ :=
    { funMap := fun {n} fn _ ↦ (hLP.isEmpty_functions n).elim fn
      RelMap := fun {n} r x ↦
        match hLP.eq_predSym r with | ⟨hn, _⟩ => (x (hn ▸ 0)).val ∈ predSet L_P predSym M₁ }
  let S_P_E₂ : L_P.Structure E₂ :=
    { funMap := fun {n} fn _ ↦ (hLP.isEmpty_functions n).elim fn
      RelMap := fun {n} r x ↦
        match hLP.eq_predSym r with | ⟨hn, _⟩ => (x (hn ▸ 0)).val ∈ predSet L_P predSym M₂ }
  let inst_E₁ := @Language.sumStructure oringLang L_P E₁
    (@Language.sumStructure Language.ring Language.order E₁ _ _) S_P_E₁
  let inst_E₂ := @Language.sumStructure oringLang L_P E₂
    (@Language.sumStructure Language.ring Language.order E₂ _ _) S_P_E₂
  let _ : ((Language.ring.sum Language.order).sum L_P).Structure E₁ := inst_E₁
  let _ : ((Language.ring.sum Language.order).sum L_P).Structure E₂ := inst_E₂
  have hpred_E₁ : predSet L_P predSym E₁ = (Subtype.val ⁻¹' predSet L_P predSym M₁) := by
    ext x; obtain ⟨h1, _⟩ := hLP.eq_predSym predSym; cases h1; rfl
  have hpred_E₂ : predSet L_P predSym E₂ = (Subtype.val ⁻¹' predSet L_P predSym M₂) := by
    ext x; obtain ⟨h1, _⟩ := hLP.eq_predSym predSym; cases h1; rfl
  have hset_E₁ : {x : E₁ | @Structure.RelMap L_P E₁ S_P_E₁ 1 predSym ![x]} =
      Subtype.val ⁻¹' predSet L_P predSym M₁ := by
    ext x; exact Set.ext_iff.mp hpred_E₁ x
  have hset_E₂ : {x : E₂ | @Structure.RelMap L_P E₂ S_P_E₂ 1 predSym ![x]} =
      Subtype.val ⁻¹' predSet L_P predSym M₂ := by
    ext x; exact Set.ext_iff.mp hpred_E₂ x
  have _ : E₁ ⊨ dyadicRCFTheory L_P predSym := (dyadicRCFTheory_iff_models predSym E₁ S_P_E₁).mpr
    ⟨inferInstance, hset_E₁.symm ▸ hA₁.isDyadicSubgroup_algebraicClosure_rat⟩
  have _ : E₂ ⊨ dyadicRCFTheory L_P predSym := (dyadicRCFTheory_iff_models predSym E₂ S_P_E₂).mpr
    ⟨inferInstance, hset_E₂.symm ▸ hA₂.isDyadicSubgroup_algebraicClosure_rat⟩
  let emb₁ : E₁ ↪[unaryRingLang L_P] M₁ := mkUnaryRingEmbedding hLP rfl hinst₁ (algebraMap E₁ M₁)
    (fun _ _ h ↦ h) (fun x ↦ by rw [hpred_E₁]; rfl)
  let emb₂ : E₂ ↪[unaryRingLang L_P] M₂ := mkUnaryRingEmbedding hLP rfl hinst₂ (algebraMap E₂ M₂)
    (fun _ _ h ↦ h) (fun x ↦ by rw [hpred_E₂]; rfl)
  let elem₁ := hMC.elementaryEmbeddingOfEmbedding emb₁
  let elem₂ := hMC.elementaryEmbeddingOfEmbedding emb₂
  let e_ord : E₁ ≃+*o E₂ := IsRealClosure.orderRingIso ℚ E₁ E₂
  have hmap2 : ∀ z : ℤ, e_ord ((2 : E₁) ^ z) = (2 : E₂) ^ z := fun z ↦ by
    change e_ord.toRingEquiv.toRingHom ((2 : E₁) ^ z) = (2 : E₂) ^ z; rw [map_zpow₀, map_ofNat]
  have he_pred : ∀ x : E₁, e_ord x ∈ predSet L_P predSym E₂ ↔ x ∈ predSet L_P predSym E₁ := by
    intro x
    rw [hpred_E₁, hpred_E₂, hA₁.preimage_algebraicClosure_rat, hA₂.preimage_algebraicClosure_rat]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, e_ord.injective (hz.trans (hmap2 z).symm)⟩,
      fun ⟨z, hxz⟩ ↦ ⟨z, hxz ▸ hmap2 z⟩⟩
  let emb_iso := mkUnaryRingEmbedding hLP (inst₁ := inst_E₁) (inst₂ := inst_E₂) rfl rfl
    e_ord.toRingEquiv.toRingHom e_ord.toOrderIso.strictMono he_pred
  let e_iso : E₁ ≃[unaryRingLang L_P] E₂ :=
    ⟨e_ord.toEquiv, emb_iso.map_fun', emb_iso.map_rel'⟩
  exact elem₁.elementarilyEquivalent.symm.trans
    (e_iso.toElementaryEmbedding.elementarilyEquivalent.trans elem₂.elementarilyEquivalent)

/-! ### 5. Recursive Enumerability and Decidability via Post's Theorem -/

private noncomputable def mapOringFuncCode (L_P : Language.{0, 0}) [ComputableLanguage L_P] :
    ℕ → ℕ → ℕ
  | 0, c =>
    if c = ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.zeroFunc) then
      ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.zeroFunc))
    else
      ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.oneFunc))
  | 1, _ =>
    ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.negFunc))
  | 2, c =>
    if c = ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.addFunc) then
      ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.addFunc))
    else
      ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.mulFunc))
  | _, _ => 0

private lemma primrec₂_mapOringFuncCode (L_P : Language.{0, 0}) [ComputableLanguage L_P] :
    Primrec₂ (mapOringFuncCode L_P) := by
  have b0 : Primrec fun p : ℕ × ℕ ↦
      if p.2 = ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.zeroFunc) then
        ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.zeroFunc))
      else
        ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.oneFunc)) :=
    Primrec.ite
      ((Primrec.eq (α := ℕ)).comp Primrec.snd
        (Primrec.const (ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.zeroFunc))))
      (Primrec.const _) (Primrec.const _)
  have b1 : Primrec fun _ : ℕ × ℕ ↦
      ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.negFunc)) :=
    Primrec.const _
  have b2 : Primrec fun p : ℕ × ℕ ↦
      if p.2 = ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.addFunc) then
        ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.addFunc))
      else
        ComputableLanguage.encodeFunc (L := unaryRingLang L_P) (Sum.inl (Sum.inl Ring.mulFunc)) :=
    Primrec.ite
      ((Primrec.eq (α := ℕ)).comp Primrec.snd
        (Primrec.const (ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.addFunc))))
      (Primrec.const _) (Primrec.const _)
  refine (Primrec.ite ((Primrec.eq (α := ℕ)).comp Primrec.fst (Primrec.const 0)) b0
    (Primrec.ite ((Primrec.eq (α := ℕ)).comp Primrec.fst (Primrec.const 1)) b1
      (Primrec.ite ((Primrec.eq (α := ℕ)).comp Primrec.fst (Primrec.const 2)) b2
        (Primrec.const 0)))).of_eq fun ⟨n, c⟩ ↦ ?_
  rcases n with _ | _ | _ | _ <;> simp [mapOringFuncCode]

private lemma mapOringFuncCode_encodeFunc (L_P : Language.{0, 0}) [ComputableLanguage L_P]
    {n : ℕ} (fn : oringLang.Functions n) :
    mapOringFuncCode L_P n (ComputableLanguage.encodeFunc fn) =
      ComputableLanguage.encodeFunc
        ((LHom.sumInl : oringLang →ᴸ unaryRingLang L_P).onFunction fn) := by
  rcases fn with fn | fn
  · cases fn with
    | zero => simp [mapOringFuncCode]; rfl
    | one =>
      have hne : ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.oneFunc) ≠
          ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.zeroFunc) := fun h ↦ by
        have hinj := ComputableLanguage.encodeFunc_injective h; cases hinj
      simp [mapOringFuncCode, hne]; rfl
    | neg => rfl
    | add => simp [mapOringFuncCode]; rfl
    | mul =>
      have hne : ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.mulFunc) ≠
          ComputableLanguage.encodeFunc (L := oringLang) (Sum.inl Ring.addFunc) := fun h ↦ by
        have hinj := ComputableLanguage.encodeFunc_injective h; cases hinj
      simp [mapOringFuncCode, hne]; rfl
  · exact isEmptyElim fn

private noncomputable def mapOringRelCode (L_P : Language.{0, 0}) [ComputableLanguage L_P] : ℕ :=
  ComputableLanguage.encodeRel (L := unaryRingLang L_P) (Sum.inl (Sum.inr Language.orderRel.le))

private lemma mapOringRelCode_encodeRel (L_P : Language.{0, 0}) [ComputableLanguage L_P]
    {n : ℕ} (r : oringLang.Relations n) :
    mapOringRelCode L_P =
      ComputableLanguage.encodeRel
        ((LHom.sumInl : oringLang →ᴸ unaryRingLang L_P).onRelation r) := by
  rcases r with r | r
  · exact isEmptyElim r
  · cases r; rfl

private noncomputable def sumInlTermCode (L_P : Language.{0, 0}) [ComputableLanguage L_P]
    (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 =>
    let n := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    funcCode n (mapOringFuncCode L_P n f)
      (Encodable.encode (l.map fun x ↦ if _ : x < c then sumInlTermCode L_P x else 0))
  | _ => c
termination_by c

private lemma primrec_sumInlTermCode (L_P : Language.{0, 0}) [ComputableLanguage L_P] :
    Primrec (sumInlTermCode L_P) := by
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap : Primrec fun hist : List ℕ ↦
      (Denumerable.ofNat (List ℕ) hist.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ hist.getD x 0 :=
    Primrec.list_map hl ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd).to₂
  have hfunc := primrec_funcCode.comp
    ((hn.pair ((primrec₂_mapOringFuncCode L_P).comp hn hf)).pair (Primrec.encode.comp hmap))
  have hstep : Primrec fun hist : List ℕ ↦
      some (if hist.length.unpair.1 = 1 then
        funcCode hist.length.unpair.2.unpair.1
          (mapOringFuncCode L_P hist.length.unpair.2.unpair.1
            hist.length.unpair.2.unpair.2.unpair.1)
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map fun x ↦ hist.getD x 0))
      else hist.length) :=
    Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfunc hlen)
  refine (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ sumInlTermCode L_P c)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ ?_).comp (Primrec.const PUnit.unit) Primrec.id
  conv_rhs => rw [sumInlTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [↓reduceIte]; congr 2; apply List.map_congr_left; intro x _
    by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]
  · simp

private noncomputable def sumInlFormulaCode (L_P : Language.{0, 0}) [ComputableLanguage L_P]
    (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (sumInlTermCode L_P body.unpair.1) (sumInlTermCode L_P body.unpair.2)
  | 2 =>
    let n := body.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    relCode n (mapOringRelCode L_P) (Encodable.encode (l.map (sumInlTermCode L_P)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then sumInlFormulaCode L_P body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then sumInlFormulaCode L_P body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then sumInlFormulaCode L_P body else 0)
  | _ => c
termination_by c

private lemma primrec_sumInlFormulaCode (L_P : Language.{0, 0}) [ComputableLanguage L_P] :
    Primrec (sumInlFormulaCode L_P) := by
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heqB := primrec₂_equalCode.comp ((primrec_sumInlTermCode L_P).comp hb1)
    ((primrec_sumInlTermCode L_P).comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hrelB := primrec_relCode.comp
    ((hb1.pair (Primrec.const (mapOringRelCode L_P))).pair
      (Primrec.encode.comp
        (Primrec.list_map hl ((primrec_sumInlTermCode L_P).comp Primrec.snd).to₂)))
  have himpB := primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp Primrec.id hb1)
    ((Primrec.list_getD 0).comp Primrec.id hb2)
  have hallB := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.id hbody)
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hlen
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heqB
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelB
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpB
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallB hlen)))))
  refine (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ sumInlFormulaCode L_P c)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ ?_).comp (Primrec.const PUnit.unit) Primrec.id
  conv_rhs => rw [sumInlFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> try solve | simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hlt1 : c.unpair.2.unpair.1 < c <;> by_cases hlt2 : c.unpair.2.unpair.2 < c <;>
      simp [hlt1, hlt2, List.getD_eq_getElem?_getD]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hlt : c.unpair.2 < c <;> simp [hlt, List.getD_eq_getElem?_getD]

private lemma sumInlTermCode_encodeTerm (L_P : Language.{0, 0}) [ComputableLanguage L_P] {k : ℕ}
    (t : oringLang.Term (Empty ⊕ Fin k)) : sumInlTermCode L_P (encodeTerm t) =
      encodeTerm ((LHom.sumInl : oringLang →ᴸ unaryRingLang L_P).onTerm t) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [sumInlTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]; rfl
  | func fn ts ih =>
    rw [sumInlTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]; dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, LHom.onTerm, encodeTerm_func,
      List.map_ofFn, mapOringFuncCode_encodeFunc L_P fn]
    congr 2; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func fn ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

private lemma sumInlFormulaCode_encodeBoundedFormula (L_P : Language.{0, 0})
    [ComputableLanguage L_P] {k : ℕ} (ψ : oringLang.BoundedFormula Empty k) :
    sumInlFormulaCode L_P (encodeBoundedFormula ψ) =
      encodeBoundedFormula ((LHom.sumInl : oringLang →ᴸ unaryRingLang L_P).onBoundedFormula ψ) := by
  induction ψ with
  | falsum =>
    rw [sumInlFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | equal t₁ t₂ =>
    rw [sumInlFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]; dsimp only
    rw [Nat.unpair_pair, sumInlTermCode_encodeTerm L_P, sumInlTermCode_encodeTerm L_P]; rfl
  | rel R ts =>
    rw [sumInlFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]; dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, LHom.onBoundedFormula,
      List.map_ofFn, mapOringRelCode_encodeRel L_P R]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ sumInlTermCode_encodeTerm L_P (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [sumInlFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]; dsimp only
    rw [Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂; simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all φ ih =>
    rw [sumInlFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]; dsimp only
    have hlt := lt_allCode (encodeBoundedFormula φ)
    simp only [allCode_def] at hlt; simp only [hlt, ↓reduceDIte, ih]; rfl

/-- **Decidability of `dyadicRCFTheory`**: over any computable singleton unary-predicate language
`L_P`, `dyadicRCFTheory L_P predSym` is decidable. -/
theorem dyadicRCFTheory_isDecidable {L_P : Language.{0, 0}} [ComputableLanguage L_P]
    {predSym : L_P.Relations 1} (hLP : IsSingletonUnaryPred L_P predSym) :
    (dyadicRCFTheory L_P predSym).IsDecidable := by
  let T_rcfCons : oringLang.Theory := {σ : oringLang.Sentence | Theory.RCF ⊨ᵇ σ}
  let φInl : oringLang →ᴸ unaryRingLang L_P := LHom.sumInl
  let T_eff : (unaryRingLang L_P).Theory :=
    φInl.onTheory T_rcfCons ∪ dyadicGroupAxiomSentences L_P predSym
  have hmodels_rcfCons : ∀ M : Type, [oringLang.Structure M] →
      (M ⊨ T_rcfCons ↔ M ⊨ Theory.RCF) := fun M _ ↦ by
    refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
    · rw [Theory.model_iff] at hM ⊢; exact fun σ hσ ↦ hM σ (Theory.models_sentence_of_mem hσ)
    · rw [Theory.model_iff]; intro σ hσ
      by_cases hne : Nonempty M
      · exact hσ.realize_sentence M
      · rw [not_nonempty_iff] at hne
        let _ : Language.ring.Structure M := ringStructureOfOrderedRingStructure M
        have _ := modelField_of_model_orderedField M
        let _ : Field M := FirstOrder.Field.fieldOfModelField M
        exact False.elim (hne.false (0 : M))
  have hequiv : ∀ σ : (unaryRingLang L_P).Sentence,
      T_eff ⊨ᵇ σ ↔ dyadicRCFTheory L_P predSym ⊨ᵇ σ := fun σ ↦ by
    rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
    have hmod_iff : ∀ M : Type, [((Language.ring.sum Language.order).sum L_P).Structure M] →
        (M ⊨ T_eff ↔ M ⊨ dyadicRCFTheory L_P predSym) := fun M _ ↦ by
      rw [dyadicRCFTheory, Theory.model_union_iff, Theory.model_union_iff]
      refine and_congr_left fun _ ↦ ?_
      let _ : oringLang.Structure M := reductOR L_P M
      have _ : φInl.IsExpansionOn M := LHom.isExpansionOn_reduct φInl M
      rw [LHom.onTheory_model, LHom.onTheory_model]; exact hmodels_rcfCons M
    exact ⟨fun h M ↦
        have _ : M ⊨ T_eff := (hmod_iff M).mpr M.is_model
        h (Theory.ModelType.of T_eff M),
      fun h M ↦
        have _ : M ⊨ dyadicRCFTheory L_P predSym := (hmod_iff M).mp M.is_model
        h (Theory.ModelType.of (dyadicRCFTheory L_P predSym) M)⟩
  have hre_inl : (φInl.onTheory T_rcfCons).IsRE := by
    have hdec_rcf : ComputablePred Theory.RCF.consequenceCodes := isDecidable_rcfTheory
    have hpair : ComputablePred fun p : ℕ × ℕ ↦
        Theory.RCF.consequenceCodes p.2 ∧ sumInlFormulaCode L_P p.2 = p.1 := by
      classical
      exact Computable.computablePred
        (p := fun p : ℕ × ℕ ↦ Theory.RCF.consequenceCodes p.2 ∧ sumInlFormulaCode L_P p.2 = p.1)
        ((Primrec.and.to_comp.comp (hdec_rcf.decide.comp Computable.snd)
          ((Primrec.eq (α := ℕ)).decide.to_comp.comp
            ((primrec_sumInlFormulaCode L_P).to_comp.comp Computable.snd)
            Computable.fst)).of_eq fun _ ↦ (Bool.decide_and _ _).symm)
    refine (ComputablePred.rePred_exists
      (p := fun c c₀ ↦ Theory.RCF.consequenceCodes c₀ ∧ sumInlFormulaCode L_P c₀ = c) hpair).of_eq
      fun c ↦ ?_
    rw [theoryCodes_iff]; constructor
    · rintro ⟨c₀, ⟨σ, hσ, hcode⟩, heq⟩; subst hcode
      exact ⟨φInl.onSentence σ, ⟨σ, hσ, rfl⟩,
        (sumInlFormulaCode_encodeBoundedFormula L_P σ).symm.trans heq⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, hcode⟩; subst hcode
      exact ⟨encodeSentence σ, ⟨σ, hσ, rfl⟩, sumInlFormulaCode_encodeBoundedFormula L_P σ⟩
  have hfin_dyad : (dyadicGroupAxiomSentences L_P predSym).Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
      (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))))
  have hre_eff : T_eff.IsRE := hre_inl.union (Theory.IsRE.of_finite hfin_dyad)
  have hcomp_eff : T_eff.IsComplete :=
    (Theory.isComplete_congr hequiv).mpr (dyadicRCFTheory_isComplete hLP)
  exact (Theory.isDecidable_congr hequiv).mp
    (Theory.isDecidable_of_isComplete_of_isRE hcomp_eff hre_eff)

/-- **Van den Dries's Decidability Theorem**: the complete first-order theory of
`(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)` over any computable singleton unary-predicate signature `L_P` is
decidable. -/
theorem completeTheory_real_pow2_isDecidable (L_P : Language.{0, 0}) [ComputableLanguage L_P]
    (predSym : L_P.Relations 1) (hLP : IsSingletonUnaryPred L_P predSym) (S_P : L_P.Structure ℝ)
    (hSP : ∀ x : Fin 1 → ℝ, @Structure.RelMap L_P ℝ S_P 1 predSym x ↔ ∃ z : ℤ, x 0 = (2 : ℝ) ^ z) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let inst := @Language.sumStructure (Language.ring.sum Language.order) L_P ℝ
      (@Language.sumStructure Language.ring Language.order ℝ _ _) S_P
    (@Language.completeTheory ((Language.ring.sum Language.order).sum L_P) ℝ inst).IsDecidable := by
  let _ := compatibleRingOfRing ℝ; let _ := Language.orderStructure ℝ
  let inst := @Language.sumStructure oringLang L_P ℝ
    (@Language.sumStructure Language.ring Language.order ℝ _ _) S_P
  let _ : (unaryRingLang L_P).Structure ℝ := inst
  have _ : ℝ ⊨ dyadicRCFTheory L_P predSym := real_models_dyadicRCFTheory predSym S_P hSP
  have hcomp := dyadicRCFTheory_isComplete hLP
  refine (Theory.isDecidable_congr fun σ ↦ ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩).mpr
    (dyadicRCFTheory_isDecidable hLP)
  · by_contra hnot
    exact (Sentence.realize_not ℝ).mp
      (((hcomp.models_not_iff σ).mpr hnot).realize_sentence ℝ) (hmod.realize_sentence ℝ)
  · exact Theory.models_sentence_of_mem (Language.mem_completeTheory.mpr (hmod.realize_sentence ℝ))

end PaperLib.ModelTheory.OMinimality
