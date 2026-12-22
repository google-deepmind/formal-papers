module

public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import PaperLib.ModelTheory.OMinimality.DyadicModelCompleteness
import PaperLib.NumberTheory.Diophantine.DPRM
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.ModelTheory.Order

/-!
# Unary Expansions of Real Ordered Fields: Powers of Two vs. Arithmetic Subsets

Formalizes computable first-order syntax, model-theoretic semantics, subgroup/order structure, and
the decidability dichotomy for expansions `(ℝ, 0, 1, +, -, ·, ≤, S)` of the real ordered field by a
distinguished unary predicate `S ⊆ ℝ`:

1. **Computable unary ordered-ring signature (`Language.unaryPred`, `Language.orderedRingUnary`)**:
   equips the expansion of `Language.ring.sum Language.order` by a single unary relation symbol with
   a canonical `ComputableLanguage` instance, canonical `unaryExpansionStructure R S`, and primitive
   recursive Gödel-code constructors for ring terms and atomic formulas.
2. **Multiplicative and Archimedean structure of `2^ℤ` (`realPow2Set`)**: proves under standard Lean
   axioms that `realPow2Set = {x : ℝ | ∃ z : ℤ, x = 2^z}` is a strictly positive multiplicative
   subgroup accumulating at `0` and unbounded above, characterizes `1` via `x ∈ 2^ℤ ∧ x * x = x`,
   and separates `2^ℤ` from `ℤ` via `3 ∉ realPow2Set`.
3. **Van den Dries's decidability theorem (`vanDenDries_completeTheory_real_pow2_isDecidable`)**:
   proves under standard Lean axioms (van den Dries 1985) that the complete
   first-order theory of `(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)` is decidable, together with recursive
   enumerability and non-undecidability corollaries.
4. **Sharpness: undecidability of `(ℝ, ..., ℤ)` and `(ℝ, ..., {1/n : n ≥ 1})`**: proves under
   standard Lean axioms a general undecidability transfer for any unary expansion of `ℝ` in which
   `ℕ ⊆ ℝ` is definable with primitive-recursive guard codes, and deduces undecidability of both
   `Th(ℝ, 0, 1, +, -, ·, ≤, ℤ)` and `Th(ℝ, 0, 1, +, -, ·, ≤, {1/n : n ∈ ℕ, 1 ≤ n})` from Hilbert's
   Tenth Problem (`QFArithTerm.not_computablePred_exists_eval_eq`).

## Main declarations

- `FirstOrder.unaryPredRel`, `FirstOrder.Language.unaryPred`,
  `FirstOrder.Language.instComputableLanguageUnaryPred`,
  `FirstOrder.Language.orderedRingUnary`,
  `FirstOrder.Language.instComputableLanguageOrderedRingUnary`: computable unary ordered-ring
  first-order signature.
- `FirstOrder.OrderedRing.unaryPredStructure`, `FirstOrder.OrderedRing.orderedRingStructure`,
  `FirstOrder.OrderedRing.unaryExpansionStructure`, `FirstOrder.OrderedRing.completeTheoryWithPred`,
  `FirstOrder.OrderedRing.completeTheoryWithPred_isSatisfiable`: canonical structure,
  satisfiability, and complete theory of `(R, 0, 1, +, -, ·, ≤, S)`.
- `FirstOrder.OrderedRing.zeroTerm`, `FirstOrder.OrderedRing.oneTerm`,
  `FirstOrder.OrderedRing.negTerm`, `FirstOrder.OrderedRing.addTerm`,
  `FirstOrder.OrderedRing.mulTerm`, `FirstOrder.OrderedRing.subTerm`,
  `FirstOrder.OrderedRing.leFormula`, `FirstOrder.OrderedRing.predFormula`: syntax builders,
  realization simp lemmas, and primitive-recursive Gödel-code constructors.
- `FirstOrder.OrderedRing.realPow2Set`, `FirstOrder.OrderedRing.realIntSet`,
  `FirstOrder.OrderedRing.realPosNatRecipSet`: canonical unary subsets `2^ℤ`, `ℤ`, and
  `{1/n : n ≥ 1}` of `ℝ`, with algebraic, Archimedean, and separation lemmas
  (`zpow_mem_realPow2Set`, `realPow2Set_ne_realIntSet`, `realPow2Set_ne_realPosNatRecipSet`)
  under standard Lean axioms.
- `FirstOrder.OrderedRing.vanDenDries_completeTheory_real_pow2_isDecidable`: van den Dries's (1985)
  decidability theorem for `Th(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)`, with
  `completeTheoryWithPred_real_pow2_isRE` and `not_isUndecidable_completeTheoryWithPred_real_pow2`.
- `FirstOrder.OrderedRing.completeTheoryWithPred_real_isUndecidable_of_definable_nat`,
  `FirstOrder.OrderedRing.completeTheoryWithPred_real_int_isUndecidable`,
  `FirstOrder.OrderedRing.completeTheoryWithPred_real_posNatRecip_isUndecidable`: sharpness and
  undecidability theorems under standard Lean axioms.

## References

- Lou van den Dries, "The field of reals with a predicate for the powers of two",
  *Manuscripta Mathematica* **54** (1985), 187–195 (DOI: 10.1007/BF01171706).
* Sewon Park, Franz Brauße, Pieter Collins, SunYoung Kim, Michal Konečný, et al., *Semantics,
  Specification Logic, and Hoare Logic of Exact Real Computation*, arXiv:1608.05787 (2016)
  (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder

/-! ### 1. Computable Signature of Ordered Rings with a Distinguished Unary Predicate -/

/-- Family of relation symbols consisting of a single unary predicate symbol `pred`. -/
inductive unaryPredRel : ℕ → Type
  /-- The distinguished unary predicate symbol `P(·)`. -/
  | pred : unaryPredRel 1
  deriving DecidableEq

namespace Language

/-- Purely relational first-order language consisting of a single unary predicate symbol. -/
@[expose] def unaryPred : Language.{0, 0} :=
  { Functions := fun _ ↦ Empty, Relations := unaryPredRel }

/-- Definitional equation unfolding `Language.unaryPred`. -/
theorem unaryPred_def :
    Language.unaryPred = { Functions := fun _ ↦ Empty, Relations := unaryPredRel } := rfl

/-- `Language.unaryPred` is a computable first-order language encoding `pred` at `(1, 0)`. -/
@[no_expose]
instance instComputableLanguageUnaryPred : ComputableLanguage Language.unaryPred where
  encodeFunc f := f.elim
  encodeFunc_injective {_} f := f.elim
  encodeRel {n} r :=
    match n, r with
    | 1, .pred => 0
  encodeRel_injective {_} r₁ r₂ _ := by
    cases r₁; cases r₂; rfl
  computablePred_funcRange :=
    (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ false = true)
      ((Computable.const false).of_eq fun _ ↦ by simp)).of_eq fun _ ↦ by
        simp only [Bool.false_eq_true, false_iff, not_exists]
        intro f; exact f.elim
  computablePred_relRange := by
    have hcheck : Primrec fun p : ℕ × ℕ ↦ decide (p.1 = 1) && decide (p.2 = 0) :=
      Primrec.and.comp (Primrec.eq.decide.comp Primrec.fst (Primrec.const 1))
        (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))
    refine (Computable.computablePred
      (p := fun p : ℕ × ℕ ↦ (decide (p.1 = 1) && decide (p.2 = 0)) = true)
      (hcheck.to_comp.of_eq fun _ ↦ by simp)).of_eq fun ⟨n, c⟩ ↦ ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨.pred, rfl⟩
    · rintro ⟨r, hr⟩
      cases r
      exact ⟨rfl, hr.symm⟩

/-- First-order language `(0, 1, -, +, ·, ≤, P)` of ordered rings expanded by a single unary
predicate symbol `P`. -/
@[expose] def orderedRingUnary : Language.{0, 0} :=
  (Language.ring.sum Language.order).sum Language.unaryPred

/-- Definitional equation unfolding `Language.orderedRingUnary`. -/
theorem orderedRingUnary_def :
    Language.orderedRingUnary = (Language.ring.sum Language.order).sum Language.unaryPred := rfl

/-- `Language.orderedRingUnary` is a computable first-order language. -/
instance instComputableLanguageOrderedRingUnary : ComputableLanguage Language.orderedRingUnary :=
  instComputableLanguageSum (Language.ring.sum Language.order) Language.unaryPred

end Language

/-! ### 2. Canonical Unary Ordered-Ring Structures, Syntax Builders, and Gödel Codes -/

namespace OrderedRing

open Language Structure BoundedFormula FirstOrder.Ring

/-- Canonical `Language.unaryPred`-structure on `R` interpreting `pred` as membership in `S`. -/
@[expose, instance_reducible]
def unaryPredStructure (R : Type*) (S : Set R) : Language.unaryPred.Structure R where
  funMap f _ := f.elim
  RelMap r x :=
    match r with
    | .pred => x 0 ∈ S

/-- Definitional unfolding of `RelMap` for `unaryPredStructure`. -/
@[simp]
theorem relMap_unaryPredStructure {R : Type*} (S : Set R) (x : Fin 1 → R) :
    @Structure.RelMap Language.unaryPred R (unaryPredStructure R S) 1 .pred x ↔ x 0 ∈ S :=
  Iff.rfl

/-- Canonical `(Language.ring.sum Language.order)`-structure on a ring `R` with `[LE R]`. -/
@[expose, instance_reducible]
def orderedRingStructure (R : Type*) [Ring R] [LE R] :
    (Language.ring.sum Language.order).Structure R :=
  let _ := compatibleRingOfRing R
  let _ := Language.orderStructure R
  Language.sumStructure Language.ring Language.order R

/-- Canonical `Language.orderedRingUnary`-structure on `(R, 0, 1, +, -, ·, ≤, S)`. -/
@[expose, instance_reducible]
def unaryExpansionStructure (R : Type*) [Ring R] [LE R] (S : Set R) :
    Language.orderedRingUnary.Structure R :=
  let _ := orderedRingStructure R
  let _ := unaryPredStructure R S
  Language.sumStructure (Language.ring.sum Language.order) Language.unaryPred R

/-- Complete first-order theory `Th(R, 0, 1, +, -, ·, ≤, S)` in `Language.orderedRingUnary`. -/
@[expose] def completeTheoryWithPred (R : Type*) [Ring R] [LE R] (S : Set R) :
    Language.orderedRingUnary.Theory :=
  @Language.completeTheory Language.orderedRingUnary R (unaryExpansionStructure R S)

/-- Definitional equation unfolding `completeTheoryWithPred`. -/
theorem completeTheoryWithPred_def (R : Type*) [Ring R] [LE R] (S : Set R) :
    completeTheoryWithPred R S =
      @Language.completeTheory Language.orderedRingUnary R (unaryExpansionStructure R S) := rfl

/-- Membership in `completeTheoryWithPred R S` holds iff `(R, ..., S) ⊨ σ`. -/
@[simp]
theorem mem_completeTheoryWithPred_iff {R : Type*} [Ring R] [LE R] (S : Set R)
    (σ : Language.orderedRingUnary.Sentence) :
    σ ∈ completeTheoryWithPred R S ↔
      @Sentence.Realize Language.orderedRingUnary R (unaryExpansionStructure R S) σ :=
  Iff.rfl

/-- `completeTheoryWithPred R S` is deductively closed. -/
theorem completeTheoryWithPred_isDeductivelyClosed (R : Type*) [Ring R] [LE R] (S : Set R) :
    (completeTheoryWithPred R S).IsDeductivelyClosed :=
  let _ := unaryExpansionStructure R S
  Theory.completeTheory_isDeductivelyClosed R

/-- For any nonempty ordered ring `(R, ≤)` and `S : Set R`, `completeTheoryWithPred R S` is
satisfiable. -/
theorem completeTheoryWithPred_isSatisfiable (R : Type*) [Ring R] [LE R] [Nonempty R]
    (S : Set R) : (completeTheoryWithPred R S).IsSatisfiable :=
  let _ : Language.orderedRingUnary.Structure R := unaryExpansionStructure R S
  Language.completeTheory.isSatisfiable Language.orderedRingUnary R

/-- Constant term `0` in `Language.orderedRingUnary`. -/
@[expose] def zeroTerm (α : Type*) : Language.orderedRingUnary.Term α :=
  Term.func (Sum.inl (Sum.inl ringFunc.zero) : Language.orderedRingUnary.Functions 0) Fin.elim0

/-- Definitional equation for `zeroTerm`. -/
theorem zeroTerm_def (α : Type*) :
    zeroTerm α =
      Term.func (Sum.inl (Sum.inl ringFunc.zero) : Language.orderedRingUnary.Functions 0)
        Fin.elim0 := rfl

/-- Constant term `1` in `Language.orderedRingUnary`. -/
@[expose] def oneTerm (α : Type*) : Language.orderedRingUnary.Term α :=
  Term.func (Sum.inl (Sum.inl ringFunc.one) : Language.orderedRingUnary.Functions 0) Fin.elim0

/-- Definitional equation for `oneTerm`. -/
theorem oneTerm_def (α : Type*) :
    oneTerm α =
      Term.func (Sum.inl (Sum.inl ringFunc.one) : Language.orderedRingUnary.Functions 0)
        Fin.elim0 := rfl

/-- Unary negation term `-t` in `Language.orderedRingUnary`. -/
@[expose] def negTerm {α : Type*} (t : Language.orderedRingUnary.Term α) :
    Language.orderedRingUnary.Term α :=
  Term.func (Sum.inl (Sum.inl ringFunc.neg) : Language.orderedRingUnary.Functions 1) ![t]

/-- Definitional equation for `negTerm`. -/
theorem negTerm_def {α : Type*} (t : Language.orderedRingUnary.Term α) :
    negTerm t =
      Term.func (Sum.inl (Sum.inl ringFunc.neg) : Language.orderedRingUnary.Functions 1) ![t] :=
  rfl

/-- Binary addition term `t₁ + t₂` in `Language.orderedRingUnary`. -/
@[expose] def addTerm {α : Type*} (t₁ t₂ : Language.orderedRingUnary.Term α) :
    Language.orderedRingUnary.Term α :=
  Term.func (Sum.inl (Sum.inl ringFunc.add) : Language.orderedRingUnary.Functions 2) ![t₁, t₂]

/-- Definitional equation for `addTerm`. -/
theorem addTerm_def {α : Type*} (t₁ t₂ : Language.orderedRingUnary.Term α) :
    addTerm t₁ t₂ =
      Term.func (Sum.inl (Sum.inl ringFunc.add) : Language.orderedRingUnary.Functions 2)
        ![t₁, t₂] := rfl

/-- Binary multiplication term `t₁ * t₂` in `Language.orderedRingUnary`. -/
@[expose] def mulTerm {α : Type*} (t₁ t₂ : Language.orderedRingUnary.Term α) :
    Language.orderedRingUnary.Term α :=
  Term.func (Sum.inl (Sum.inl ringFunc.mul) : Language.orderedRingUnary.Functions 2) ![t₁, t₂]

/-- Definitional equation for `mulTerm`. -/
theorem mulTerm_def {α : Type*} (t₁ t₂ : Language.orderedRingUnary.Term α) :
    mulTerm t₁ t₂ =
      Term.func (Sum.inl (Sum.inl ringFunc.mul) : Language.orderedRingUnary.Functions 2)
        ![t₁, t₂] := rfl

/-- Binary subtraction term `t₁ - t₂` (`t₁ + (-t₂)`) in `Language.orderedRingUnary`. -/
@[expose] def subTerm {α : Type*} (t₁ t₂ : Language.orderedRingUnary.Term α) :
    Language.orderedRingUnary.Term α :=
  addTerm t₁ (negTerm t₂)

/-- Definitional equation for `subTerm`. -/
theorem subTerm_def {α : Type*} (t₁ t₂ : Language.orderedRingUnary.Term α) :
    subTerm t₁ t₂ = addTerm t₁ (negTerm t₂) := rfl

/-- Atomic order formula `t₁ ≤ t₂` in `Language.orderedRingUnary`. -/
@[expose] def leFormula {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.orderedRingUnary.Term (α ⊕ Fin n)) :
    Language.orderedRingUnary.BoundedFormula α n :=
  BoundedFormula.rel
    (Sum.inl (Sum.inr Language.orderRel.le) : Language.orderedRingUnary.Relations 2) ![t₁, t₂]

/-- Definitional equation for `leFormula`. -/
theorem leFormula_def {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.orderedRingUnary.Term (α ⊕ Fin n)) :
    leFormula t₁ t₂ = BoundedFormula.rel
      (Sum.inl (Sum.inr Language.orderRel.le) : Language.orderedRingUnary.Relations 2)
      ![t₁, t₂] := rfl

/-- Atomic unary-predicate formula `P(t)` in `Language.orderedRingUnary`. -/
@[expose] def predFormula {α : Type*} {n : ℕ}
    (t : Language.orderedRingUnary.Term (α ⊕ Fin n)) :
    Language.orderedRingUnary.BoundedFormula α n :=
  BoundedFormula.rel
    (Sum.inr unaryPredRel.pred : Language.orderedRingUnary.Relations 1) ![t]

/-- Definitional equation for `predFormula`. -/
theorem predFormula_def {α : Type*} {n : ℕ}
    (t : Language.orderedRingUnary.Term (α ⊕ Fin n)) :
    predFormula t = BoundedFormula.rel
      (Sum.inr unaryPredRel.pred : Language.orderedRingUnary.Relations 1) ![t] := rfl

@[simp]
theorem realize_zeroTerm {R : Type*} [Ring R] [LE R] (S : Set R) {α : Type*} (v : α → R) :
    @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v (zeroTerm α) =
      0 := by
  let _ := compatibleRingOfRing R
  exact CompatibleRing.funMap_zero
    (fun i ↦ @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v
      (Fin.elim0 i))

@[simp]
theorem realize_oneTerm {R : Type*} [Ring R] [LE R] (S : Set R) {α : Type*} (v : α → R) :
    @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v (oneTerm α) =
      1 := by
  let _ := compatibleRingOfRing R
  exact CompatibleRing.funMap_one
    (fun i ↦ @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v
      (Fin.elim0 i))

@[simp]
theorem realize_negTerm {R : Type*} [Ring R] [LE R] (S : Set R) {α : Type*} (v : α → R)
    (t : Language.orderedRingUnary.Term α) :
    @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v (negTerm t) =
      -@Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v t := by
  let _ := compatibleRingOfRing R
  let _ := Language.orderStructure R
  let _ := unaryPredStructure R S
  change @Structure.funMap Language.ring R _ 1 negFunc
      (fun i ↦ @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v
        (![t] i)) = _
  simp [CompatibleRing.funMap_neg]

@[simp]
theorem realize_addTerm {R : Type*} [Ring R] [LE R] (S : Set R) {α : Type*} (v : α → R)
    (t₁ t₂ : Language.orderedRingUnary.Term α) :
    @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v (addTerm t₁ t₂) =
      @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v t₁ +
        @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v t₂ := by
  let _ := compatibleRingOfRing R
  let _ := Language.orderStructure R
  let _ := unaryPredStructure R S
  change @Structure.funMap Language.ring R _ 2 addFunc
      (fun i ↦ @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v
        (![t₁, t₂] i)) = _
  simp [CompatibleRing.funMap_add]

@[simp]
theorem realize_mulTerm {R : Type*} [Ring R] [LE R] (S : Set R) {α : Type*} (v : α → R)
    (t₁ t₂ : Language.orderedRingUnary.Term α) :
    @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v (mulTerm t₁ t₂) =
      @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v t₁ *
        @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v t₂ := by
  let _ := compatibleRingOfRing R
  let _ := Language.orderStructure R
  let _ := unaryPredStructure R S
  change @Structure.funMap Language.ring R _ 2 mulFunc
      (fun i ↦ @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v
        (![t₁, t₂] i)) = _
  simp [CompatibleRing.funMap_mul]

@[simp]
theorem realize_subTerm {R : Type*} [Ring R] [LE R] (S : Set R) {α : Type*} (v : α → R)
    (t₁ t₂ : Language.orderedRingUnary.Term α) :
    @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v (subTerm t₁ t₂) =
      @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v t₁ -
        @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) α v t₂ := by
  rw [subTerm_def, realize_addTerm, realize_negTerm, sub_eq_add_neg]

@[simp]
theorem realize_leFormula {R : Type*} [Ring R] [LE R] (S : Set R) {α : Type*} {n : ℕ}
    (v : α → R) (xs : Fin n → R) (t₁ t₂ : Language.orderedRingUnary.Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize Language.orderedRingUnary R (unaryExpansionStructure R S) α n
        (leFormula t₁ t₂) v xs ↔
      @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) _
          (Sum.elim v xs) t₁ ≤
        @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) _
          (Sum.elim v xs) t₂ := by
  let _ : Language.order.Structure R := Language.orderStructure R
  change @Structure.RelMap Language.order R (Language.orderStructure R) 2 leSymb
      (fun i ↦ @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) _
        (Sum.elim v xs) (![t₁, t₂] i)) ↔ _
  simp [relMap_leSymb]

@[simp]
theorem realize_predFormula {R : Type*} [Ring R] [LE R] (S : Set R) {α : Type*} {n : ℕ}
    (v : α → R) (xs : Fin n → R) (t : Language.orderedRingUnary.Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize Language.orderedRingUnary R (unaryExpansionStructure R S) α n
        (predFormula t) v xs ↔
      @Term.realize Language.orderedRingUnary R (unaryExpansionStructure R S) _
        (Sum.elim v xs) t ∈ S :=
  Iff.rfl

/-- Gödel code of the constant term `0` in `Language.orderedRingUnary`. -/
@[expose] def zeroTermCode : ℕ :=
  funcCode 0
    (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
      (Sum.inl (Sum.inl ringFunc.zero) : Language.orderedRingUnary.Functions 0))
    (Encodable.encode ([] : List ℕ))

/-- Definitional equation for `zeroTermCode`. -/
theorem zeroTermCode_def :
    zeroTermCode = funcCode 0
      (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
        (Sum.inl (Sum.inl ringFunc.zero) : Language.orderedRingUnary.Functions 0))
      (Encodable.encode ([] : List ℕ)) := rfl

/-- Gödel code of the constant term `1` in `Language.orderedRingUnary`. -/
@[expose] def oneTermCode : ℕ :=
  funcCode 0
    (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
      (Sum.inl (Sum.inl ringFunc.one) : Language.orderedRingUnary.Functions 0))
    (Encodable.encode ([] : List ℕ))

/-- Definitional equation for `oneTermCode`. -/
theorem oneTermCode_def :
    oneTermCode = funcCode 0
      (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
        (Sum.inl (Sum.inl ringFunc.one) : Language.orderedRingUnary.Functions 0))
      (Encodable.encode ([] : List ℕ)) := rfl

/-- Gödel code constructor for `negTerm` in `Language.orderedRingUnary`. -/
@[expose] def negTermCode (c : ℕ) : ℕ :=
  funcCode 1
    (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
      (Sum.inl (Sum.inl ringFunc.neg) : Language.orderedRingUnary.Functions 1))
    (Encodable.encode [c])

/-- Definitional equation for `negTermCode`. -/
theorem negTermCode_def (c : ℕ) :
    negTermCode c = funcCode 1
      (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
        (Sum.inl (Sum.inl ringFunc.neg) : Language.orderedRingUnary.Functions 1))
      (Encodable.encode [c]) := rfl

/-- Gödel code constructor for `addTerm` in `Language.orderedRingUnary`. -/
@[expose] def addTermCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2
    (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
      (Sum.inl (Sum.inl ringFunc.add) : Language.orderedRingUnary.Functions 2))
    (Encodable.encode [c₁, c₂])

/-- Definitional equation for `addTermCode`. -/
theorem addTermCode_def (c₁ c₂ : ℕ) :
    addTermCode c₁ c₂ = funcCode 2
      (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
        (Sum.inl (Sum.inl ringFunc.add) : Language.orderedRingUnary.Functions 2))
      (Encodable.encode [c₁, c₂]) := rfl

/-- Gödel code constructor for `mulTerm` in `Language.orderedRingUnary`. -/
@[expose] def mulTermCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2
    (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
      (Sum.inl (Sum.inl ringFunc.mul) : Language.orderedRingUnary.Functions 2))
    (Encodable.encode [c₁, c₂])

/-- Definitional equation for `mulTermCode`. -/
theorem mulTermCode_def (c₁ c₂ : ℕ) :
    mulTermCode c₁ c₂ = funcCode 2
      (ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
        (Sum.inl (Sum.inl ringFunc.mul) : Language.orderedRingUnary.Functions 2))
      (Encodable.encode [c₁, c₂]) := rfl

/-- Gödel code constructor for `subTerm` in `Language.orderedRingUnary`. -/
@[expose] def subTermCode (c₁ c₂ : ℕ) : ℕ :=
  addTermCode c₁ (negTermCode c₂)

/-- Definitional equation for `subTermCode`. -/
theorem subTermCode_def (c₁ c₂ : ℕ) :
    subTermCode c₁ c₂ = addTermCode c₁ (negTermCode c₂) := rfl

/-- Gödel code constructor for `leFormula` in `Language.orderedRingUnary`. -/
@[expose] def leFormulaCode (c₁ c₂ : ℕ) : ℕ :=
  relCode 2
    (ComputableLanguage.encodeRel (L := Language.orderedRingUnary)
      (Sum.inl (Sum.inr Language.orderRel.le) : Language.orderedRingUnary.Relations 2))
    (Encodable.encode [c₁, c₂])

/-- Definitional equation for `leFormulaCode`. -/
theorem leFormulaCode_def (c₁ c₂ : ℕ) :
    leFormulaCode c₁ c₂ = relCode 2
      (ComputableLanguage.encodeRel (L := Language.orderedRingUnary)
        (Sum.inl (Sum.inr Language.orderRel.le) : Language.orderedRingUnary.Relations 2))
      (Encodable.encode [c₁, c₂]) := rfl

/-- Gödel code constructor for `predFormula` in `Language.orderedRingUnary`. -/
@[expose] def predFormulaCode (c : ℕ) : ℕ :=
  relCode 1
    (ComputableLanguage.encodeRel (L := Language.orderedRingUnary)
      (Sum.inr unaryPredRel.pred : Language.orderedRingUnary.Relations 1))
    (Encodable.encode [c])

/-- Definitional equation for `predFormulaCode`. -/
theorem predFormulaCode_def (c : ℕ) :
    predFormulaCode c = relCode 1
      (ComputableLanguage.encodeRel (L := Language.orderedRingUnary)
        (Sum.inr unaryPredRel.pred : Language.orderedRingUnary.Relations 1))
      (Encodable.encode [c]) := rfl

@[simp, grind =]
theorem encodeTerm_zeroTerm {α : Type*} [Encodable α] :
    encodeTerm (zeroTerm α) = zeroTermCode := rfl

@[simp, grind =]
theorem encodeTerm_oneTerm {α : Type*} [Encodable α] :
    encodeTerm (oneTerm α) = oneTermCode := rfl

@[simp, grind =]
theorem encodeTerm_negTerm {α : Type*} [Encodable α] (t : Language.orderedRingUnary.Term α) :
    encodeTerm (negTerm t) = negTermCode (encodeTerm t) := rfl

@[simp, grind =]
theorem encodeTerm_addTerm {α : Type*} [Encodable α]
    (t₁ t₂ : Language.orderedRingUnary.Term α) :
    encodeTerm (addTerm t₁ t₂) = addTermCode (encodeTerm t₁) (encodeTerm t₂) := rfl

@[simp, grind =]
theorem encodeTerm_mulTerm {α : Type*} [Encodable α]
    (t₁ t₂ : Language.orderedRingUnary.Term α) :
    encodeTerm (mulTerm t₁ t₂) = mulTermCode (encodeTerm t₁) (encodeTerm t₂) := rfl

@[simp, grind =]
theorem encodeTerm_subTerm {α : Type*} [Encodable α]
    (t₁ t₂ : Language.orderedRingUnary.Term α) :
    encodeTerm (subTerm t₁ t₂) = subTermCode (encodeTerm t₁) (encodeTerm t₂) := rfl

@[simp, grind =]
theorem encodeBoundedFormula_leFormula {α : Type*} [Encodable α] {n : ℕ}
    (t₁ t₂ : Language.orderedRingUnary.Term (α ⊕ Fin n)) :
    encodeBoundedFormula (leFormula t₁ t₂) = leFormulaCode (encodeTerm t₁) (encodeTerm t₂) := rfl

@[simp, grind =]
theorem encodeBoundedFormula_predFormula {α : Type*} [Encodable α] {n : ℕ}
    (t : Language.orderedRingUnary.Term (α ⊕ Fin n)) :
    encodeBoundedFormula (predFormula t) = predFormulaCode (encodeTerm t) := rfl

private lemma primrec_encode_singleton : Primrec fun c : ℕ ↦ Encodable.encode [c] :=
  Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const ([] : List ℕ)))

private lemma primrec₂_encode_pair : Primrec₂ fun c₁ c₂ : ℕ ↦ Encodable.encode [c₁, c₂] :=
  Primrec.encode.comp
    (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ))))

/-- `negTermCode` is primitive recursive. -/
theorem primrec_negTermCode : Primrec negTermCode :=
  primrec_funcCode.comp
    (Primrec.pair
      (Primrec.const
        (1, ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
          (Sum.inl (Sum.inl ringFunc.neg) : Language.orderedRingUnary.Functions 1)))
      primrec_encode_singleton)

/-- `addTermCode` is binary primitive recursive. -/
theorem primrec₂_addTermCode : Primrec₂ addTermCode :=
  primrec_funcCode.comp
    (Primrec.pair
      (Primrec.const
        (2, ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
          (Sum.inl (Sum.inl ringFunc.add) : Language.orderedRingUnary.Functions 2)))
      primrec₂_encode_pair)

/-- `mulTermCode` is binary primitive recursive. -/
theorem primrec₂_mulTermCode : Primrec₂ mulTermCode :=
  primrec_funcCode.comp
    (Primrec.pair
      (Primrec.const
        (2, ComputableLanguage.encodeFunc (L := Language.orderedRingUnary)
          (Sum.inl (Sum.inl ringFunc.mul) : Language.orderedRingUnary.Functions 2)))
      primrec₂_encode_pair)

/-- `subTermCode` is binary primitive recursive. -/
theorem primrec₂_subTermCode : Primrec₂ subTermCode :=
  primrec₂_addTermCode.comp Primrec.fst (primrec_negTermCode.comp Primrec.snd)

/-- `leFormulaCode` is binary primitive recursive. -/
theorem primrec₂_leFormulaCode : Primrec₂ leFormulaCode :=
  primrec_relCode.comp
    (Primrec.pair
      (Primrec.const
        (2, ComputableLanguage.encodeRel (L := Language.orderedRingUnary)
          (Sum.inl (Sum.inr Language.orderRel.le) : Language.orderedRingUnary.Relations 2)))
      primrec₂_encode_pair)

/-- `predFormulaCode` is primitive recursive. -/
theorem primrec_predFormulaCode : Primrec predFormulaCode :=
  primrec_relCode.comp
    (Primrec.pair
      (Primrec.const
        (1, ComputableLanguage.encodeRel (L := Language.orderedRingUnary)
          (Sum.inr unaryPredRel.pred : Language.orderedRingUnary.Relations 1)))
      primrec_encode_singleton)

/-! ### 3. Subgroup and Archimedean Properties of `2^ℤ` in `ℝ` -/

/-- The subgroup `2^ℤ = {2^z : z ∈ ℤ}` of integer powers of `2` inside `ℝ`. -/
@[expose] def realPow2Set : Set ℝ :=
  {x : ℝ | ∃ z : ℤ, x = (2 : ℝ) ^ z}

/-- Definitional equation unfolding `realPow2Set`. -/
theorem realPow2Set_def : realPow2Set = {x : ℝ | ∃ z : ℤ, x = (2 : ℝ) ^ z} := rfl

@[grind =]
theorem mem_realPow2Set_iff (x : ℝ) : x ∈ realPow2Set ↔ ∃ z : ℤ, x = (2 : ℝ) ^ z := Iff.rfl

/-- Every integer power `2^z` belongs to `realPow2Set`. -/
@[simp]
theorem zpow_mem_realPow2Set (z : ℤ) : (2 : ℝ) ^ z ∈ realPow2Set :=
  ⟨z, rfl⟩

/-- `1 = 2^0` belongs to `realPow2Set`. -/
theorem one_mem_realPow2Set : (1 : ℝ) ∈ realPow2Set :=
  ⟨0, zpow_zero (2 : ℝ)⟩

/-- `realPow2Set` is closed under multiplication. -/
theorem mul_mem_realPow2Set {x y : ℝ} (hx : x ∈ realPow2Set) (hy : y ∈ realPow2Set) :
    x * y ∈ realPow2Set := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm⟩

/-- `realPow2Set` is closed under multiplicative inversion. -/
theorem inv_mem_realPow2Set {x : ℝ} (hx : x ∈ realPow2Set) : x⁻¹ ∈ realPow2Set := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨-a, (zpow_neg (2 : ℝ) a).symm⟩

/-- Every element of `realPow2Set` is strictly positive. -/
theorem pos_of_mem_realPow2Set {x : ℝ} (hx : x ∈ realPow2Set) : 0 < x := by
  rcases hx with ⟨a, rfl⟩
  positivity

/-- The multiplicative identity `1` is uniquely characterized in `realPow2Set` by idempotence
`x * x = x` (used in van den Dries's quantifier-free definability analysis). -/
theorem mem_realPow2Set_and_mul_self_iff (x : ℝ) :
    x ∈ realPow2Set ∧ x * x = x ↔ x = 1 := by
  refine ⟨fun ⟨hx, hmul⟩ ↦ ?_, fun h ↦ h ▸ ⟨one_mem_realPow2Set, mul_one 1⟩⟩
  have hpos : x ≠ 0 := (pos_of_mem_realPow2Set hx).ne'
  exact mul_left_cancel₀ hpos (hmul.trans (mul_one x).symm)

/-- `realPow2Set` is unbounded above in `ℝ`. -/
theorem exists_mem_realPow2Set_gt (B : ℝ) : ∃ x ∈ realPow2Set, B < x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
  refine ⟨(2 : ℝ) ^ (n : ℤ), ⟨n, rfl⟩, ?_⟩
  have hlt_pow : n < 2 ^ n := Nat.lt_two_pow_self
  have hcast : (n : ℝ) < (2 : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast hlt_pow
  exact (le_max_left B 0).trans_lt (hn.trans hcast)

/-- `realPow2Set` accumulates at `0` from the right: for every `ε > 0`, there exists `x ∈ 2^ℤ`
with `x < ε`. -/
theorem exists_mem_realPow2Set_lt {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ realPow2Set, x < ε := by
  obtain ⟨y, hy, hgt⟩ := exists_mem_realPow2Set_gt ε⁻¹
  refine ⟨y⁻¹, inv_mem_realPow2Set hy, ?_⟩
  rwa [inv_lt_comm₀ (pos_of_mem_realPow2Set hy) hε]

/-- Separating witness (`realPow2Set ≠ Set.range Int.cast`): `(3 : ℝ)` is an integer not in `2^ℤ`,
so `realPow2Set` is not closed under addition (`1 + 2 = 3`). -/
theorem three_notMem_realPow2Set : (3 : ℝ) ∉ realPow2Set := by
  rintro ⟨z, hz⟩
  by_cases hz1 : z ≤ 1
  · have hle : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz1
    rw [← hz, zpow_one] at hle
    norm_num at hle
  · have hz2 : (2 : ℤ) ≤ z := by omega
    have hge : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ z :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz2
    rw [← hz] at hge
    norm_num at hge

/-! ### 4. Van den Dries's Theorem on Decidability of `Th(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)` -/

/-- **Van den Dries's Theorem on Powers of Two** (1985): the complete first-order theory of the
ordered field of real numbers expanded by the subgroup `2^ℤ` of integer powers of `2`,
`Th(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)`, is decidable.

Published source: Lou van den Dries, "The field of reals with a predicate for the powers of two",
*Manuscripta Mathematica* **54** (1985), 187–195 (DOI: 10.1007/BF01171706). -/
theorem vanDenDries_completeTheory_real_pow2_isDecidable :
    (completeTheoryWithPred ℝ realPow2Set).IsDecidable :=
  PaperLib.ModelTheory.OMinimality.completeTheory_real_pow2_isDecidable
    Language.unaryPred unaryPredRel.pred
    ⟨fun _ ↦ inferInstanceAs (IsEmpty Empty), fun r ↦ by cases r; exact ⟨rfl, HEq.rfl⟩⟩
    (unaryPredStructure ℝ realPow2Set) (fun _ ↦ Iff.rfl)

/-- Corollary of van den Dries's theorem: `Th(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)` is recursively
enumerable. -/
theorem completeTheoryWithPred_real_pow2_isRE :
    (completeTheoryWithPred ℝ realPow2Set).IsRE :=
  (vanDenDries_completeTheory_real_pow2_isDecidable).isRE_of_isDeductivelyClosed
    (completeTheoryWithPred_isDeductivelyClosed ℝ realPow2Set)

/-- Corollary of van den Dries's theorem: `Th(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)` is not undecidable. -/
theorem not_isUndecidable_completeTheoryWithPred_real_pow2 :
    ¬ (completeTheoryWithPred ℝ realPow2Set).IsUndecidable :=
  not_not.mpr vanDenDries_completeTheory_real_pow2_isDecidable

/- Compiled non-degeneracy and consistency witness for `Th(ℝ, 0, 1, +, -, ·, ≤, 2^ℤ)` under
standard Lean axioms: the theory is satisfiable, realizes `2 ∈ 2^ℤ`, and refutes `3 ∈ 2^ℤ`. -/
example :
    (completeTheoryWithPred ℝ realPow2Set).IsSatisfiable ∧
      predFormula (addTerm (oneTerm (Empty ⊕ Fin 0)) (oneTerm (Empty ⊕ Fin 0))) ∈
        completeTheoryWithPred ℝ realPow2Set ∧
      (predFormula (addTerm (oneTerm (Empty ⊕ Fin 0))
        (addTerm (oneTerm (Empty ⊕ Fin 0)) (oneTerm (Empty ⊕ Fin 0))))).not ∈
        completeTheoryWithPred ℝ realPow2Set := by
  let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPow2Set
  refine ⟨completeTheoryWithPred_isSatisfiable ℝ realPow2Set, ?_, ?_⟩
  · rw [mem_completeTheoryWithPred_iff, Sentence.Realize, Formula.Realize, realize_predFormula,
      realize_addTerm, realize_oneTerm]
    simpa [one_add_one_eq_two] using zpow_mem_realPow2Set 1
  · rw [mem_completeTheoryWithPred_iff, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_not, realize_predFormula, realize_addTerm, realize_oneTerm]
    simpa [show (1 : ℝ) + ((1 : ℝ) + 1) = 3 by norm_num] using three_notMem_realPow2Set

/-! ### 5. Sharpness: Undecidability of `(ℝ, ..., ℤ)` and `(ℝ, ..., {1/n : n ≥ 1})` -/

/-- The subset `ℤ ⊆ ℝ` of rational integers inside `ℝ`. -/
@[expose] def realIntSet : Set ℝ :=
  Set.range (Int.cast : ℤ → ℝ)

/-- Definitional equation unfolding `realIntSet`. -/
theorem realIntSet_def : realIntSet = Set.range (Int.cast : ℤ → ℝ) := rfl

@[grind =]
theorem mem_realIntSet_iff (x : ℝ) : x ∈ realIntSet ↔ ∃ z : ℤ, (z : ℝ) = x := Iff.rfl

/-- `realPow2Set` differs from `realIntSet`: `3 ∈ ℤ \ 2^ℤ`. -/
theorem realPow2Set_ne_realIntSet : realPow2Set ≠ realIntSet := by
  intro h
  have h3 : (3 : ℝ) ∈ realIntSet := ⟨(3 : ℤ), by norm_num⟩
  exact three_notMem_realPow2Set (h.symm ▸ h3)

/-- The subset `{1 / n : n ∈ ℕ, 1 ≤ n} ⊆ ℝ` of positive unit fractions inside `ℝ`. -/
@[expose] def realPosNatRecipSet : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)}

/-- Definitional equation unfolding `realPosNatRecipSet`. -/
theorem realPosNatRecipSet_def :
    realPosNatRecipSet = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)} := rfl

@[grind =]
theorem mem_realPosNatRecipSet_iff (x : ℝ) :
    x ∈ realPosNatRecipSet ↔ ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) := Iff.rfl

/-- `realPow2Set` differs from `realPosNatRecipSet`: `2 ∈ 2^ℤ` while every element of
`realPosNatRecipSet` is at most `1`. -/
theorem realPow2Set_ne_realPosNatRecipSet : realPow2Set ≠ realPosNatRecipSet := by
  intro h
  have h2 : (2 : ℝ) ∈ realPow2Set := by simpa using zpow_mem_realPow2Set 1
  rw [h] at h2
  rcases h2 with ⟨n, hn, hEq⟩
  have hle : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
  linarith

private def trQFTerm (m : ℕ) : QFArithTerm → Language.orderedRingUnary.Term (Empty ⊕ Fin m)
  | .var i => if hi : i < m then &(⟨i, hi⟩ : Fin m) else zeroTerm _
  | .zero => zeroTerm _
  | .one => oneTerm _
  | .add t₁ t₂ => addTerm (trQFTerm m t₁) (trQFTerm m t₂)
  | .mul t₁ t₂ => mulTerm (trQFTerm m t₁) (trQFTerm m t₂)

private def codeOfQFTerm : QFArithTerm → ℕ
  | .var i => varCode (2 * i + 1)
  | .zero => zeroTermCode
  | .one => oneTermCode
  | .add t₁ t₂ => addTermCode (codeOfQFTerm t₁) (codeOfQFTerm t₂)
  | .mul t₁ t₂ => mulTermCode (codeOfQFTerm t₁) (codeOfQFTerm t₂)

private lemma primrec_codeOfQFTerm : Primrec codeOfQFTerm := by
  have hvar : Primrec₂ fun (_ : QFArithTerm) (i : ℕ) ↦ varCode (2 * i + 1) :=
    (primrec_varCode.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).to₂
  have hadd : Primrec₂ fun (_ : QFArithTerm)
      (p : (QFArithTerm × QFArithTerm) × (ℕ × ℕ)) ↦ addTermCode p.2.1 p.2.2 :=
    (primrec₂_addTermCode.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hmul : Primrec₂ fun (_ : QFArithTerm)
      (p : (QFArithTerm × QFArithTerm) × (ℕ × ℕ)) ↦ mulTermCode p.2.1 p.2.2 :=
    (primrec₂_mulTermCode.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  refine (QFArithTerm.primrec_recOn Primrec.id hvar (Primrec.const zeroTermCode)
    (Primrec.const oneTermCode) hadd hmul).of_eq fun t ↦ ?_
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp [codeOfQFTerm, ← ih₁, ← ih₂]
  | mul _ _ ih₁ ih₂ => simp [codeOfQFTerm, ← ih₁, ← ih₂]

private lemma encodeTerm_trQFTerm {m : ℕ} {t : QFArithTerm} (ht : t.BoundedVars m) :
    encodeTerm (trQFTerm m t) = codeOfQFTerm t := by
  induction t with
  | var i =>
    have hi : i < m := ht
    simp only [trQFTerm, hi, ↓reduceDIte, codeOfQFTerm]
    rfl
  | zero => simp [trQFTerm, codeOfQFTerm]
  | one => simp [trQFTerm, codeOfQFTerm]
  | add _ _ ih₁ ih₂ => simp [trQFTerm, codeOfQFTerm, ih₁ ht.1, ih₂ ht.2]
  | mul _ _ ih₁ ih₂ => simp [trQFTerm, codeOfQFTerm, ih₁ ht.1, ih₂ ht.2]

private lemma realize_trQFTerm (S : Set ℝ) {m : ℕ} {t : QFArithTerm} (ht : t.BoundedVars m)
    (v : Empty → ℝ) (xs : Fin m → ℝ) (w : ℕ → ℕ) (hxs : ∀ i : Fin m, xs i = (w i.val : ℝ)) :
    @Term.realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ S) _
      (Sum.elim v xs) (trQFTerm m t) = (t.eval w : ℝ) := by
  induction t with
  | var i =>
    have hi : i < m := ht
    simp only [trQFTerm, hi, ↓reduceDIte, QFArithTerm.eval_var]
    exact hxs ⟨i, hi⟩
  | zero => simp [trQFTerm]
  | one => simp [trQFTerm]
  | add _ _ ih₁ ih₂ => simp [trQFTerm, ih₁ ht.1, ih₂ ht.2]
  | mul _ _ ih₁ ih₂ => simp [trQFTerm, ih₁ ht.1, ih₂ ht.2]

private lemma encodeBoundedFormula_exs_aux {L : Language.{0, 0}} [ComputableLanguage L] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
      encodeBoundedFormula φ.exs = exCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [BoundedFormula.exs, encodeBoundedFormula_exs_aux φ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private lemma encodeBoundedFormula_foldr_inf_aux {L : Language.{0, 0}} [ComputableLanguage L]
    {m : ℕ} (base : L.BoundedFormula Empty m) :
    ∀ l : List (L.BoundedFormula Empty m),
      encodeBoundedFormula (l.foldr (· ⊓ ·) base) =
        (l.map encodeBoundedFormula).foldr andCode (encodeBoundedFormula base)
  | [] => rfl
  | _ :: rest => by
    simp only [List.foldr_cons, List.map_cons, encodeBoundedFormula_inf,
      encodeBoundedFormula_foldr_inf_aux base rest]

/-- **General Undecidability Transfer for Unary Expansions of `ℝ`**: if `S ⊆ ℝ` admits a family of
bounded formulas `mkGuard m i` defining `xs i ∈ ℕ` in `(ℝ, 0, 1, +, -, ·, ≤, S)` with primitive
recursive Gödel codes `g m i`, then `Th(ℝ, 0, 1, +, -, ·, ≤, S)` is undecidable. -/
theorem completeTheoryWithPred_real_isUndecidable_of_definable_nat (S : Set ℝ)
    (mkGuard : ∀ m : ℕ, Fin m → Language.orderedRingUnary.BoundedFormula Empty m)
    (hcode : ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧
      ∀ (m : ℕ) (i : Fin m), encodeBoundedFormula (mkGuard m i) = g m i.val)
    (hsem : ∀ (m : ℕ) (i : Fin m) (xs : Fin m → ℝ),
      @BoundedFormula.Realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ S) Empty m
        (mkGuard m i) Empty.elim xs ↔ ∃ n : ℕ, xs i = (n : ℝ)) :
    (completeTheoryWithPred ℝ S).IsUndecidable := by
  intro hdec
  obtain ⟨g, hg, hg_eq⟩ := hcode
  let mOf (p : QFArithTerm × QFArithTerm) : ℕ := max p.1.varBound p.2.varBound
  let sentOf (p : QFArithTerm × QFArithTerm) : Language.orderedRingUnary.Sentence :=
    let m := mOf p
    (((List.finRange m).map (mkGuard m)).foldr (· ⊓ ·)
      ((trQFTerm m p.1).bdEqual (trQFTerm m p.2))).exs
  let codeOf (p : QFArithTerm × QFArithTerm) : ℕ :=
    let m := mOf p
    exCode^[m] (((List.range m).map (g m)).foldr andCode
      (equalCode (codeOfQFTerm p.1) (codeOfQFTerm p.2)))
  have hcode_eq : ∀ p : QFArithTerm × QFArithTerm, encodeSentence (sentOf p) = codeOf p := by
    intro p
    set m := mOf p
    have hb₁ : p.1.BoundedVars m := p.1.boundedVars_varBound.mono (le_max_left _ _)
    have hb₂ : p.2.BoundedVars m := p.2.boundedVars_varBound.mono (le_max_right _ _)
    change encodeBoundedFormula (((List.finRange m).map (mkGuard m)).foldr (· ⊓ ·)
      ((trQFTerm m p.1).bdEqual (trQFTerm m p.2))).exs = codeOf p
    rw [encodeBoundedFormula_exs_aux, encodeBoundedFormula_foldr_inf_aux, List.map_map,
      encodeBoundedFormula_bdEqual, encodeTerm_trQFTerm hb₁, encodeTerm_trQFTerm hb₂]
    have hmap_eq : (List.finRange m).map (encodeBoundedFormula ∘ mkGuard m) =
        (List.range m).map (g m) := by
      apply List.ext_getElem (by simp)
      intro idx h1 h2
      simp [hg_eq m ⟨idx, by simpa using h1⟩]
    rw [hmap_eq]
  have hprim_code : Primrec codeOf := by
    have hm : Primrec mOf :=
      Primrec.nat_max.comp (QFArithTerm.primrec_varBound.comp Primrec.fst)
        (QFArithTerm.primrec_varBound.comp Primrec.snd)
    have heqCode : Primrec fun p : QFArithTerm × QFArithTerm ↦
        equalCode (codeOfQFTerm p.1) (codeOfQFTerm p.2) :=
      primrec₂_equalCode.comp (primrec_codeOfQFTerm.comp Primrec.fst)
        (primrec_codeOfQFTerm.comp Primrec.snd)
    have hguards : Primrec fun p : QFArithTerm × QFArithTerm ↦
        (List.range (mOf p)).map (g (mOf p)) :=
      Primrec.list_map (Primrec.list_range.comp hm)
        (hg.comp (hm.comp Primrec.fst) Primrec.snd).to₂
    have hbody : Primrec fun p : QFArithTerm × QFArithTerm ↦
        ((List.range (mOf p)).map (g (mOf p))).foldr andCode
          (equalCode (codeOfQFTerm p.1) (codeOfQFTerm p.2)) :=
      Primrec.list_foldr hguards heqCode
        (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)).to₂
    exact Primrec.nat_iterate hm hbody (primrec_exCode.comp Primrec.snd).to₂
  have hcodes : ComputablePred
      (theoryCodes Language.orderedRingUnary (completeTheoryWithPred ℝ S)) :=
    (completeTheoryWithPred_isDeductivelyClosed ℝ S).isDecidable_iff.mp hdec
  refine QFArithTerm.not_computablePred_exists_eval_eq ?_
  refine (ComputablePred.computable_of_manyOneReducible
    ⟨codeOf, hprim_code.to_comp, fun _ ↦ Iff.rfl⟩ hcodes).of_eq fun p ↦ ?_
  rw [← hcode_eq p]
  have hmem_iff :
      theoryCodes Language.orderedRingUnary (completeTheoryWithPred ℝ S)
        (encodeSentence (sentOf p)) ↔ sentOf p ∈ completeTheoryWithPred ℝ S :=
    ⟨fun ⟨σ, hσ, heq⟩ ↦ (encodeSentence_injective heq) ▸ hσ, fun hp ↦ ⟨sentOf p, hp, rfl⟩⟩
  rw [hmem_iff, mem_completeTheoryWithPred_iff]
  let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ S
  set m := mOf p
  have hb₁ : p.1.BoundedVars m := p.1.boundedVars_varBound.mono (le_max_left _ _)
  have hb₂ : p.2.BoundedVars m := p.2.boundedVars_varBound.mono (le_max_right _ _)
  have hfold_realize : ∀ (v : Empty → ℝ) (l : List (Fin m)) (xs : Fin m → ℝ),
      BoundedFormula.Realize
        ((l.map (mkGuard m)).foldr (· ⊓ ·) ((trQFTerm m p.1).bdEqual (trQFTerm m p.2)))
        v xs ↔
      (∀ i ∈ l, ∃ n : ℕ, xs i = (n : ℝ)) ∧
        Term.realize (Sum.elim Empty.elim xs) (trQFTerm m p.1) =
          Term.realize (Sum.elim Empty.elim xs) (trQFTerm m p.2) := by
    intro v l xs
    rw [Subsingleton.elim v Empty.elim]
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.foldr_cons, BoundedFormula.realize_inf, ih, hsem m a xs,
        List.mem_cons, forall_eq_or_imp, and_assoc]
  simp only [Sentence.Realize, sentOf]
  rw [BoundedFormula.realize_exs]
  constructor
  · rintro ⟨xs, hxs⟩
    rw [hfold_realize _ (List.finRange m) xs] at hxs
    obtain ⟨hnat, heq⟩ := hxs
    classical
    let f : Fin m → ℕ := fun i ↦ Classical.choose (hnat i (List.mem_finRange i))
    have hf : ∀ i : Fin m, xs i = (f i : ℝ) :=
      fun i ↦ Classical.choose_spec (hnat i (List.mem_finRange i))
    let w : ℕ → ℕ := fun k ↦ if hk : k < m then f ⟨k, hk⟩ else 0
    have hxw : ∀ i : Fin m, xs i = (w i.val : ℝ) := fun i ↦ by simp [w, i.isLt, hf i]
    rw [realize_trQFTerm S hb₁ Empty.elim xs w hxw,
      realize_trQFTerm S hb₂ Empty.elim xs w hxw] at heq
    exact ⟨w, Nat.cast_injective heq⟩
  · rintro ⟨w, hw⟩
    let xs : Fin m → ℝ := fun i ↦ (w i.val : ℝ)
    refine ⟨xs, (hfold_realize _ (List.finRange m) xs).mpr ⟨fun i _ ↦ ⟨w i.val, rfl⟩, ?_⟩⟩
    rw [realize_trQFTerm S hb₁ Empty.elim xs w (fun _ ↦ rfl),
      realize_trQFTerm S hb₂ Empty.elim xs w (fun _ ↦ rfl), hw]

/-- **Undecidability of `(ℝ, 0, 1, +, -, ·, ≤, ℤ)`**: in sharp contrast with van den Dries's
theorem for `2^ℤ`, expanding the real ordered field by the unary integrality predicate `ℤ` yields
an undecidable first-order theory. -/
theorem completeTheoryWithPred_real_int_isUndecidable :
    (completeTheoryWithPred ℝ realIntSet).IsUndecidable := by
  let mkGuard (m : ℕ) (i : Fin m) : Language.orderedRingUnary.BoundedFormula Empty m :=
    predFormula (&i) ⊓ leFormula (zeroTerm _) (&i)
  refine completeTheoryWithPred_real_isUndecidable_of_definable_nat realIntSet mkGuard
    ⟨fun _ k ↦ andCode (predFormulaCode (varCode (2 * k + 1)))
      (leFormulaCode zeroTermCode (varCode (2 * k + 1))), ?_, ?_⟩ ?_
  · have hvar : Primrec fun p : ℕ × ℕ ↦ varCode (2 * p.2 + 1) :=
      primrec_varCode.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
    exact (primrec₂_andCode.comp (primrec_predFormulaCode.comp hvar)
      (primrec₂_leFormulaCode.comp (Primrec.const zeroTermCode) hvar)).to₂
  · intro m i
    simp only [mkGuard, encodeBoundedFormula_inf, encodeBoundedFormula_predFormula,
      encodeBoundedFormula_leFormula, encodeTerm_zeroTerm]
    rfl
  · intro m i xs
    simp only [mkGuard, BoundedFormula.realize_inf, realize_predFormula, realize_leFormula,
      realize_zeroTerm, mem_realIntSet_iff]
    change (∃ z : ℤ, (z : ℝ) = xs i) ∧ 0 ≤ xs i ↔ ∃ n : ℕ, xs i = (n : ℝ)
    constructor
    · rintro ⟨⟨z, hz⟩, hnn⟩
      rw [← hz] at hnn ⊢
      have hz0 : 0 ≤ z := by exact_mod_cast hnn
      exact ⟨z.toNat, by exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
    · rintro ⟨n, hn⟩
      rw [hn]
      exact ⟨⟨(n : ℤ), by simp⟩, Nat.cast_nonneg n⟩

/-- **Undecidability of `(ℝ, 0, 1, +, -, ·, ≤, {1/n : n ≥ 1})`**: expanding the real ordered field
by the set of positive unit fractions `{1/n : n ∈ ℕ, 1 ≤ n}` defines `ℕ` via
`y ∈ ℕ ↔ ∃ u ∈ {1/n : n ≥ 1}, u * (y + 1) = 1` and therefore yields an undecidable complete
first-order theory. -/
theorem completeTheoryWithPred_real_posNatRecip_isUndecidable :
    (completeTheoryWithPred ℝ realPosNatRecipSet).IsUndecidable := by
  let mkGuard (m : ℕ) (i : Fin m) : Language.orderedRingUnary.BoundedFormula Empty m :=
    (predFormula (&(Fin.last m)) ⊓
      (mulTerm (&(Fin.last m)) (addTerm (&(Fin.castSucc i)) (oneTerm _))).bdEqual
        (oneTerm _)).ex
  refine completeTheoryWithPred_real_isUndecidable_of_definable_nat realPosNatRecipSet mkGuard
    ⟨fun m k ↦ exCode (andCode (predFormulaCode (varCode (2 * m + 1)))
      (equalCode (mulTermCode (varCode (2 * m + 1)) (addTermCode (varCode (2 * k + 1)) oneTermCode))
        oneTermCode)), ?_, ?_⟩ ?_
  · have hlast : Primrec fun p : ℕ × ℕ ↦ varCode (2 * p.1 + 1) :=
      primrec_varCode.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
    have hvar : Primrec fun p : ℕ × ℕ ↦ varCode (2 * p.2 + 1) :=
      primrec_varCode.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
    exact (primrec_exCode.comp
      (primrec₂_andCode.comp (primrec_predFormulaCode.comp hlast)
        (primrec₂_equalCode.comp
          (primrec₂_mulTermCode.comp hlast
            (primrec₂_addTermCode.comp hvar (Primrec.const oneTermCode)))
          (Primrec.const oneTermCode)))).to₂
  · intro m i
    simp only [mkGuard, encodeBoundedFormula_ex, encodeBoundedFormula_inf,
      encodeBoundedFormula_predFormula, encodeBoundedFormula_bdEqual, encodeTerm_mulTerm,
      encodeTerm_addTerm, encodeTerm_oneTerm]
    rfl
  · intro m i xs
    let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPosNatRecipSet
    simp only [mkGuard, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_predFormula, BoundedFormula.realize_bdEqual, realize_mulTerm, realize_addTerm,
      realize_oneTerm, mem_realPosNatRecipSet_iff, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, hmul⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have heq : xs i + 1 = (n : ℝ) := by
        have h1 := congrArg (fun t : ℝ ↦ (n : ℝ) * t) hmul
        field_simp [hn_pos.ne'] at h1
        linarith
      refine ⟨n - 1, ?_⟩
      rw [Nat.cast_sub hn]
      push_cast
      linarith
    · rintro ⟨k, hk⟩
      refine ⟨1 / ((k + 1 : ℕ) : ℝ), ⟨k + 1, by omega, rfl⟩, ?_⟩
      rw [hk]
      push_cast
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]

end OrderedRing

end FirstOrder
