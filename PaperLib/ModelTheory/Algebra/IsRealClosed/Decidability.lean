/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.Basic.Real.Basic

import PaperLib.ModelTheory.Algebra.IsRealClosed.Completeness
import PaperLib.ModelTheory.Decidability.EffectiveProof

/-!
# Recursive Enumerability and Tarski's Decidability Theorem for `Theory.RCF`

This module establishes Tarski's decidability theorem for the first-order theory
`FirstOrder.Language.Theory.RCF` of real closed ordered fields in the computable language
`FirstOrder.Language.ring.sum FirstOrder.Language.order` unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), together with computability of first-order
truth in `(ℝ, +, *, -, 0, 1, ≤)` and arbitrary real closed ordered fields along any computably
encoded family of sentences.

## Main definitions

* `FirstOrder.OrderedRing.oringVarTerm`, `FirstOrder.OrderedRing.oringZeroTerm`,
  `FirstOrder.OrderedRing.oringOneTerm`, `FirstOrder.OrderedRing.oringNegTerm`,
  `FirstOrder.OrderedRing.oringAddTerm`, `FirstOrder.OrderedRing.oringMulTerm`,
  `FirstOrder.OrderedRing.oringPowTerm`, `FirstOrder.OrderedRing.oringIntTerm`,
  `FirstOrder.OrderedRing.oringLeFormula`: ordered-ring term and atomic-inequality constructors.
* `FirstOrder.OrderedRing.existsSqEqTwoSentence`,
  `FirstOrder.OrderedRing.existsSqAddOneEqZeroSentence`: positive and negative separating sentence
  witnesses in `Language.ring.sum Language.order`.

## Main results

* `FirstOrder.OrderedRing.realize_oringVarTerm`, `FirstOrder.OrderedRing.realize_oringZeroTerm`,
  `FirstOrder.OrderedRing.realize_oringOneTerm`, `FirstOrder.OrderedRing.realize_oringNegTerm`,
  `FirstOrder.OrderedRing.realize_oringAddTerm`, `FirstOrder.OrderedRing.realize_oringMulTerm`,
  `FirstOrder.OrderedRing.realize_oringPowTerm`, `FirstOrder.OrderedRing.realize_oringIntTerm`,
  `FirstOrder.OrderedRing.realize_oringLeFormula`: semantic evaluation lemmas for ordered-ring
  syntax.
* `FirstOrder.OrderedRing.primrec_encode_oringVar`,
  `FirstOrder.OrderedRing.encodeTerm_oringVarTerm_eq`,
  `FirstOrder.OrderedRing.primrec_encode_oringNeg`,
  `FirstOrder.OrderedRing.primrec_encode_oringAdd`,
  `FirstOrder.OrderedRing.primrec_encode_oringMul`,
  `FirstOrder.OrderedRing.primrec_encode_oringPow`,
  `FirstOrder.OrderedRing.primrec_encode_oringInt`,
  `FirstOrder.OrderedRing.primrec_encode_oringLe`: primitive recursiveness of `encodeTerm` and
  `encodeBoundedFormula` on ordered-ring syntax constructors.
* `FirstOrder.Language.Theory.isDecidable_RCF`: Tarski's decidability theorem
  (`Theory.RCF.IsDecidable`).
* `FirstOrder.OrderedRing.computablePred_realize_code_of_isRealClosed`,
  `FirstOrder.OrderedRing.computablePred_realize_code_real`,
  `FirstOrder.OrderedRing.computablePred_realize_of_computable_encode`,
  `FirstOrder.OrderedRing.computablePred_realize_real_of_computable_encode`: computability of the
  Gödel-code set of true sentences and decision procedures for truth in `R` and `ℝ` along any
  computably encoded family of sentences.
* `FirstOrder.OrderedRing.real_realize_existsSqEqTwoSentence`,
  `FirstOrder.OrderedRing.consequenceCodes_RCF_existsSqEqTwoSentence`,
  `FirstOrder.OrderedRing.not_real_realize_existsSqAddOneEqZeroSentence`,
  `FirstOrder.OrderedRing.not_consequenceCodes_RCF_existsSqAddOneEqZeroSentence`: positive and
  negative witness theorems over `ℝ` and `Theory.RCF`.

## References

* A. Tarski, *A Decision Method for Elementary Algebra and Geometry* (1951), University of
  California Press, doi:10.1525/9780520348097.
* A. Seidenberg, *A New Decision Method for Elementary Algebra*, Annals of Mathematics (1954),
  doi:10.2307/1969640.
* G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, Springer (1975), doi:10.1007/3-540-07407-4_17.
* R. I. Soare, *Recursively Enumerable Sets and Degrees* (1987), Springer-Verlag, Berlin,
  doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7.
* W. Hodges, *Model Theory* (1993), Cambridge University Press, Ch. 8,
  doi:10.1017/cbo9780511551574, ISBN 978-0-521-30442-9.
* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry* (2003), Springer,
  Ch. 2, doi:10.1007/978-3-662-05355-3.
* K. Tent and M. Ziegler, *A Course in Model Theory* (2012), Lecture Notes in Logic, Ch. 3,
  doi:10.1017/cbo9781139015417.
* Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*,
  arXiv:2409.12867 (2024) (source licensed under CC BY 4.0).

## Tags

real closed field, Tarski decidability, recursive enumerability, Godel coding, model theory
-/

public section

universe w

namespace FirstOrder

namespace OrderedRing

open Language Structure BoundedFormula FirstOrder.Ring

/-! ### 1. Effective Term and Atomic Formula Constructors in `Language.ring.sum Language.order` -/

/-- Bound variable `&i` as a term in `(Language.ring.sum Language.order).Term (Empty ⊕ Fin k)`. -/
def oringVarTerm {k : ℕ} (i : Fin k) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.var (Sum.inr i)

private abbrev oringInlLHom : Language.ring →ᴸ Language.ring.sum Language.order := LHom.sumInl

private abbrev oringInrLHom : Language.order →ᴸ Language.ring.sum Language.order := LHom.sumInr

/-- Constant `0` as a term in `(Language.ring.sum Language.order).Term (Empty ⊕ Fin k)`. -/
def oringZeroTerm {k : ℕ} :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (oringInlLHom.onFunction FirstOrder.Ring.zeroFunc) ![]

/-- Constant `1` as a term in `(Language.ring.sum Language.order).Term (Empty ⊕ Fin k)`. -/
def oringOneTerm {k : ℕ} :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (oringInlLHom.onFunction FirstOrder.Ring.oneFunc) ![]

/-- Unary negation as a term constructor in `Language.ring.sum Language.order`. -/
def oringNegTerm {k : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (oringInlLHom.onFunction FirstOrder.Ring.negFunc) ![t]

/-- Binary addition as a term constructor in `Language.ring.sum Language.order`. -/
def oringAddTerm {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (oringInlLHom.onFunction FirstOrder.Ring.addFunc) ![t₁, t₂]

/-- Binary multiplication as a term constructor in `Language.ring.sum Language.order`. -/
def oringMulTerm {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (oringInlLHom.onFunction FirstOrder.Ring.mulFunc) ![t₁, t₂]

/-- Natural-number power `t ^ d` as an ordered-ring term. -/
def oringPowTerm {k : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    ℕ → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)
  | 0 => oringOneTerm
  | d + 1 => oringMulTerm (oringPowTerm t d) t

private def oringNatTerm {k : ℕ} :
    ℕ → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)
  | 0 => oringZeroTerm
  | n + 1 => oringAddTerm (oringNatTerm n) oringOneTerm

/-- Canonical numeral term representing an integer `z : ℤ` in
`(Language.ring.sum Language.order).Term (Empty ⊕ Fin k)`. -/
def oringIntTerm {k : ℕ} (z : ℤ) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  match z with
  | Int.ofNat n => oringNatTerm n
  | Int.negSucc n => oringNegTerm (oringNatTerm (n + 1))

/-- Atomic inequality `t₁ ≤ t₂` as a bounded formula in `Language.ring.sum Language.order`. -/
def oringLeFormula {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Language.ring.sum Language.order).BoundedFormula Empty k :=
  BoundedFormula.rel (oringInrLHom.onRelation (leSymb : Language.order.Relations 2)) ![t₁, t₂]

private lemma realize_pairVec {L : Language} {M α : Type*} [L.Structure M]
    (v : α → M) (t₁ t₂ : L.Term α) :
    (fun i : Fin 2 ↦ Term.realize v (![t₁, t₂] i)) = ![t₁.realize v, t₂.realize v] := by
  ext i; fin_cases i <;> rfl

section RealizeRingSyntax

variable {R : Type*} [CommRing R] [CompatibleRing R] [Language.order.Structure R]
  {k : ℕ} (xs : Fin k → R)

private lemma realize_oringNullaryFunc (f : Language.ring.Functions 0) :
    (Term.func (oringInlLHom.onFunction f)
        (![] : Fin 0 → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k))).realize
        (Sum.elim Empty.elim xs) =
      Language.Structure.funMap f (![] : Fin 0 → R) := by
  rw [Term.realize_func]
  have hvec :
      (fun i : Fin 0 ↦
        Term.realize (Sum.elim Empty.elim xs)
          ((![] : Fin 0 → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) i)) =
        ![] :=
    funext fun i ↦ i.elim0
  dsimp only [oringInlLHom]
  rw [hvec, LHom.map_onFunction]

private lemma realize_oringUnaryFunc (f : Language.ring.Functions 1)
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Term.func (oringInlLHom.onFunction f) ![t]).realize (Sum.elim Empty.elim xs) =
      Language.Structure.funMap f ![t.realize (Sum.elim Empty.elim xs)] := by
  rw [Term.realize_func]
  have hvec : (fun i : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (![t] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t] := by
    ext i; fin_cases i; rfl
  dsimp only [oringInlLHom]
  rw [hvec, LHom.map_onFunction]

private lemma realize_oringBinaryFunc (f : Language.ring.Functions 2)
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Term.func (oringInlLHom.onFunction f) ![t₁, t₂]).realize (Sum.elim Empty.elim xs) =
      Language.Structure.funMap f
        ![t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [Term.realize_func, realize_pairVec]
  dsimp only [oringInlLHom]
  rw [LHom.map_onFunction]

/-- Evaluating `oringVarTerm i` extracts coordinate `xs i`. -/
@[simp]
theorem realize_oringVarTerm (i : Fin k) :
    (oringVarTerm i).realize (Sum.elim Empty.elim xs) = xs i := by
  simp [oringVarTerm]

/-- Evaluating `oringZeroTerm` gives `0`. -/
@[simp]
theorem realize_oringZeroTerm :
    (oringZeroTerm (k := k)).realize (Sum.elim Empty.elim xs) = (0 : R) :=
  (realize_oringNullaryFunc xs FirstOrder.Ring.zeroFunc).trans (CompatibleRing.funMap_zero _)

/-- Evaluating `oringOneTerm` gives `1`. -/
@[simp]
theorem realize_oringOneTerm :
    (oringOneTerm (k := k)).realize (Sum.elim Empty.elim xs) = (1 : R) :=
  (realize_oringNullaryFunc xs FirstOrder.Ring.oneFunc).trans (CompatibleRing.funMap_one _)

/-- Evaluating `oringNegTerm` negates the realized subterm. -/
@[simp]
theorem realize_oringNegTerm
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (oringNegTerm t).realize (Sum.elim Empty.elim xs) =
      -(t.realize (Sum.elim Empty.elim xs)) :=
  (realize_oringUnaryFunc xs FirstOrder.Ring.negFunc t).trans (CompatibleRing.funMap_neg _)

/-- Evaluating `oringAddTerm` adds the realized subterms. -/
@[simp]
theorem realize_oringAddTerm
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (oringAddTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) + t₂.realize (Sum.elim Empty.elim xs) :=
  (realize_oringBinaryFunc xs FirstOrder.Ring.addFunc t₁ t₂).trans (CompatibleRing.funMap_add _)

/-- Evaluating `oringMulTerm` multiplies the realized subterms. -/
@[simp]
theorem realize_oringMulTerm
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (oringMulTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) * t₂.realize (Sum.elim Empty.elim xs) :=
  (realize_oringBinaryFunc xs FirstOrder.Ring.mulFunc t₁ t₂).trans (CompatibleRing.funMap_mul _)

/-- Evaluating `oringPowTerm t d` raises the realized subterm to the `d`-th power. -/
@[simp]
theorem realize_oringPowTerm
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) (d : ℕ) :
    (oringPowTerm t d).realize (Sum.elim Empty.elim xs) =
      (t.realize (Sum.elim Empty.elim xs)) ^ d := by
  induction d with
  | zero => simp [oringPowTerm]
  | succ d ih => simp [oringPowTerm, pow_succ, ih]

private lemma realize_oringNatTerm (n : ℕ) :
    (oringNatTerm (k := k) n).realize (Sum.elim Empty.elim xs) = (n : R) := by
  induction n with
  | zero => simp [oringNatTerm]
  | succ n ih => simp [oringNatTerm, ih]

/-- Evaluating `oringIntTerm z` yields `(z : R)`. -/
@[simp]
theorem realize_oringIntTerm (z : ℤ) :
    (oringIntTerm (k := k) z).realize (Sum.elim Empty.elim xs) = (z : R) := by
  cases z with
  | ofNat n => simp [oringIntTerm, realize_oringNatTerm]
  | negSucc n => simp [oringIntTerm, realize_oringNatTerm, Int.cast_negSucc]

end RealizeRingSyntax

/-- Evaluating `oringLeFormula t₁ t₂` in an ordered structure yields `≤` on realized subterms. -/
@[simp]
theorem realize_oringLeFormula {R : Type*} [CommRing R] [LE R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]
    {k : ℕ} (xs : Fin k → R)
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (oringLeFormula t₁ t₂).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) ≤ t₂.realize (Sum.elim Empty.elim xs) := by
  rw [oringLeFormula]
  dsimp only [BoundedFormula.Realize]
  rw [realize_pairVec, show oringInrLHom.onRelation (leSymb : Language.order.Relations 2) =
    (leSymb : (Language.ring.sum Language.order).Relations 2) from rfl]
  exact relMap_leSymb (L := Language.ring.sum Language.order) (M := R) _

/-! ### 2. Primitive Recursive Gödel-Code Constructors -/

private def oringVarCode (j : ℕ) : ℕ := varCode (2 * j + 1)

private def oringZeroCode : ℕ :=
  funcCode 0
    (ComputableLanguage.encodeFunc (oringInlLHom.onFunction FirstOrder.Ring.zeroFunc))
    (Encodable.encode ([] : List ℕ))

private def oringOneCode : ℕ :=
  funcCode 0
    (ComputableLanguage.encodeFunc (oringInlLHom.onFunction FirstOrder.Ring.oneFunc))
    (Encodable.encode ([] : List ℕ))

private def oringNegCode (c : ℕ) : ℕ :=
  funcCode 1
    (ComputableLanguage.encodeFunc (oringInlLHom.onFunction FirstOrder.Ring.negFunc))
    (Encodable.encode [c])

private def oringAddCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2
    (ComputableLanguage.encodeFunc (oringInlLHom.onFunction FirstOrder.Ring.addFunc))
    (Encodable.encode [c₁, c₂])

private def oringMulCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2
    (ComputableLanguage.encodeFunc (oringInlLHom.onFunction FirstOrder.Ring.mulFunc))
    (Encodable.encode [c₁, c₂])

private def oringLeCode (c₁ c₂ : ℕ) : ℕ :=
  relCode 2
    (ComputableLanguage.encodeRel (oringInrLHom.onRelation (leSymb : Language.order.Relations 2)))
    (Encodable.encode [c₁, c₂])

private lemma encodeTerm_oringVarTerm {k : ℕ} (i : Fin k) :
    encodeTerm (oringVarTerm i) = oringVarCode i.val := by
  rw [oringVarTerm, encodeTerm_var, oringVarCode]
  simp [Encodable.encode, Encodable.encodeSum, Encodable.encodeSubtype]

private lemma encodeTerm_oringZeroTerm {k : ℕ} :
    encodeTerm (oringZeroTerm (k := k)) = oringZeroCode := by
  rw [oringZeroTerm, encodeTerm_func, List.ofFn_zero, oringZeroCode]

private lemma encodeTerm_oringOneTerm {k : ℕ} :
    encodeTerm (oringOneTerm (k := k)) = oringOneCode := by
  rw [oringOneTerm, encodeTerm_func, List.ofFn_zero, oringOneCode]

private lemma encodeTerm_oringNegTerm {k : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    encodeTerm (oringNegTerm t) = oringNegCode (encodeTerm t) := by
  rw [oringNegTerm, encodeTerm_func, oringNegCode]
  simp

private lemma encodeTerm_oringAddTerm {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    encodeTerm (oringAddTerm t₁ t₂) = oringAddCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [oringAddTerm, encodeTerm_func, oringAddCode]
  simp

private lemma encodeTerm_oringMulTerm {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    encodeTerm (oringMulTerm t₁ t₂) = oringMulCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [oringMulTerm, encodeTerm_func, oringMulCode]
  simp

private lemma encodeBoundedFormula_oringLeFormula {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (oringLeFormula t₁ t₂) =
      oringLeCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [oringLeFormula, encodeBoundedFormula_rel, oringLeCode]
  simp

private lemma primrec_funcCode_unary (f : (Language.ring.sum Language.order).Functions 1) :
    Primrec fun c : ℕ ↦
      funcCode 1 (ComputableLanguage.encodeFunc f) (Encodable.encode [c]) :=
  primrec_funcCode.comp
    ((Primrec.const (1, ComputableLanguage.encodeFunc f)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

private lemma primrec_encode_pairList :
    Primrec₂ fun c₁ c₂ : ℕ ↦ Encodable.encode [c₁, c₂] :=
  (Primrec.encode.comp
    (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to₂

private lemma primrec₂_funcCode_binary (f : (Language.ring.sum Language.order).Functions 2) :
    Primrec₂ fun c₁ c₂ : ℕ ↦
      funcCode 2 (ComputableLanguage.encodeFunc f) (Encodable.encode [c₁, c₂]) :=
  (primrec_funcCode.comp
    ((Primrec.const (2, ComputableLanguage.encodeFunc f)).pair primrec_encode_pairList)).to₂

private lemma primrec₂_relCode_binary (r : (Language.ring.sum Language.order).Relations 2) :
    Primrec₂ fun c₁ c₂ : ℕ ↦
      relCode 2 (ComputableLanguage.encodeRel r) (Encodable.encode [c₁, c₂]) :=
  (primrec_relCode.comp
    ((Primrec.const (2, ComputableLanguage.encodeRel r)).pair primrec_encode_pairList)).to₂

private lemma primrec_oringVarCode : Primrec oringVarCode :=
  primrec_varCode.comp Primrec.nat_double_succ

private lemma primrec_oringNegCode : Primrec oringNegCode :=
  primrec_funcCode_unary (oringInlLHom.onFunction FirstOrder.Ring.negFunc)

private lemma primrec₂_oringAddCode : Primrec₂ oringAddCode :=
  primrec₂_funcCode_binary (oringInlLHom.onFunction FirstOrder.Ring.addFunc)

private lemma primrec₂_oringMulCode : Primrec₂ oringMulCode :=
  primrec₂_funcCode_binary (oringInlLHom.onFunction FirstOrder.Ring.mulFunc)

private lemma primrec₂_oringLeCode : Primrec₂ oringLeCode :=
  primrec₂_relCode_binary (oringInrLHom.onRelation (leSymb : Language.order.Relations 2))

/-- Primitive recursiveness of `j ↦ varCode (2 * j + 1)`. -/
theorem primrec_encode_oringVar :
    Primrec fun j : ℕ ↦ varCode (2 * j + 1) :=
  primrec_oringVarCode

/-- `encodeTerm (oringVarTerm i)` equals `varCode (2 * i.val + 1)`. -/
theorem encodeTerm_oringVarTerm_eq {k : ℕ} (i : Fin k) :
    encodeTerm (oringVarTerm i) = varCode (2 * i.val + 1) :=
  encodeTerm_oringVarTerm i

/-- Primitive recursiveness of unary negation on Gödel codes of ordered-ring terms. -/
theorem primrec_encode_oringNeg {α : Type*} [Primcodable α] {k : ℕ}
    {f : α → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)}
    (hf : Primrec fun a ↦ encodeTerm (f a)) :
    Primrec fun a ↦ encodeTerm (oringNegTerm (f a)) :=
  (primrec_oringNegCode.comp hf).of_eq fun a ↦ (encodeTerm_oringNegTerm (f a)).symm

/-- Primitive recursiveness of addition on Gödel codes of ordered-ring terms. -/
theorem primrec_encode_oringAdd {α : Type*} [Primcodable α] {k : ℕ}
    {f g : α → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)}
    (hf : Primrec fun a ↦ encodeTerm (f a))
    (hg : Primrec fun a ↦ encodeTerm (g a)) :
    Primrec fun a ↦ encodeTerm (oringAddTerm (f a) (g a)) :=
  (primrec₂_oringAddCode.comp hf hg).of_eq fun a ↦ (encodeTerm_oringAddTerm (f a) (g a)).symm

/-- Primitive recursiveness of multiplication on Gödel codes of ordered-ring terms. -/
theorem primrec_encode_oringMul {α : Type*} [Primcodable α] {k : ℕ}
    {f g : α → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)}
    (hf : Primrec fun a ↦ encodeTerm (f a))
    (hg : Primrec fun a ↦ encodeTerm (g a)) :
    Primrec fun a ↦ encodeTerm (oringMulTerm (f a) (g a)) :=
  (primrec₂_oringMulCode.comp hf hg).of_eq fun a ↦ (encodeTerm_oringMulTerm (f a) (g a)).symm

private def oringPowCode (c : ℕ) : ℕ → ℕ
  | 0 => oringOneCode
  | d + 1 => oringMulCode (oringPowCode c d) c

private lemma encodeTerm_oringPowTerm {k : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) (d : ℕ) :
    encodeTerm (oringPowTerm t d) = oringPowCode (encodeTerm t) d := by
  induction d with
  | zero => exact encodeTerm_oringOneTerm
  | succ d ih => simp [oringPowTerm, oringPowCode, encodeTerm_oringMulTerm, ih]

private lemma primrec₂_oringPowCode : Primrec₂ oringPowCode := by
  have hrec : Primrec₂ fun (c d : ℕ) ↦
      d.rec (motive := fun _ ↦ ℕ) oringOneCode (fun _ ih ↦ oringMulCode ih c) :=
    Primrec.nat_rec (Primrec.const oringOneCode)
      (primrec₂_oringMulCode.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  refine hrec.of_eq fun c d ↦ ?_
  induction d with
  | zero => rfl
  | succ d ih => simp [oringPowCode, ← ih]

/-- Primitive recursiveness of natural-number exponentiation on Gödel codes of ordered-ring
terms. -/
theorem primrec_encode_oringPow {α : Type*} [Primcodable α] {k : ℕ}
    {f : α → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)}
    {d : α → ℕ}
    (hf : Primrec fun a ↦ encodeTerm (f a)) (hd : Primrec d) :
    Primrec fun a ↦ encodeTerm (oringPowTerm (f a) (d a)) :=
  (primrec₂_oringPowCode.comp hf hd).of_eq fun a ↦ (encodeTerm_oringPowTerm (f a) (d a)).symm

private def oringNatCode : ℕ → ℕ
  | 0 => oringZeroCode
  | n + 1 => oringAddCode (oringNatCode n) oringOneCode

private lemma encodeTerm_oringNatTerm {k : ℕ} (n : ℕ) :
    encodeTerm (oringNatTerm (k := k) n) = oringNatCode n := by
  induction n with
  | zero => exact encodeTerm_oringZeroTerm
  | succ n ih =>
    simp [oringNatTerm, oringNatCode, encodeTerm_oringAddTerm, encodeTerm_oringOneTerm, ih]

private lemma primrec_oringNatCode : Primrec oringNatCode := by
  have hrec : Primrec (Nat.rec (motive := fun _ ↦ ℕ) oringZeroCode
      (fun _ ih ↦ oringAddCode ih oringOneCode)) :=
    Primrec.nat_rec₁ oringZeroCode
      (primrec₂_oringAddCode.comp Primrec.snd (Primrec.const oringOneCode)).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [oringNatCode, ← ih]

/-- Primitive recursiveness of `encodeTerm (oringIntTerm z)` as a function of `z : ℤ`. -/
theorem primrec_encode_oringInt {k : ℕ} :
    Primrec fun z : ℤ ↦ encodeTerm (oringIntTerm (k := k) z) := by
  rw [Primrec.ofNat_iff]
  have hfn : Primrec fun n : ℕ ↦
      cond n.bodd (oringNegCode (oringNatCode (n.div2 + 1))) (oringNatCode n.div2) :=
    Primrec.cond Primrec.nat_bodd
      (primrec_oringNegCode.comp (primrec_oringNatCode.comp (Primrec.succ.comp Primrec.nat_div2)))
      (primrec_oringNatCode.comp Primrec.nat_div2)
  refine hfn.of_eq fun n ↦ ?_
  change _ = encodeTerm (oringIntTerm (k := k) (Equiv.intEquivNat.symm n))
  simp only [Equiv.intEquivNat]
  cases hb : n.bodd <;> dsimp [Equiv.intEquivNatSumNat]
  · simp [hb, oringIntTerm, encodeTerm_oringNatTerm]
  · simp [hb, oringIntTerm, encodeTerm_oringNatTerm, encodeTerm_oringNegTerm]

/-- Primitive recursiveness of atomic inequality `oringLeFormula` on Gödel codes. -/
theorem primrec_encode_oringLe {α : Type*} [Primcodable α] {k : ℕ}
    {f g : α → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)}
    (hf : Primrec fun a ↦ encodeTerm (f a))
    (hg : Primrec fun a ↦ encodeTerm (g a)) :
    Primrec fun a ↦ encodeBoundedFormula (oringLeFormula (f a) (g a)) :=
  (primrec₂_oringLeCode.comp hf hg).of_eq fun a ↦
    (encodeBoundedFormula_oringLeFormula (f a) (g a)).symm

/-! ### 3. Effective Odd-Degree Polynomial Schema and Decidability of `Theory.RCF` -/

private def oringFinSumTerm {k : ℕ} :
    ∀ n : ℕ, (Fin n → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) →
      (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)
  | 0, _ => oringZeroTerm
  | n + 1, f => oringAddTerm (oringFinSumTerm n (fun i ↦ f i.castSucc)) (f (Fin.last n))

private def effectiveGenericMonicPolyOringTerm (n : ℕ) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin (n + 1)) :=
  oringAddTerm (oringPowTerm (oringVarTerm (Fin.last n)) n)
    (oringFinSumTerm n fun i : Fin n ↦
      oringMulTerm (oringVarTerm i.castSucc) (oringPowTerm (oringVarTerm (Fin.last n)) i.val))

private def effectiveOddMonicPolyHasRoot (k : ℕ) :
    (Language.ring.sum Language.order).Sentence :=
  (∃' (effectiveGenericMonicPolyOringTerm (2 * k + 1) =' oringZeroTerm)).alls

private noncomputable def effectiveRCF : (Language.ring.sum Language.order).Theory :=
  Theory.orderedField ∪ {nonnegIsSquareSentence} ∪ Set.range effectiveOddMonicPolyHasRoot

private lemma realize_oringFinSumTerm {R : Type*} [CommRing R] [CompatibleRing R]
    [Language.order.Structure R] {k : ℕ} (xs : Fin k → R) (n : ℕ)
    (f : Fin n → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (oringFinSumTerm n f).realize (Sum.elim Empty.elim xs) =
      ∑ i : Fin n, (f i).realize (Sum.elim Empty.elim xs) := by
  induction n with
  | zero => simp [oringFinSumTerm]
  | succ n ih => rw [oringFinSumTerm, Fin.sum_univ_castSucc]; simp [ih]

private lemma realize_effectiveGenericMonicPolyOringTerm {R : Type*} [CommRing R]
    [CompatibleRing R] [Language.order.Structure R]
    (n : ℕ) (v : Fin (n + 1) → R) :
    (effectiveGenericMonicPolyOringTerm n).realize (Sum.elim Empty.elim v) =
      (termOfFreeCommRing (FirstOrder.Field.genericMonicPoly n)).realize v := by
  rw [realize_termOfFreeCommRing]
  simp [effectiveGenericMonicPolyOringTerm, FirstOrder.Field.genericMonicPoly,
    realize_oringFinSumTerm]

private lemma realize_alls_congr {L : Language} {M : Type*} [L.Structure M] :
    ∀ {n : ℕ} {φ ψ : L.BoundedFormula Empty n},
      (∀ xs : Fin n → M, φ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim xs) →
      (M ⊨ φ.alls ↔ M ⊨ ψ.alls)
  | 0, φ, ψ, h => by
    simpa [BoundedFormula.alls, Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim] using h default
  | n + 1, φ, ψ, h =>
    realize_alls_congr (φ := φ.all) (ψ := ψ.all) fun xs ↦ by
      simp only [BoundedFormula.realize_all]
      exact forall_congr' fun a ↦ h (Fin.snoc xs a)

private lemma onBoundedFormula_alls {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) :
    ∀ {n : ℕ} (φ : L₁.BoundedFormula Empty n),
      g.onBoundedFormula φ.alls = (g.onBoundedFormula φ).alls
  | 0, _ => rfl
  | _ + 1, φ => onBoundedFormula_alls g φ.all

private lemma realize_effectiveOddMonicPolyHasRoot_iff {R : Type*} [Field R]
    [CompatibleRing R] [Language.order.Structure R] (k : ℕ) :
    R ⊨ effectiveOddMonicPolyHasRoot k ↔ R ⊨ oddMonicPolyHasRoot k := by
  have hon :
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence
        (FirstOrder.Field.genericMonicPolyHasRoot (2 * k + 1)) =
      ((LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onBoundedFormula
        (∃' ((termOfFreeCommRing (FirstOrder.Field.genericMonicPoly (2 * k + 1))).relabel
          Sum.inr =' 0))).alls :=
    onBoundedFormula_alls LHom.sumInl _
  rw [effectiveOddMonicPolyHasRoot, oddMonicPolyHasRoot_def, hon]
  refine realize_alls_congr fun xs ↦ ?_
  rw [LHom.realize_onBoundedFormula]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, Term.realize_relabel,
    realize_oringZeroTerm, realize_zero]
  refine exists_congr fun x ↦ ?_
  have hsub : Sum.elim Empty.elim (Fin.snoc xs x) ∘ Sum.inr = Fin.snoc xs x := rfl
  rw [hsub, realize_effectiveGenericMonicPolyOringTerm]

private lemma model_effectiveRCF_iff_model_RCF
    (M : Type*) [inst : (Language.ring.sum Language.order).Structure M] :
    M ⊨ effectiveRCF ↔ M ⊨ Theory.RCF := by
  rw [effectiveRCF, Theory.RCF_def, Theory.model_union_iff, Theory.model_union_iff,
    Theory.model_union_iff, Theory.model_union_iff]
  refine and_congr_right fun ⟨hof, _⟩ ↦ ?_
  let rS := ringStructureOfOrderedRingStructure M
  let oS := orderStructureOfOrderedRingStructure M
  let _ : Field M := fieldOfModelOrderedField M
  let _ : CompatibleRing M := compatibleRingOfModelOrderedField M
  have hsum : inst = @Language.sumStructure Language.ring Language.order M rS oS :=
    sum_eq_reduct_structures M (inst := inst)
  rw [hsum]
  simp only [Theory.model_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  exact forall_congr' fun k ↦ realize_effectiveOddMonicPolyHasRoot_iff k

private lemma models_effectiveRCF_iff_models_RCF
    (σ : (Language.ring.sum Language.order).Sentence) :
    effectiveRCF ⊨ᵇ σ ↔ Theory.RCF ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · have _ : M ⊨ effectiveRCF := (model_effectiveRCF_iff_model_RCF M).mpr M.is_model
    exact h (Theory.ModelType.of effectiveRCF M)
  · have _ : M ⊨ Theory.RCF := (model_effectiveRCF_iff_model_RCF M).mp M.is_model
    exact h (Theory.ModelType.of Theory.RCF M)

private def polySumCode (xC : ℕ) : ℕ → ℕ
  | 0 => oringZeroCode
  | m + 1 => oringAddCode (polySumCode xC m) (oringMulCode (oringVarCode m) (oringPowCode xC m))

private def iterAllCode : ℕ → ℕ → ℕ
  | 0, c => c
  | m + 1, c => iterAllCode m (allCode c)

private lemma primrec₂_polySumCode : Primrec₂ polySumCode := by
  have hrec : Primrec₂ fun (xC m : ℕ) ↦
      m.rec (motive := fun _ ↦ ℕ) oringZeroCode
        (fun i ih ↦ oringAddCode ih (oringMulCode (oringVarCode i) (oringPowCode xC i))) :=
    Primrec.nat_rec (Primrec.const oringZeroCode)
      (primrec₂_oringAddCode.comp (Primrec.snd.comp Primrec.snd)
        (primrec₂_oringMulCode.comp
          (primrec_oringVarCode.comp (Primrec.fst.comp Primrec.snd))
          (primrec₂_oringPowCode.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))).to₂
  refine hrec.of_eq fun xC m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => simp [polySumCode, ← ih]

private lemma primrec₂_iterAllCode : Primrec₂ iterAllCode := by
  have haux : ∀ m c, iterAllCode m c = allCode^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [iterAllCode, ih, Function.iterate_succ_apply]
  have hiter : Primrec₂ fun (m c : ℕ) ↦ allCode^[m] c :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd
      (primrec_allCode.comp Primrec.snd).to₂).to₂
  exact hiter.of_eq fun m c ↦ (haux m c).symm

private lemma encodeTerm_oringFinSum (n : ℕ) :
    ∀ m (hm : m ≤ n),
      encodeTerm
        (oringFinSumTerm (k := n + 1) m fun i : Fin m ↦
          oringMulTerm (oringVarTerm ⟨i.val, by omega⟩)
            (oringPowTerm (oringVarTerm (Fin.last n)) i.val)) =
        polySumCode (oringVarCode n) m
  | 0, _ => encodeTerm_oringZeroTerm
  | m + 1, hm => by
    rw [oringFinSumTerm, encodeTerm_oringAddTerm]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [encodeTerm_oringFinSum n m (by omega), encodeTerm_oringMulTerm,
      encodeTerm_oringVarTerm, encodeTerm_oringPowTerm, encodeTerm_oringVarTerm]
    rfl

private lemma encodeBoundedFormula_alls {L : Language.{0, 0}} [ComputableLanguage L] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
      encodeBoundedFormula φ.alls = iterAllCode n (encodeBoundedFormula φ)
  | 0, _ => rfl
  | n + 1, φ => by
    rw [BoundedFormula.alls, encodeBoundedFormula_alls φ.all, encodeBoundedFormula_all,
      iterAllCode]

private lemma primrec_encode_effectiveOddMonicPolyHasRoot :
    Primrec fun k : ℕ ↦ encodeSentence (effectiveOddMonicPolyHasRoot k) := by
  let nFn : ℕ → ℕ := fun k ↦ 2 * k + 1
  have hnFn : Primrec nFn := Primrec.nat_double_succ
  let xCode : ℕ → ℕ := fun k ↦ oringVarCode (nFn k)
  have hxCode : Primrec xCode := primrec_oringVarCode.comp hnFn
  let polyCode : ℕ → ℕ := fun k ↦
    oringAddCode (oringPowCode (xCode k) (nFn k)) (polySumCode (xCode k) (nFn k))
  have hpolyCode : Primrec polyCode :=
    primrec₂_oringAddCode.comp (primrec₂_oringPowCode.comp hxCode hnFn)
      (primrec₂_polySumCode.comp hxCode hnFn)
  let sentCode : ℕ → ℕ := fun k ↦
    iterAllCode (nFn k) (exCode (equalCode (polyCode k) oringZeroCode))
  have hsentCode : Primrec sentCode :=
    primrec₂_iterAllCode.comp hnFn
      (primrec_exCode.comp (primrec₂_equalCode.comp hpolyCode (Primrec.const oringZeroCode)))
  refine hsentCode.of_eq fun k ↦ ?_
  dsimp only [sentCode, polyCode, xCode, nFn]
  rw [effectiveOddMonicPolyHasRoot, encodeSentence_def, encodeFormula_def,
    encodeBoundedFormula_alls, encodeBoundedFormula_ex, encodeBoundedFormula_bdEqual,
    encodeTerm_oringZeroTerm, effectiveGenericMonicPolyOringTerm, encodeTerm_oringAddTerm,
    encodeTerm_oringPowTerm, encodeTerm_oringVarTerm]
  congr 4
  exact (encodeTerm_oringFinSum (2 * k + 1) (2 * k + 1) le_rfl).symm

private lemma finite_orderedField : Theory.orderedField.Finite := by
  have hfield : Theory.field.Finite := by
    let l : List FirstOrder.Field.FieldAxiom :=
      [.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm, .oneMul, .existsInv,
        .leftDistrib, .existsPairNE]
    refine (l.map FirstOrder.Field.FieldAxiom.toSentence).finite_toSet.subset ?_
    rintro _ ⟨ax, rfl⟩
    simp only [Set.mem_ofPred_eq, List.mem_map]
    exact ⟨ax, by cases ax <;> simp [l], rfl⟩
  have hlin : Language.order.linearOrderTheory.Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
  rw [Theory.orderedField_def]
  exact ((hfield.image _).union (hlin.image _)).union
    (Set.Finite.insert _ (Set.finite_singleton _))

private lemma isRE_effectiveRCF : effectiveRCF.IsRE := by
  rw [effectiveRCF]
  exact (Theory.IsRE.of_finite
    (finite_orderedField.union (Set.finite_singleton _))).union
    (Theory.IsRE.of_computable_range primrec_encode_effectiveOddMonicPolyHasRoot.to_comp)

end OrderedRing

namespace Language.Theory

open OrderedRing

/-- **Tarski's decidability theorem for `Theory.RCF`**: the first-order theory of real closed
ordered fields is decidable (`Theory.RCF.IsDecidable`). -/
theorem isDecidable_RCF :
    Theory.RCF.IsDecidable := by
  have hcomp_eff : effectiveRCF.IsComplete :=
    (Theory.isComplete_congr models_effectiveRCF_iff_models_RCF).mpr Theory.isComplete_RCF
  have hdec_eff : effectiveRCF.IsDecidable :=
    Theory.isDecidable_of_isComplete_of_isRE hcomp_eff isRE_effectiveRCF
  rw [Theory.isDecidable_iff] at hdec_eff ⊢
  refine hdec_eff.of_eq fun c ↦ ?_
  simp only [Theory.consequenceCodes_iff]
  exact exists_congr fun σ ↦ and_congr_left fun _ ↦ models_effectiveRCF_iff_models_RCF σ

end Language.Theory

namespace OrderedRing

open Language Structure BoundedFormula FirstOrder.Ring

private lemma real_realize_iff_models_RCF
    (σ : (Language.ring.sum Language.order).Sentence) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ℝ ⊨ σ ↔ Theory.RCF ⊨ᵇ σ := by
  intro _ _
  constructor
  · intro hR
    by_contra hnot
    have hnot' : Theory.RCF ⊨ᵇ σ.not :=
      (Theory.isComplete_RCF.models_not_iff σ).mpr hnot
    have hR_not : ℝ ⊨ σ.not := by
      rw [Theory.models_sentence_iff] at hnot'
      exact hnot' (Theory.ModelType.of Theory.RCF ℝ)
    exact (Sentence.realize_not ℝ).mp hR_not hR
  · intro hmod
    rw [Theory.models_sentence_iff] at hmod
    exact hmod (Theory.ModelType.of Theory.RCF ℝ)

private lemma realize_iff_models_RCF (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    (σ : (Language.ring.sum Language.order).Sentence) :
    R ⊨ σ ↔ Theory.RCF ⊨ᵇ σ := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hee := elementarilyEquivalent_real_of_isRealClosed R
  rw [elementarilyEquivalent_iff] at hee
  exact (hee σ).trans (real_realize_iff_models_RCF σ)

/-- **Tarski's decidability theorem for real closed ordered fields**: for any real closed ordered
field `R`, the set of Gödel codes of first-order sentences in
`Language.ring.sum Language.order` true in `R` is computable. -/
theorem computablePred_realize_code_of_isRealClosed (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    ComputablePred fun c : ℕ ↦
      ∃ σ : (Language.ring.sum Language.order).Sentence, R ⊨ σ ∧ encodeSentence σ = c := by
  refine Theory.isDecidable_RCF.of_eq fun c ↦ ?_
  simp only [Theory.consequenceCodes_iff]
  exact exists_congr fun σ ↦ and_congr_left fun _ ↦ (realize_iff_models_RCF R σ).symm

/-- **Tarski's decidability theorem for `(ℝ, +, *, -, 0, 1, ≤)`**: the set of Gödel codes of
first-order ordered-ring sentences true in `ℝ` is computable. -/
theorem computablePred_realize_code_real :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ComputablePred fun c : ℕ ↦
      ∃ σ : (Language.ring.sum Language.order).Sentence, ℝ ⊨ σ ∧ encodeSentence σ = c := by
  intro _ _
  exact computablePred_realize_code_of_isRealClosed ℝ

/-- Along any computably encoded family `f : α → (Language.ring.sum Language.order).Sentence`,
satisfaction `R ⊨ f a` in a real closed ordered field `R` is decidable (`ComputablePred`). -/
theorem computablePred_realize_of_computable_encode {α : Type*} [Primcodable α] (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    {f : α → (Language.ring.sum Language.order).Sentence}
    (hf : Computable fun a ↦ encodeSentence (f a)) :
    ComputablePred fun a ↦ R ⊨ f a := by
  have hdec : ComputablePred Theory.RCF.consequenceCodes := Theory.isDecidable_RCF
  obtain ⟨g, hg_comp, hg_eq⟩ := ComputablePred.computable_iff.mp hdec
  refine (ComputablePred.computable_iff.mpr
    ⟨fun a ↦ g (encodeSentence (f a)), hg_comp.comp hf, rfl⟩).of_eq fun a ↦ ?_
  have ha : Theory.RCF.consequenceCodes (encodeSentence (f a)) ↔
      (g (encodeSentence (f a)) : Prop) := by
    simp only [hg_eq]
  rw [← ha, Theory.consequenceCodes_encodeSentence_iff, realize_iff_models_RCF R (f a)]

/-- Along any computably encoded family `f : α → (Language.ring.sum Language.order).Sentence`,
first-order truth `ℝ ⊨ f a` in `(ℝ, +, *, -, 0, 1, ≤)` is decidable (`ComputablePred`). -/
theorem computablePred_realize_real_of_computable_encode {α : Type*} [Primcodable α]
    {f : α → (Language.ring.sum Language.order).Sentence}
    (hf : Computable fun a ↦ encodeSentence (f a)) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ComputablePred fun a ↦ ℝ ⊨ f a := by
  intro _ _
  exact computablePred_realize_of_computable_encode ℝ hf

/-! ### 4. Positive and Negative Separating Sentence Witnesses -/

private lemma sum_elim_snoc_finZero {α : Type*} (v : Empty → α) (w : Fin 0 → α) (x : α) :
    Sum.elim v (Fin.snoc w x) = Sum.elim Empty.elim ![x] := by
  ext y
  rcases y with e | i
  · exact e.elim
  · fin_cases i; rfl

/-- The ordered-ring sentence `∃ x, x * x = 1 + 1`. -/
def existsSqEqTwoSentence : (Language.ring.sum Language.order).Sentence :=
  ∃' (oringMulTerm (oringVarTerm 0) (oringVarTerm 0) ='
    oringAddTerm oringOneTerm oringOneTerm)

/-- Definitional formula for `existsSqEqTwoSentence`. -/
theorem existsSqEqTwoSentence_def :
    existsSqEqTwoSentence =
      ∃' (oringMulTerm (oringVarTerm 0) (oringVarTerm 0) ='
        oringAddTerm oringOneTerm oringOneTerm) := by
  rfl

/-- `ℝ` satisfies `∃ x, x * x = 1 + 1` (witnessed by `√2`). -/
theorem real_realize_existsSqEqTwoSentence :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ℝ ⊨ existsSqEqTwoSentence := by
  intro _ _
  rw [existsSqEqTwoSentence_def]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual]
  refine ⟨Real.sqrt 2, ?_⟩
  rw [sum_elim_snoc_finZero]
  simp only [realize_oringMulTerm, realize_oringVarTerm, realize_oringAddTerm,
    realize_oringOneTerm, Matrix.cons_val_zero]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The Gödel code of `existsSqEqTwoSentence` belongs to `Theory.RCF.consequenceCodes`. -/
theorem consequenceCodes_RCF_existsSqEqTwoSentence :
    Theory.RCF.consequenceCodes (encodeSentence existsSqEqTwoSentence) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  rw [Theory.consequenceCodes_encodeSentence_iff]
  exact (real_realize_iff_models_RCF existsSqEqTwoSentence).mp real_realize_existsSqEqTwoSentence

/-- The ordered-ring sentence `∃ x, x * x + 1 = 0`. -/
def existsSqAddOneEqZeroSentence : (Language.ring.sum Language.order).Sentence :=
  ∃' (oringAddTerm (oringMulTerm (oringVarTerm 0) (oringVarTerm 0)) oringOneTerm ='
    oringZeroTerm)

/-- Definitional formula for `existsSqAddOneEqZeroSentence`. -/
theorem existsSqAddOneEqZeroSentence_def :
    existsSqAddOneEqZeroSentence =
      ∃' (oringAddTerm (oringMulTerm (oringVarTerm 0) (oringVarTerm 0)) oringOneTerm ='
        oringZeroTerm) := by
  rfl

/-- `ℝ` refutes `∃ x, x * x + 1 = 0`. -/
theorem not_real_realize_existsSqAddOneEqZeroSentence :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ¬ ℝ ⊨ existsSqAddOneEqZeroSentence := by
  intro _ _
  rw [existsSqAddOneEqZeroSentence_def]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual]
  rintro ⟨x, hx⟩
  rw [sum_elim_snoc_finZero] at hx
  simp only [realize_oringAddTerm, realize_oringMulTerm, realize_oringVarTerm,
    realize_oringOneTerm, realize_oringZeroTerm, Matrix.cons_val_zero] at hx
  nlinarith

/-- The Gödel code of `existsSqAddOneEqZeroSentence` does not belong to
`Theory.RCF.consequenceCodes`. -/
theorem not_consequenceCodes_RCF_existsSqAddOneEqZeroSentence :
    ¬ Theory.RCF.consequenceCodes (encodeSentence existsSqAddOneEqZeroSentence) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  rw [Theory.consequenceCodes_encodeSentence_iff]
  exact (real_realize_iff_models_RCF existsSqAddOneEqZeroSentence).not.mp
    not_real_realize_existsSqAddOneEqZeroSentence

end OrderedRing

end FirstOrder
