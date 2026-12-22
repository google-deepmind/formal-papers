/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Arithmetic.PresburgerQE
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

import PaperLib.ModelTheory.Decidability.EffectiveProof
import Mathlib.Data.ZMod.Basic

/-!
# Decidability of Presburger Arithmetic and Executable Evaluation on `ℕ`

Equips `FirstOrder.Language.presburger` and `FirstOrder.Language.orderedPresburger` with canonical
`ComputableLanguage` instances, constructs executable Boolean evaluators for Presburger atoms,
quantifier-free formulas, and bounded formulas over `ℕ` via Cooper quantifier elimination,
establishes a deterministic recursively enumerable axiomatization
`computableOrderedPresburgerTheory` semantically equivalent to `orderedPresburgerTheory`, and
proves recursion-theoretic decidability (`Theory.IsDecidable`) of `orderedPresburgerTheory`,
`Language.orderedPresburger.completeTheory ℕ`, and `Language.presburger.completeTheory ℕ`,
together with concrete evaluation and separation witnesses. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `FirstOrder.Language.instComputableLanguagePresburger`,
  `FirstOrder.Language.instComputableLanguageOrderedPresburger`: canonical `ComputableLanguage`
  instances for `(0, 1, +)` and `(0, 1, +, ≤)`.
* `FirstOrder.OrderedPresburger.PresAtom.evalNat`, `FirstOrder.OrderedPresburger.PresQF.evalNat`,
  `FirstOrder.OrderedPresburger.evalBoundedFormulaNat`,
  `FirstOrder.Language.presburger.evalBoundedFormula`: executable Boolean evaluators on `ℕ`.
* `FirstOrder.OrderedPresburger.computableEuclideanDivSentence`,
  `FirstOrder.OrderedPresburger.computableOrderedPresburgerTheory`: deterministic Euclidean division
  sentence and recursively enumerable axiomatization of ordered Presburger arithmetic.

## Main results

* `FirstOrder.OrderedPresburger.PresAtom.evalNat_eq_true_iff`,
  `FirstOrder.OrderedPresburger.PresQF.evalNat_eq_true_iff`,
  `FirstOrder.OrderedPresburger.evalBoundedFormulaNat_eq_true_iff`,
  `FirstOrder.Language.presburger.evalBoundedFormula_eq_true_iff`: exact semantic equivalences
  for executable evaluation on `ℕ`.
* `FirstOrder.OrderedPresburger.models_computableOrderedPresburgerTheory_iff`,
  `FirstOrder.OrderedPresburger.computableOrderedPresburgerTheory_isComplete`,
  `FirstOrder.OrderedPresburger.computableOrderedPresburgerTheory_isRE`,
  `FirstOrder.OrderedPresburger.computableOrderedPresburgerTheory_isDecidable`,
  `FirstOrder.OrderedPresburger.orderedPresburgerTheory_isDecidable`,
  `FirstOrder.OrderedPresburger.completeTheory_nat_isDecidable`,
  `FirstOrder.OrderedPresburger.completeTheory_nat_isRE`: decidability of ordered Presburger
  arithmetic and `Th(ℕ, 0, 1, +, ≤)`.
* `FirstOrder.Language.presburger.completeTheory_nat_isDecidable`,
  `FirstOrder.Language.presburger.completeTheory_nat_isRE`,
  `FirstOrder.OrderedPresburger.not_isUndecidable_orderedPresburgerTheory`,
  `FirstOrder.Language.presburger.not_isUndecidable_completeTheory_nat`,
  `FirstOrder.Language.presburger.evalBoundedFormula_exists_double_four`,
  `FirstOrder.Language.presburger.evalBoundedFormula_exists_double_three`,
  `FirstOrder.Language.presburger.exists_decidable_and_undecidable_satisfiable_theory`:
  Presburger's decidability theorem for `Th(ℕ, 0, 1, +)` and concrete evaluation and separation
  witnesses.

## References

* M. Presburger, *On the completeness of a certain system of arithmetic of whole numbers in which
  addition occurs as the only operation* (1929; trans. D. Jacquette), Hist. Philos. Logic 12
  (1991), no. 2, 225–233, `doi:10.1080/014453409108837187`.
* D. C. Cooper, *Theorem proving in arithmetic without multiplication*, Machine Intelligence 7
  (1972), 91–99, Clarendon Press, Oxford, `Zbl 0258.68046`.
* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Elsevier, 2001,
  `doi:10.1016/c2009-0-22107-6`, `ISBN 9780122384523`.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, vol. 217, Springer,
  2002, `ISBN 9780387989600`.
* Łukasz Kamiński, *Definable sets in Skolem arithmetic*, arXiv:2510.02062 (2025) (source
  licensed under CC BY 4.0).

## Tags

Presburger arithmetic, quantifier elimination, decidability, recursively enumerable, model theory
-/

public section

namespace FirstOrder

/-! ### 1. Computable Language Structures for Presburger Signatures -/

namespace Language

/-- `Language.presburger` is a computable language encoding `(0, 1, +)` as `(0, 1, 2)`. -/
@[no_expose]
instance instComputableLanguagePresburger : ComputableLanguage Language.presburger where
  encodeFunc {n} f :=
    match n, f with
    | 0, .zero => 0
    | 0, .one => 1
    | 2, .add => 2
  encodeFunc_injective {n} f₁ f₂ h := by
    cases f₁ <;> cases f₂ <;> first | rfl | cases h
  encodeRel r := r.elim
  encodeRel_injective {n} r := r.elim
  computablePred_funcRange := by
    have hcheck : Primrec fun p : ℕ × ℕ ↦
        (decide (p.1 = 0) && (decide (p.2 = 0) || decide (p.2 = 1))) ||
          (decide (p.1 = 2) && decide (p.2 = 2)) :=
      Primrec.or.comp
        (Primrec.and.comp (Primrec.eq.decide.comp Primrec.fst (Primrec.const 0))
          (Primrec.or.comp (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))
            (Primrec.eq.decide.comp Primrec.snd (Primrec.const 1))))
        (Primrec.and.comp (Primrec.eq.decide.comp Primrec.fst (Primrec.const 2))
          (Primrec.eq.decide.comp Primrec.snd (Primrec.const 2)))
    refine (Computable.computablePred
      (p := fun p : ℕ × ℕ ↦
        ((decide (p.1 = 0) && (decide (p.2 = 0) || decide (p.2 = 1))) ||
          (decide (p.1 = 2) && decide (p.2 = 2))) = true)
      (hcheck.to_comp.of_eq fun _ ↦ by simp)).of_eq fun ⟨n, c⟩ ↦ ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.zero, rfl⟩
      · exact ⟨.one, rfl⟩
      · exact ⟨.add, rfl⟩
    · rintro ⟨f, hf⟩
      cases f <;> simp [← hf]
  computablePred_relRange :=
    (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ false = true)
      ((Computable.const false).of_eq fun _ ↦ by simp)).of_eq fun _ ↦ by
        simp only [Bool.false_eq_true, false_iff, not_exists]
        intro r; exact r.elim

/-- `Language.orderedPresburger` (`Language.presburger.sum Language.order`) is a computable
language. -/
instance instComputableLanguageOrderedPresburger :
    ComputableLanguage Language.orderedPresburger :=
  instComputableLanguageSum Language.presburger Language.order

end Language

/-! ### 2. Executable Tuple Evaluation on `ℕ` -/

namespace OrderedPresburger

open Language Structure BoundedFormula

namespace PresAtom

/-- Executable Boolean evaluation of a `PresAtom n` on a natural-number tuple `xs : Fin n → ℕ`. -/
@[expose]
def evalNat {n : ℕ} (a : PresAtom n) (xs : Fin n → ℕ) : Bool :=
  match a with
  | .le lhs rhs => decide (lhs.eval xs ≤ rhs.eval xs)
  | .congr modPred lhs rhs =>
      decide (lhs.eval xs % (modPred + 1) = rhs.eval xs % (modPred + 1))

/-- Definitional equation unfolding `PresAtom.evalNat`. -/
theorem evalNat_def {n : ℕ} (a : PresAtom n) (xs : Fin n → ℕ) :
    a.evalNat xs =
      match a with
      | .le lhs rhs => decide (lhs.eval xs ≤ rhs.eval xs)
      | .congr modPred lhs rhs =>
          decide (lhs.eval xs % (modPred + 1) = rhs.eval xs % (modPred + 1)) := rfl

@[simp, grind =] theorem evalNat_le {n : ℕ} (lhs rhs : LinExpr n) (xs : Fin n → ℕ) :
    (PresAtom.le lhs rhs).evalNat xs = decide (lhs.eval xs ≤ rhs.eval xs) := rfl

@[simp, grind =] theorem evalNat_congr {n : ℕ} (modPred : ℕ) (lhs rhs : LinExpr n)
    (xs : Fin n → ℕ) :
    (PresAtom.congr modPred lhs rhs).evalNat xs =
      decide (lhs.eval xs % (modPred + 1) = rhs.eval xs % (modPred + 1)) := rfl

/-- Executable evaluation `a.evalNat xs` agrees with semantic realization `a.Realize (M := ℕ) xs`.
-/
@[simp, grind =] theorem evalNat_eq_true_iff {n : ℕ} (a : PresAtom n) (xs : Fin n → ℕ) :
    a.evalNat xs = true ↔ a.Realize (M := ℕ) xs := by
  cases a with
  | le lhs rhs => simp [evalNat]
  | congr modPred lhs rhs =>
    simp only [evalNat_congr, decide_eq_true_eq, realize_congr]
    have hnat : ∀ k : ℕ,
        modAddMonoidHom (M := ℕ) (modPred + 1) k = (k : ZMod (modPred + 1)) := fun k ↦ by
      simpa only [Nat.cast_id] using modAddMonoidHom_natCast (M := ℕ) (modPred + 1) k
    rw [hnat, hnat]
    exact ⟨fun h ↦ by rw [← ZMod.natCast_mod (lhs.eval xs), ← ZMod.natCast_mod (rhs.eval xs), h],
      fun h ↦ by simpa only [ZMod.val_natCast] using congrArg ZMod.val h⟩

/-- Over zero variables (`n = 0`), `PresAtom.evalNat` coincides with `evalPresAtom0`. -/
@[simp, grind =] theorem evalNat_fin_zero (a : PresAtom 0) (xs : Fin 0 → ℕ) :
    a.evalNat xs = evalPresAtom0 a :=
  Bool.eq_iff_iff.mpr ((a.evalNat_eq_true_iff xs).trans
    (realize_presAtom0_iff_evalPresAtom0_eq_true (M := ℕ) a xs))

end PresAtom

namespace PresQF

/-- Executable Boolean evaluation of a quantifier-free Presburger formula `φ : PresQF n` on a
natural-number tuple `xs : Fin n → ℕ`. -/
@[expose]
def evalNat {n : ℕ} : PresQF n → (Fin n → ℕ) → Bool
  | .falsum, _ => false
  | .atom a, xs => a.evalNat xs
  | .not φ, xs => !(φ.evalNat xs)
  | .and φ ψ, xs => φ.evalNat xs && ψ.evalNat xs
  | .or φ ψ, xs => φ.evalNat xs || ψ.evalNat xs

/-- Definitional equation unfolding `PresQF.evalNat`. -/
theorem evalNat_def {n : ℕ} (φ : PresQF n) (xs : Fin n → ℕ) :
    φ.evalNat xs =
      match φ with
      | .falsum => false
      | .atom a => a.evalNat xs
      | .not ψ => !(ψ.evalNat xs)
      | .and ψ₁ ψ₂ => ψ₁.evalNat xs && ψ₂.evalNat xs
      | .or ψ₁ ψ₂ => ψ₁.evalNat xs || ψ₂.evalNat xs := by
  cases φ <;> rfl

@[simp, grind =] theorem evalNat_falsum {n : ℕ} (xs : Fin n → ℕ) :
    (PresQF.falsum : PresQF n).evalNat xs = false := rfl

@[simp, grind =] theorem evalNat_atom {n : ℕ} (a : PresAtom n) (xs : Fin n → ℕ) :
    (PresQF.atom a).evalNat xs = a.evalNat xs := rfl

@[simp, grind =] theorem evalNat_not {n : ℕ} (φ : PresQF n) (xs : Fin n → ℕ) :
    φ.not.evalNat xs = !(φ.evalNat xs) := rfl

@[simp, grind =] theorem evalNat_and {n : ℕ} (φ ψ : PresQF n) (xs : Fin n → ℕ) :
    (φ.and ψ).evalNat xs = (φ.evalNat xs && ψ.evalNat xs) := rfl

@[simp, grind =] theorem evalNat_or {n : ℕ} (φ ψ : PresQF n) (xs : Fin n → ℕ) :
    (φ.or ψ).evalNat xs = (φ.evalNat xs || ψ.evalNat xs) := rfl

/-- Executable evaluation `φ.evalNat xs` agrees with semantic realization `φ.Realize (M := ℕ) xs`.
-/
@[simp, grind =] theorem evalNat_eq_true_iff {n : ℕ} (φ : PresQF n) (xs : Fin n → ℕ) :
    φ.evalNat xs = true ↔ φ.Realize (M := ℕ) xs := by
  induction φ with
  | falsum => simp
  | atom a => simp
  | not _ ih => rw [evalNat_not, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, realize_not, ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Over zero variables (`n = 0`), `PresQF.evalNat` coincides with `evalPresQF0`. -/
@[simp, grind =] theorem evalNat_fin_zero (φ : PresQF 0) (xs : Fin 0 → ℕ) :
    φ.evalNat xs = evalPresQF0 φ :=
  Bool.eq_iff_iff.mpr ((φ.evalNat_eq_true_iff xs).trans
    (realize_presQF0_iff_evalPresQF0_eq_true (M := ℕ) φ xs))

end PresQF

/-- Executable Boolean evaluation of a bounded `Language.orderedPresburger`-formula on `ℕ` via
Cooper quantifier elimination `qeBoundedFormula`. -/
@[expose]
def evalBoundedFormulaNat {n : ℕ}
    (φ : Language.orderedPresburger.BoundedFormula Empty n) (xs : Fin n → ℕ) : Bool :=
  (qeBoundedFormula φ).evalNat xs

/-- Definitional equation unfolding `evalBoundedFormulaNat`. -/
theorem evalBoundedFormulaNat_def {n : ℕ}
    (φ : Language.orderedPresburger.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    evalBoundedFormulaNat φ xs = (qeBoundedFormula φ).evalNat xs := rfl

/-- `evalBoundedFormulaNat φ xs` decides semantic realization `φ.Realize (M := ℕ) Empty.elim xs`.
-/
@[simp, grind =] theorem evalBoundedFormulaNat_eq_true_iff {n : ℕ}
    (φ : Language.orderedPresburger.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    evalBoundedFormulaNat φ xs = true ↔ φ.Realize (M := ℕ) Empty.elim xs := by
  rw [evalBoundedFormulaNat_def, PresQF.evalNat_eq_true_iff, realize_qeBoundedFormula]

end OrderedPresburger

namespace Language.presburger

/-- Executable Boolean evaluation of a bounded `Language.presburger`-formula on `ℕ` via
translation to `Language.orderedPresburger` and Cooper quantifier elimination. -/
@[expose]
def evalBoundedFormula {n : ℕ}
    (φ : Language.presburger.BoundedFormula Empty n) (xs : Fin n → ℕ) : Bool :=
  OrderedPresburger.evalBoundedFormulaNat
    (Language.presburgerToOrderedPresburgerLHom.onBoundedFormula φ) xs

/-- Definitional equation unfolding `Language.presburger.evalBoundedFormula`. -/
theorem evalBoundedFormula_def {n : ℕ}
    (φ : Language.presburger.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    evalBoundedFormula φ xs =
      OrderedPresburger.evalBoundedFormulaNat
        (Language.presburgerToOrderedPresburgerLHom.onBoundedFormula φ) xs := rfl

/-- `Language.presburger.evalBoundedFormula φ xs` decides semantic realization
`φ.Realize (M := ℕ) Empty.elim xs`. -/
@[simp, grind =] theorem evalBoundedFormula_eq_true_iff {n : ℕ}
    (φ : Language.presburger.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    evalBoundedFormula φ xs = true ↔ φ.Realize (M := ℕ) Empty.elim xs := by
  rw [evalBoundedFormula_def, OrderedPresburger.evalBoundedFormulaNat_eq_true_iff,
    Language.LHom.realize_onBoundedFormula]

end Language.presburger

/-! ### 3. Deterministic RE Axiomatization and Decidability of Ordered Presburger Arithmetic -/

namespace OrderedPresburger

open Language Structure BoundedFormula

/-- Deterministic Euclidean division sentence `∀ x, ⋁_{r < d} ∃ q, x = d • q + r` built by
folding over `List.finRange d`, avoiding the noncomputable choice ordering of
`BoundedFormula.iSup`. -/
@[expose]
def computableEuclideanDivSentence (d : ℕ) : Language.orderedPresburger.Sentence :=
  ∀' (((List.finRange d).map fun r : Fin d ↦
    ∃' ((&0).bdEqual (d • &1 + (r.val : Language.orderedPresburger.Term _)))).foldr (· ⊔ ·) ⊥)

/-- Definitional equation unfolding `computableEuclideanDivSentence`. -/
theorem computableEuclideanDivSentence_def (d : ℕ) :
    computableEuclideanDivSentence d =
      ∀' (((List.finRange d).map fun r : Fin d ↦
        ∃' ((&0).bdEqual (d • &1 + (r.val : Language.orderedPresburger.Term _)))).foldr
          (· ⊔ ·) ⊥) := rfl

/-- Semantics of `computableEuclideanDivSentence d` in a compatible `AddMonoidWithOne` structure.
-/
@[simp, grind =] theorem realize_computableEuclideanDivSentence {M : Type*} [AddMonoidWithOne M]
    [LE M] [CompatibleOrderedPresburger M] (d : ℕ) :
    M ⊨ computableEuclideanDivSentence d ↔
      ∀ x : M, ∃ r : Fin d, ∃ q : M, x = d • q + (r.val : M) := by
  simp [computableEuclideanDivSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_foldr_sup, Fin.snoc]

/-- Deterministic axiomatization of ordered Presburger arithmetic obtained from
`orderedPresburgerTheory` by using `computableEuclideanDivSentence` for the Euclidean division
scheme. -/
@[expose]
def computableOrderedPresburgerTheory : Language.orderedPresburger.Theory :=
  Language.orderedPresburger.linearOrderTheory ∪
    {addAssocSentence, addCommSentence, addZeroSentence, zeroNeOneSentence,
      addLtAddRightSentence, leIffExistsAddSentence, discreteSentence} ∪
    (computableEuclideanDivSentence '' {d : ℕ | 1 ≤ d})

/-- Definitional equation unfolding `computableOrderedPresburgerTheory`. -/
theorem computableOrderedPresburgerTheory_def :
    computableOrderedPresburgerTheory =
      Language.orderedPresburger.linearOrderTheory ∪
        {addAssocSentence, addCommSentence, addZeroSentence, zeroNeOneSentence,
          addLtAddRightSentence, leIffExistsAddSentence, discreteSentence} ∪
        (computableEuclideanDivSentence '' {d : ℕ | 1 ≤ d}) := rfl

@[instance_reducible]
private def addCommMonoidWithOneOfBasicAxioms (M : Type*) [Zero M] [One M] [Add M] [LE M]
    [CompatibleOrderedPresburger M]
    (hassoc : M ⊨ addAssocSentence) (hcomm : M ⊨ addCommSentence)
    (hzero : M ⊨ addZeroSentence) : AddCommMonoidWithOne M where
  add_assoc := realize_addAssocSentence.mp hassoc
  zero_add x := (realize_addCommSentence.mp hcomm 0 x).trans (realize_addZeroSentence.mp hzero x)
  add_zero := realize_addZeroSentence.mp hzero
  add_comm := realize_addCommSentence.mp hcomm
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  natCast := Nat.unaryCast
  natCast_zero := rfl
  natCast_succ _ := rfl

/-- `computableOrderedPresburgerTheory` and `orderedPresburgerTheory` have the exact same models
across all `Language.orderedPresburger`-structures. -/
theorem models_computableOrderedPresburgerTheory_iff (M : Type*)
    [Language.orderedPresburger.Structure M] :
    M ⊨ computableOrderedPresburgerTheory ↔ M ⊨ orderedPresburgerTheory := by
  let instZero := zeroOfStructure M
  let instOne := oneOfStructure M
  let instAdd := addOfStructure M
  let instLE := leOfStructure M
  let instCompat := compatibleOrderedPresburgerOfStructure M
  simp only [computableOrderedPresburgerTheory_def, orderedPresburgerTheory_def,
    Theory.model_union_iff]
  refine and_congr_right fun ⟨_, hbasic⟩ ↦ ?_
  let instAddCommMonoidWithOne : AddCommMonoidWithOne M := addCommMonoidWithOneOfBasicAxioms M
    (hbasic.realize_of_mem _ (by simp)) (hbasic.realize_of_mem _ (by simp))
    (hbasic.realize_of_mem _ (by simp))
  simp only [Theory.model_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, realize_computableEuclideanDivSentence, realize_euclideanDivSentence]

/-- `computableOrderedPresburgerTheory` and `orderedPresburgerTheory` have the exact same semantic
consequences. -/
theorem models_sentence_computableOrderedPresburgerTheory_iff
    (σ : Language.orderedPresburger.Sentence) :
    computableOrderedPresburgerTheory ⊨ᵇ σ ↔ orderedPresburgerTheory ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  exact ⟨fun h M ↦
      have instM : M ⊨ computableOrderedPresburgerTheory :=
        (models_computableOrderedPresburgerTheory_iff M).mpr M.is_model
      h (Theory.ModelType.of computableOrderedPresburgerTheory M),
    fun h M ↦
      have instM : M ⊨ orderedPresburgerTheory :=
        (models_computableOrderedPresburgerTheory_iff M).mp M.is_model
      h (Theory.ModelType.of orderedPresburgerTheory M)⟩

/-- `computableOrderedPresburgerTheory` is a complete first-order theory. -/
theorem computableOrderedPresburgerTheory_isComplete :
    computableOrderedPresburgerTheory.IsComplete :=
  (Theory.isComplete_congr models_sentence_computableOrderedPresburgerTheory_iff).mpr
    orderedPresburgerTheory_isComplete

private def zeroTermCode : ℕ :=
  funcCode 0 (ComputableLanguage.encodeFunc (L := Language.orderedPresburger) zeroFunc)
    (Encodable.encode ([] : List ℕ))

private def oneTermCode : ℕ :=
  funcCode 0 (ComputableLanguage.encodeFunc (L := Language.orderedPresburger) oneFunc)
    (Encodable.encode ([] : List ℕ))

private def addTermCode (a b : ℕ) : ℕ :=
  funcCode 2 (ComputableLanguage.encodeFunc (L := Language.orderedPresburger) addFunc)
    (Encodable.encode [a, b])

private def natCastTermCode (r : ℕ) : ℕ :=
  (fun c ↦ addTermCode c oneTermCode)^[r] zeroTermCode

private def nsmulTermCode (tCode d : ℕ) : ℕ :=
  (fun c ↦ addTermCode c tCode)^[d] zeroTermCode

private def divSentCode (d : ℕ) : ℕ :=
  let v0 : ℕ := encodeTerm (&0 : Language.orderedPresburger.Term (Empty ⊕ Fin 2))
  let v1 : ℕ := encodeTerm (&1 : Language.orderedPresburger.Term (Empty ⊕ Fin 2))
  allCode (((List.range d).map fun r ↦
    exCode (equalCode v0 (addTermCode (nsmulTermCode v1 d) (natCastTermCode r)))).foldr
      orCode falsumCode)

private lemma encodeTerm_zero_eq {k : ℕ} :
    encodeTerm (0 : Language.orderedPresburger.Term (Empty ⊕ Fin k)) = zeroTermCode := by
  rw [zero_def, Constants.term, encodeTerm_func, zeroTermCode]; rfl

private lemma encodeTerm_one_eq {k : ℕ} :
    encodeTerm (1 : Language.orderedPresburger.Term (Empty ⊕ Fin k)) = oneTermCode := by
  rw [one_def, Constants.term, encodeTerm_func, oneTermCode]; rfl

private lemma encodeTerm_add_eq {k : ℕ}
    (t₁ t₂ : Language.orderedPresburger.Term (Empty ⊕ Fin k)) :
    encodeTerm (t₁ + t₂) = addTermCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [add_def, Functions.apply₂, encodeTerm_func, addTermCode]; congr 1

private lemma encodeTerm_natCast_eq {k : ℕ} (r : ℕ) :
    encodeTerm (r : Language.orderedPresburger.Term (Empty ⊕ Fin k)) = natCastTermCode r := by
  induction r with
  | zero => exact encodeTerm_zero_eq
  | succ r ih =>
    rw [natCast_succ, encodeTerm_add_eq, ih, encodeTerm_one_eq]
    exact (Function.iterate_succ_apply' (fun c ↦ addTermCode c oneTermCode) r zeroTermCode).symm

private lemma encodeTerm_nsmul_eq {k : ℕ} (d : ℕ)
    (t : Language.orderedPresburger.Term (Empty ⊕ Fin k)) :
    encodeTerm (d • t) = nsmulTermCode (encodeTerm t) d := by
  induction d with
  | zero => exact encodeTerm_zero_eq
  | succ d ih =>
    rw [succ_nsmul, encodeTerm_add_eq, ih]
    exact (Function.iterate_succ_apply' (fun c ↦ addTermCode c (encodeTerm t)) d zeroTermCode).symm

private lemma encodeBoundedFormula_foldr_sup {k : ℕ}
    (l : List (Language.orderedPresburger.BoundedFormula Empty k)) :
    encodeBoundedFormula (l.foldr (· ⊔ ·) ⊥) =
      (l.map encodeBoundedFormula).foldr orCode falsumCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, List.map_cons, encodeBoundedFormula_sup, ih]

private lemma encodeSentence_computableEuclideanDiv_eq (d : ℕ) :
    encodeSentence (computableEuclideanDivSentence d) = divSentCode d := by
  rw [computableEuclideanDivSentence_def, encodeSentence_def, encodeFormula_def,
    encodeBoundedFormula_all, encodeBoundedFormula_foldr_sup, divSentCode]
  apply congrArg allCode
  apply congrArg (List.foldr orCode falsumCode)
  have hfin : (List.finRange d).map Fin.val = List.range d :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.map_map, List.map_map]
  refine List.map_congr_left fun r _ ↦ ?_
  simp only [Function.comp_apply, encodeBoundedFormula_ex, encodeBoundedFormula_bdEqual,
    encodeTerm_add_eq, encodeTerm_nsmul_eq, encodeTerm_natCast_eq]

private lemma primrec_divSentCode : Primrec divSentCode := by
  set cAdd : ℕ := ComputableLanguage.encodeFunc (L := Language.orderedPresburger) addFunc
  set v0 : ℕ := encodeTerm (&0 : Language.orderedPresburger.Term (Empty ⊕ Fin 2))
  set v1 : ℕ := encodeTerm (&1 : Language.orderedPresburger.Term (Empty ⊕ Fin 2))
  have hlist2 : Primrec fun p : ℕ × ℕ ↦ [p.1, p.2] :=
    Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ)))
  have hadd : Primrec₂ addTermCode :=
    (primrec_funcCode.comp
      ((Primrec.const (2, cAdd)).pair (Primrec.encode.comp hlist2))).to₂
  have hcast : Primrec natCastTermCode :=
    Primrec.nat_iterate Primrec.id (Primrec.const zeroTermCode)
      (hadd.comp Primrec.snd (Primrec.const oneTermCode)).to₂
  have hmul : Primrec fun d : ℕ ↦ nsmulTermCode v1 d :=
    Primrec.nat_iterate Primrec.id (Primrec.const zeroTermCode)
      (hadd.comp Primrec.snd (Primrec.const v1)).to₂
  have hdisj : Primrec₂ fun d r : ℕ ↦
      exCode (equalCode v0 (addTermCode (nsmulTermCode v1 d) (natCastTermCode r))) :=
    (primrec_exCode.comp (primrec₂_equalCode.comp (Primrec.const v0)
      (hadd.comp (hmul.comp Primrec.fst) (hcast.comp Primrec.snd)))).to₂
  have hmap := Primrec.list_map Primrec.list_range hdisj
  have hfold := Primrec.list_foldr hmap (Primrec.const falsumCode)
    (primrec₂_orCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact primrec_allCode.comp hfold

/-- The deterministic axiomatization `computableOrderedPresburgerTheory` is recursively enumerable.
-/
theorem computableOrderedPresburgerTheory_isRE : computableOrderedPresburgerTheory.IsRE := by
  have hlin : Language.orderedPresburger.linearOrderTheory.Finite :=
    (((Set.finite_singleton _).insert _).insert _).insert _
  have hfin : (Language.orderedPresburger.linearOrderTheory ∪
      {addAssocSentence, addCommSentence, addZeroSentence, zeroNeOneSentence,
        addLtAddRightSentence, leIffExistsAddSentence, discreteSentence}).Finite :=
    hlin.union (Set.toFinite _)
  have hrange : (computableEuclideanDivSentence '' {d : ℕ | 1 ≤ d}) =
      Set.range (fun n : ℕ ↦ computableEuclideanDivSentence (n + 1)) := by
    ext σ
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨d, hd, hEq⟩ ↦ ⟨d - 1, by rwa [Nat.sub_add_cancel hd]⟩,
      fun ⟨n, hEq⟩ ↦ ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hEq⟩⟩
  rw [computableOrderedPresburgerTheory_def, hrange]
  exact Theory.IsRE.union (Theory.IsRE.of_finite hfin)
    (Theory.IsRE.of_computable_range
      ((primrec_divSentCode.comp Primrec.succ).to_comp.of_eq fun n ↦
        (encodeSentence_computableEuclideanDiv_eq (n + 1)).symm))

/-- `computableOrderedPresburgerTheory` is decidable by Post's theorem. -/
theorem computableOrderedPresburgerTheory_isDecidable :
    computableOrderedPresburgerTheory.IsDecidable :=
  Theory.isDecidable_of_isComplete_of_isRE
    computableOrderedPresburgerTheory_isComplete
    computableOrderedPresburgerTheory_isRE

/-- **Decidability of Ordered Presburger Arithmetic**: `orderedPresburgerTheory` (`Pr_≤`) is
decidable. -/
theorem orderedPresburgerTheory_isDecidable : orderedPresburgerTheory.IsDecidable :=
  (Theory.isDecidable_congr models_sentence_computableOrderedPresburgerTheory_iff).mp
    computableOrderedPresburgerTheory_isDecidable

/-- A sentence of `Language.orderedPresburger` is entailed by `orderedPresburgerTheory` if and only
if it belongs to `Language.orderedPresburger.completeTheory ℕ`. -/
theorem models_orderedPresburgerTheory_iff_mem_completeTheory_nat
    (σ : Language.orderedPresburger.Sentence) :
    orderedPresburgerTheory ⊨ᵇ σ ↔ σ ∈ Language.orderedPresburger.completeTheory ℕ := by
  constructor
  · exact fun h ↦ Language.mem_completeTheory.mpr (h.realize_sentence ℕ)
  · intro hσ
    rcases orderedPresburgerTheory_isComplete.2 σ with h | hnot
    · exact h
    · have hfalse : ¬ (ℕ ⊨ σ) := by
        have hn := hnot.realize_sentence ℕ
        simpa only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not] using hn
      exact (hfalse (Language.mem_completeTheory.mp hσ)).elim

/-- **Decidability of `Th(ℕ, 0, 1, +, ≤)`**: the complete theory of `ℕ` in
`Language.orderedPresburger` is decidable. -/
theorem completeTheory_nat_isDecidable :
    (Language.orderedPresburger.completeTheory ℕ).IsDecidable :=
  (Theory.isDecidable_congr fun σ ↦
    (models_orderedPresburgerTheory_iff_mem_completeTheory_nat σ).trans
      ((Theory.completeTheory_isDeductivelyClosed ℕ).models_iff_mem σ).symm).mp
    orderedPresburgerTheory_isDecidable

/-- The complete theory `Language.orderedPresburger.completeTheory ℕ` is recursively enumerable. -/
theorem completeTheory_nat_isRE : (Language.orderedPresburger.completeTheory ℕ).IsRE :=
  completeTheory_nat_isDecidable.isRE_of_isDeductivelyClosed
    (Theory.completeTheory_isDeductivelyClosed ℕ)

/-- Concrete non-vacuity witness: `orderedPresburgerTheory` is not undecidable. -/
theorem not_isUndecidable_orderedPresburgerTheory : ¬ orderedPresburgerTheory.IsUndecidable :=
  not_not.mpr orderedPresburgerTheory_isDecidable

end OrderedPresburger

/-! ### 4. Decidability of Presburger Arithmetic and Concrete Witnesses -/

namespace Language.presburger

open FirstOrder

/-- **Presburger's Theorem**: the complete theory `Language.presburger.completeTheory ℕ` of
`(ℕ, 0, 1, +)` is decidable. -/
theorem completeTheory_nat_isDecidable :
    (Language.presburger.completeTheory ℕ).IsDecidable := by
  set pZero : ℕ := ComputableLanguage.encodeFunc (L := Language.presburger) presburgerFunc.zero
  set cZero : ℕ :=
    ComputableLanguage.encodeFunc (L := Language.orderedPresburger) OrderedPresburger.zeroFunc
  set cOne : ℕ :=
    ComputableLanguage.encodeFunc (L := Language.orderedPresburger) OrderedPresburger.oneFunc
  set cAdd : ℕ :=
    ComputableLanguage.encodeFunc (L := Language.orderedPresburger) OrderedPresburger.addFunc
  let gf : ℕ → ℕ → ℕ := fun n c ↦ if n = 0 then (if c = pZero then cZero else cOne) else cAdd
  have hgf : Primrec₂ gf :=
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const pZero))
        (Primrec.const cZero) (Primrec.const cOne))
      (Primrec.const cAdd)).to₂
  refine Theory.isDecidable_of_lhom Language.presburgerToOrderedPresburgerLHom
    gf (fun _ _ ↦ 0) hgf (Primrec₂.const 0) ?_ (fun r ↦ r.elim) ?_
    OrderedPresburger.completeTheory_nat_isDecidable
  · intro n f
    cases f with
    | zero => simp only [gf, ↓reduceIte, pZero, cZero, presburgerToOrderedPresburgerLHom_def]; rfl
    | one =>
      have hne : ComputableLanguage.encodeFunc (L := Language.presburger) presburgerFunc.one ≠
          pZero := fun h ↦ by cases ComputableLanguage.encodeFunc_injective h
      simp only [gf, ↓reduceIte, hne, cOne, presburgerToOrderedPresburgerLHom_def]; rfl
    | add =>
      simp only [gf, Nat.reduceEqDiff, ↓reduceIte, cAdd, presburgerToOrderedPresburgerLHom_def]
      rfl
  · intro σ
    rw [(Theory.completeTheory_isDeductivelyClosed ℕ).models_iff_mem,
      (Theory.completeTheory_isDeductivelyClosed ℕ).models_iff_mem,
      Language.mem_completeTheory, Language.mem_completeTheory,
      Language.LHom.realize_onSentence]

/-- The complete theory `Language.presburger.completeTheory ℕ` is recursively enumerable. -/
theorem completeTheory_nat_isRE : (Language.presburger.completeTheory ℕ).IsRE :=
  completeTheory_nat_isDecidable.isRE_of_isDeductivelyClosed
    (Theory.completeTheory_isDeductivelyClosed ℕ)

/-- Concrete non-vacuity witness: `Language.presburger.completeTheory ℕ` is not undecidable. -/
theorem not_isUndecidable_completeTheory_nat :
    ¬ (Language.presburger.completeTheory ℕ).IsUndecidable :=
  not_not.mpr completeTheory_nat_isDecidable

/-- Concrete executable evaluation witness: the existential evenness formula `∃ y, x = y + y`
evaluates to `true` at `x = 4`. -/
theorem evalBoundedFormula_exists_double_four :
    Language.presburger.evalBoundedFormula
      (∃' ((&0 : Language.presburger.Term (Empty ⊕ Fin 2)) =' (&1 + &1))) ![4] = true := by
  rw [evalBoundedFormula_eq_true_iff]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_add,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  exact ⟨2, rfl⟩

/-- Concrete executable evaluation witness: the existential evenness formula `∃ y, x = y + y`
evaluates to `false` at `x = 3`. -/
theorem evalBoundedFormula_exists_double_three :
    Language.presburger.evalBoundedFormula
      (∃' ((&0 : Language.presburger.Term (Empty ⊕ Fin 2)) =' (&1 + &1))) ![3] = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [evalBoundedFormula_eq_true_iff] at h
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_add,
    Function.comp_apply, Term.realize_var, Sum.elim_inr] at h
  rcases h with ⟨y, hy⟩
  have hy' : 3 = y + y := by simpa [Fin.snoc] using hy
  omega

/-- Separation witness over `Language.presburger`: there exist both a satisfiable decidable theory
(`Language.presburger.completeTheory ℕ`) and a satisfiable undecidable theory. -/
theorem exists_decidable_and_undecidable_satisfiable_theory :
    (∃ T : Language.presburger.Theory, T.IsSatisfiable ∧ T.IsDecidable) ∧
    (∃ T : Language.presburger.Theory, T.IsSatisfiable ∧ T.IsUndecidable) :=
  ⟨⟨Language.presburger.completeTheory ℕ, Theory.Model.isSatisfiable ℕ,
      completeTheory_nat_isDecidable⟩,
    Theory.exists_isSatisfiable_isUndecidable Language.presburger⟩

end Language.presburger

end FirstOrder
