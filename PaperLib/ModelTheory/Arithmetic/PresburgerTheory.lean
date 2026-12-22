module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
public import Mathlib.ModelTheory.Order

import Mathlib.Data.ZMod.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability

/-!
# Ordered Presburger Arithmetic, Modular Residues, and Semilinear Definability

This module develops the ordered additive signature `FirstOrder.Language.orderedPresburger`
(`(0, 1, +, ≤)`) of cardinality `4`, compatible structures
(`FirstOrder.OrderedPresburger.CompatibleOrderedPresburger`), the theory
`FirstOrder.OrderedPresburger.orderedPresburgerTheory` (`Pr_≤`), algebraic recovery, unique
Euclidean division, modular residue homomorphisms `M →+ ZMod d` on models, and explicit `≤`
elimination over `ℕ` yielding semilinearity, ultimate periodicity, and undefinability of
multiplication, squares, and primes.

## Main declarations

- `FirstOrder.Language.orderedPresburger`, `FirstOrder.card_orderedPresburger`,
  `FirstOrder.Language.presburgerToOrderedPresburgerLHom`: ordered Presburger signature
  `(0, 1, +, ≤)` of cardinality `4` and injective language map from `Language.presburger`.
- `FirstOrder.OrderedPresburger.CompatibleOrderedPresburger`,
  `FirstOrder.OrderedPresburger.compatibleOrderedPresburgerOf`,
  `FirstOrder.OrderedPresburger.instCompatibleOrderedPresburgerNat`,
  `FirstOrder.OrderedPresburger.swappedNatStructure`: compatibility class inducing
  `OrderedStructure` and `IsExpansionOn`, standard constructor, global `ℕ` instance, and
  non-compatible `ℕ` witness.
- `FirstOrder.OrderedPresburger.euclideanDivSentence`,
  `FirstOrder.OrderedPresburger.orderedPresburgerTheory`, `Nat.models_orderedPresburgerTheory`,
  `FirstOrder.OrderedPresburger.not_models_orderedPresburgerTheory_nnrat`: axiom sentences, theory
  `Pr_≤`, soundness on `ℕ`, and negative witness on `ℚ≥0`.
- `FirstOrder.OrderedPresburger.addCommMonoidWithOneOfModels`,
  `FirstOrder.OrderedPresburger.existsUnique_div_mod`, `FirstOrder.OrderedPresburger.divMod`,
  `FirstOrder.OrderedPresburger.quotient`, `FirstOrder.OrderedPresburger.remainder`,
  `FirstOrder.OrderedPresburger.modAddMonoidHom`,
  `FirstOrder.OrderedPresburger.modAddMonoidHom_eq_zero_iff`: algebraic recovery, unique Euclidean
  division, and bundled modular residue homomorphisms `M →+ ZMod d`.
- `FirstOrder.OrderedPresburger.elimOrderTerm`,
  `FirstOrder.OrderedPresburger.elimOrderBoundedFormula`,
  `FirstOrder.OrderedPresburger.realize_elimOrderBoundedFormula`,
  `FirstOrder.OrderedPresburger.definable_orderedPresburger_iff_definable_presburger`,
  `FirstOrder.OrderedPresburger.definable_orderedPresburger_iff_isSemilinearSet`,
  `FirstOrder.OrderedPresburger.definable₁_orderedPresburger_iff_ultimately_periodic`,
  `FirstOrder.OrderedPresburger.mul_not_definable_orderedPresburger`,
  `FirstOrder.OrderedPresburger.squares_not_definable₁_orderedPresburger`,
  `FirstOrder.OrderedPresburger.primes_not_definable₁_orderedPresburger`: explicit elimination of
  `≤` over `ℕ`, semilinear and ultimate-periodicity characterizations, and undefinability results.
-/

@[expose] public section

namespace FirstOrder

/-! ### 1. Ordered Presburger Signature, Terms, Compatibility, and Theory `Pr_≤` -/

namespace Language

/-- The first-order language of ordered Presburger arithmetic `(0, 1, +, ≤)`. -/
def orderedPresburger : Language := Language.sum Language.presburger Language.order

/-- Definitional equation unfolding `Language.orderedPresburger`. -/
theorem orderedPresburger_def :
    Language.orderedPresburger = Language.sum Language.presburger Language.order := rfl

/-- `Language.orderedPresburger` is an ordered first-order language via `Language.order`. -/
instance instIsOrderedOrderedPresburger :
    Language.IsOrdered Language.orderedPresburger :=
  inferInstanceAs (Language.IsOrdered (Language.sum Language.presburger Language.order))

/-- Explicit equivalence enumerating the four symbols `(0, 1, +, ≤)` of
`Language.orderedPresburger`. -/
def orderedPresburgerSymbolsEquivFin4 : Language.orderedPresburger.Symbols ≃ Fin 4 where
  toFun
    | Sum.inl ⟨0, Sum.inl .zero⟩ => 0 | Sum.inl ⟨0, Sum.inl .one⟩ => 1
    | Sum.inl ⟨2, Sum.inl .add⟩ => 2 | Sum.inl ⟨_, Sum.inr f⟩ => isEmptyElim f
    | Sum.inr ⟨_, Sum.inl r⟩ => isEmptyElim r | Sum.inr ⟨2, Sum.inr .le⟩ => 3
  invFun
    | 0 => Sum.inl ⟨0, Sum.inl .zero⟩ | 1 => Sum.inl ⟨0, Sum.inl .one⟩
    | 2 => Sum.inl ⟨2, Sum.inl .add⟩ | 3 => Sum.inr ⟨2, Sum.inr .le⟩
  left_inv
    | Sum.inl ⟨0, Sum.inl .zero⟩ => rfl | Sum.inl ⟨0, Sum.inl .one⟩ => rfl
    | Sum.inl ⟨2, Sum.inl .add⟩ => rfl | Sum.inl ⟨_, Sum.inr f⟩ => isEmptyElim f
    | Sum.inr ⟨_, Sum.inl r⟩ => isEmptyElim r | Sum.inr ⟨2, Sum.inr .le⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

namespace orderedPresburger

/-- Finite enumeration of the symbol set of `Language.orderedPresburger`. -/
instance instFintypeSymbols : Fintype Language.orderedPresburger.Symbols :=
  Fintype.ofEquiv (Fin 4) Language.orderedPresburgerSymbolsEquivFin4.symm

end orderedPresburger

end Language

/-- The symbol cardinality of `Language.orderedPresburger` is `4`. -/
@[simp, grind =] theorem card_orderedPresburger : Language.orderedPresburger.card = 4 := by
  have h := Fintype.card_congr Language.orderedPresburgerSymbolsEquivFin4
  rw [Language.card, Cardinal.mk_fintype, h]; rfl

namespace Language

/-- Canonical language homomorphism embedding `Language.presburger` into
`Language.orderedPresburger` as the left summand. -/
def presburgerToOrderedPresburgerLHom :
    Language.presburger →ᴸ Language.orderedPresburger := Language.LHom.sumInl

/-- Definitional equation unfolding `Language.presburgerToOrderedPresburgerLHom`. -/
theorem presburgerToOrderedPresburgerLHom_def :
    Language.presburgerToOrderedPresburgerLHom = Language.LHom.sumInl := rfl

/-- `Language.presburgerToOrderedPresburgerLHom` is injective on function and relation symbols. -/
theorem presburgerToOrderedPresburgerLHom_injective :
    Language.presburgerToOrderedPresburgerLHom.Injective := Language.LHom.sumInl_injective

end Language

namespace OrderedPresburger

open Language Structure BoundedFormula

/-- The nullary constant symbol `0` in `Language.orderedPresburger`. -/
abbrev zeroFunc : Language.orderedPresburger.Functions 0 :=
  Sum.inl (presburgerFunc.zero : Language.presburger.Functions 0)

/-- The nullary constant symbol `1` in `Language.orderedPresburger`. -/
abbrev oneFunc : Language.orderedPresburger.Functions 0 :=
  Sum.inl (presburgerFunc.one : Language.presburger.Functions 0)

/-- The binary function symbol `+` in `Language.orderedPresburger`. -/
abbrev addFunc : Language.orderedPresburger.Functions 2 :=
  Sum.inl (presburgerFunc.add : Language.presburger.Functions 2)

/-- Zero term `0` in `Language.orderedPresburger.Term α`. -/
instance instZeroTerm {α : Type*} : Zero (Language.orderedPresburger.Term α) :=
  ⟨Constants.term zeroFunc⟩

/-- Definitional equation for the zero term in `Language.orderedPresburger.Term α`. -/
theorem zero_def (α : Type*) :
    (0 : Language.orderedPresburger.Term α) = Constants.term zeroFunc := rfl

/-- Unit term `1` in `Language.orderedPresburger.Term α`. -/
instance instOneTerm {α : Type*} : One (Language.orderedPresburger.Term α) :=
  ⟨Constants.term oneFunc⟩

/-- Definitional equation for the unit term in `Language.orderedPresburger.Term α`. -/
theorem one_def (α : Type*) :
    (1 : Language.orderedPresburger.Term α) = Constants.term oneFunc := rfl

/-- Binary addition of terms in `Language.orderedPresburger.Term α`. -/
instance instAddTerm {α : Type*} : Add (Language.orderedPresburger.Term α) := ⟨addFunc.apply₂⟩

/-- Definitional equation for addition of `Language.orderedPresburger`-terms. -/
theorem add_def {α : Type*} (t₁ t₂ : Language.orderedPresburger.Term α) :
    t₁ + t₂ = addFunc.apply₂ t₁ t₂ := rfl

/-- Unary natural-number numeral terms in `Language.orderedPresburger.Term α`. -/
instance instNatCastTerm {α : Type*} : NatCast (Language.orderedPresburger.Term α) :=
  ⟨Nat.unaryCast⟩

/-- Definitional equation for natural-number numeral casts in
`Language.orderedPresburger.Term α`. -/
theorem natCast_def {α : Type*} (n : ℕ) :
    (n : Language.orderedPresburger.Term α) = Nat.unaryCast n := rfl

/-- The numeral cast of `0` in `Language.orderedPresburger.Term α` is `0`. -/
@[simp, norm_cast, grind =] theorem natCast_zero {α : Type*} :
    ((0 : ℕ) : Language.orderedPresburger.Term α) = 0 := rfl

/-- The numeral cast of `n + 1` in `Language.orderedPresburger.Term α` is
`(n : Language.orderedPresburger.Term α) + 1`. -/
@[simp, norm_cast, grind =] theorem natCast_succ {α : Type*} (n : ℕ) :
    ((n + 1 : ℕ) : Language.orderedPresburger.Term α) = (n : _) + 1 := rfl

/-- Iterated addition `n • t` of a term in `Language.orderedPresburger.Term α`. -/
instance instSMulNatTerm {α : Type*} : SMul ℕ (Language.orderedPresburger.Term α) := ⟨nsmulRec⟩

/-- Definitional equation for `ℕ`-scalar multiplication of `Language.orderedPresburger`-terms. -/
theorem nsmul_def {α : Type*} (n : ℕ) (t : Language.orderedPresburger.Term α) :
    n • t = nsmulRec n t := rfl

/-- Scalar multiplication by `0` sends any `Language.orderedPresburger`-term to `0`. -/
@[simp, grind =] theorem zero_nsmul {α : Type*} (t : Language.orderedPresburger.Term α) :
    (0 : ℕ) • t = 0 := rfl

/-- Recursive step for `ℕ`-scalar multiplication of `Language.orderedPresburger`-terms. -/
@[simp, grind =] theorem succ_nsmul {α : Type*} (n : ℕ) (t : Language.orderedPresburger.Term α) :
    (n + 1) • t = n • t + t := rfl

/-- `presburgerToOrderedPresburgerLHom.onTerm` preserves the zero term `0`. -/
@[simp, grind =] theorem onTerm_presburger_zero {α : Type*} :
    Language.presburgerToOrderedPresburgerLHom.onTerm (0 : Language.presburger.Term α) = 0 := by
  change (Term.func zeroFunc fun i ↦ _) = Term.func zeroFunc default
  exact congr rfl (Subsingleton.elim _ _)

/-- `presburgerToOrderedPresburgerLHom.onTerm` preserves the unit term `1`. -/
@[simp, grind =] theorem onTerm_presburger_one {α : Type*} :
    Language.presburgerToOrderedPresburgerLHom.onTerm (1 : Language.presburger.Term α) = 1 := by
  change (Term.func oneFunc fun i ↦ _) = Term.func oneFunc default
  exact congr rfl (Subsingleton.elim _ _)

/-- `presburgerToOrderedPresburgerLHom.onTerm` preserves term addition `+`. -/
@[simp, grind =] theorem onTerm_presburger_add {α : Type*} (t₁ t₂ : Language.presburger.Term α) :
    Language.presburgerToOrderedPresburgerLHom.onTerm (t₁ + t₂) =
      Language.presburgerToOrderedPresburgerLHom.onTerm t₁ +
        Language.presburgerToOrderedPresburgerLHom.onTerm t₂ := by
  let g := Language.presburgerToOrderedPresburgerLHom
  change (Term.func addFunc fun i ↦ g.onTerm (![t₁, t₂] i)) =
    Term.func addFunc ![g.onTerm t₁, g.onTerm t₂]
  exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)

/-- `presburgerToOrderedPresburgerLHom.onTerm` preserves natural-number numeral casts. -/
@[simp, grind =] theorem onTerm_presburger_natCast {α : Type*} (n : ℕ) :
    Language.presburgerToOrderedPresburgerLHom.onTerm (n : Language.presburger.Term α) = n := by
  induction n with | zero => exact onTerm_presburger_zero | succ _ ih => simp [ih]

/-- `presburgerToOrderedPresburgerLHom.onTerm` preserves `ℕ`-scalar multiplication of terms. -/
@[simp, grind =] theorem onTerm_presburger_nsmul {α : Type*} (n : ℕ)
    (t : Language.presburger.Term α) :
    Language.presburgerToOrderedPresburgerLHom.onTerm (n • t) =
      n • Language.presburgerToOrderedPresburgerLHom.onTerm t := by
  induction n with | zero => exact onTerm_presburger_zero | succ _ ih => simp [ih]

/-- A type `M` carrying `(0, 1, +, ≤)` is a compatible ordered Presburger structure if its
`Language.orderedPresburger.Structure` interprets `(0, 1, +, ≤)` via those operations. -/
class CompatibleOrderedPresburger (M : Type*) [Zero M] [One M] [Add M] [LE M]
    extends Language.orderedPresburger.Structure M where
  /-- Interpretation of `0` agrees with `Zero.zero`. -/
  funMap_zero : ∀ x, funMap (zeroFunc : Language.orderedPresburger.Constants) x = 0
  /-- Interpretation of `1` agrees with `One.one`. -/
  funMap_one : ∀ x, funMap (oneFunc : Language.orderedPresburger.Constants) x = 1
  /-- Interpretation of `+` agrees with `Add.add`. -/
  funMap_add : ∀ x, funMap addFunc x = x 0 + x 1
  /-- Interpretation of `leSymb` agrees with `LE.le`. -/
  relMap_le : ∀ x : Fin 2 → M,
    RelMap (leSymb : Language.orderedPresburger.Relations 2) x ↔ x 0 ≤ x 1

attribute [simp, grind =] CompatibleOrderedPresburger.funMap_zero
  CompatibleOrderedPresburger.funMap_one CompatibleOrderedPresburger.funMap_add

/-- Every `CompatibleOrderedPresburger` structure is an `OrderedStructure`. -/
instance instOrderedStructureOfCompatible {M : Type*} [Zero M] [One M] [Add M] [LE M]
    [CompatibleOrderedPresburger M] : Language.orderedPresburger.OrderedStructure M where
  relMap_leSymb := CompatibleOrderedPresburger.relMap_le

/-- Every `CompatibleOrderedPresburger` structure expands `Language.presburger` along
`Language.presburgerToOrderedPresburgerLHom`. -/
instance instIsExpansionOnPresburgerToOrderedPresburger {M : Type*} [Zero M] [One M] [Add M] [LE M]
    [CompatibleOrderedPresburger M] :
    Language.presburgerToOrderedPresburgerLHom.IsExpansionOn M where
  map_onFunction | .zero, x => CompatibleOrderedPresburger.funMap_zero x
                 | .one, x => CompatibleOrderedPresburger.funMap_one x
                 | .add, x => CompatibleOrderedPresburger.funMap_add x
  map_onRelation r := isEmptyElim r

/-- Canonical `CompatibleOrderedPresburger` instance on any type carrying `(0, 1, +, ≤)`. -/
@[instance_reducible]
def compatibleOrderedPresburgerOf (M : Type*) [Zero M] [One M] [Add M] [LE M] :
    CompatibleOrderedPresburger M where
  funMap {n} f x :=
    match n, f with
    | 0, Sum.inl .zero => 0 | 0, Sum.inl .one => 1 | 2, Sum.inl .add => x 0 + x 1
    | _, Sum.inr e => isEmptyElim e
  RelMap {n} r x :=
    match n, r with | _, Sum.inl e => isEmptyElim e | 2, Sum.inr .le => x 0 ≤ x 1
  funMap_zero _ := rfl
  funMap_one _ := rfl
  funMap_add _ := rfl
  relMap_le _ := Iff.rfl

/-- Standard `CompatibleOrderedPresburger` structure on `ℕ`. -/
instance instCompatibleOrderedPresburgerNat : CompatibleOrderedPresburger ℕ :=
  compatibleOrderedPresburgerOf ℕ

/-- A nontrivial `Language.orderedPresburger.Structure` on `ℕ` swapping `0` and `1`. -/
@[instance_reducible]
def swappedNatStructure : Language.orderedPresburger.Structure ℕ where
  funMap {n} f x :=
    match n, f with
    | 0, Sum.inl .zero => 1 | 0, Sum.inl .one => 0 | 2, Sum.inl .add => x 0 + x 1
    | _, Sum.inr e => isEmptyElim e
  RelMap {n} r x :=
    match n, r with | _, Sum.inl e => isEmptyElim e | 2, Sum.inr .le => x 0 ≤ x 1

/-- `swappedNatStructure` on the nontrivial carrier `ℕ` is not compatible. -/
theorem not_compatibleOrderedPresburger_swappedNat :
    ¬ ∃ h : CompatibleOrderedPresburger ℕ, h.toStructure = swappedNatStructure := by
  rintro ⟨h, hEq⟩; have hzero := h.funMap_zero default; rw [hEq] at hzero; exact one_ne_zero hzero

/-- Nontrivial positive and negative witnesses for `CompatibleOrderedPresburger` on `ℕ`. -/
theorem exists_nontrivial_compatibleOrderedPresburger_and_not :
    (∃ S : Language.orderedPresburger.Structure ℕ,
      ∃ h : CompatibleOrderedPresburger ℕ, h.toStructure = S) ∧
    (∃ S : Language.orderedPresburger.Structure ℕ,
      ¬ ∃ h : CompatibleOrderedPresburger ℕ, h.toStructure = S) :=
  ⟨⟨(compatibleOrderedPresburgerOf ℕ).toStructure, compatibleOrderedPresburgerOf ℕ, rfl⟩,
    ⟨swappedNatStructure, not_compatibleOrderedPresburger_swappedNat⟩⟩

section TermRealize

variable {α M : Type*} {v : α → M}

section BasicOps

variable [Zero M] [One M] [Add M] [LE M] [CompatibleOrderedPresburger M]

/-- Realization of the zero term `0` in a compatible ordered Presburger structure. -/
@[simp, grind =] theorem realize_zero :
    Term.realize v (0 : Language.orderedPresburger.Term α) = 0 := by simp [zero_def, constantMap]

/-- Realization of the unit term `1` in a compatible ordered Presburger structure. -/
@[simp, grind =] theorem realize_one :
    Term.realize v (1 : Language.orderedPresburger.Term α) = 1 := by simp [one_def, constantMap]

/-- Realization of a sum of `Language.orderedPresburger`-terms in a compatible structure. -/
@[simp, grind =] theorem realize_add (t₁ t₂ : Language.orderedPresburger.Term α) :
    Term.realize v (t₁ + t₂) = Term.realize v t₁ + Term.realize v t₂ := by simp [add_def]

end BasicOps

/-- Realization of a natural-number numeral term in a compatible `AddMonoidWithOne` structure. -/
@[simp, grind =] theorem realize_natCast [AddMonoidWithOne M] [LE M]
    [CompatibleOrderedPresburger M] (n : ℕ) :
    Term.realize v (n : Language.orderedPresburger.Term α) = n := by
  induction n with | zero => simp | succ _ ih => simp [ih]

/-- Realization of `n • t` in a compatible `AddMonoidWithOne` ordered Presburger structure. -/
@[simp, grind =] theorem realize_nsmul [AddMonoidWithOne M] [LE M] [CompatibleOrderedPresburger M]
    (n : ℕ) (t : Language.orderedPresburger.Term α) :
    Term.realize v (n • t) = n • Term.realize v t := by
  induction n with | zero => simp | succ _ ih => simp [ih, add_nsmul]

end TermRealize

/-- Associativity sentence `∀ x y z, (x + y) + z = x + (y + z)` in `Language.orderedPresburger`. -/
def addAssocSentence : Language.orderedPresburger.Sentence :=
  ∀' ∀' ∀' (((&0 + &1) + &2) =' (&0 + (&1 + &2)))

/-- Commutativity sentence `∀ x y, x + y = y + x` in `Language.orderedPresburger`. -/
def addCommSentence : Language.orderedPresburger.Sentence := ∀' ∀' ((&0 + &1) =' (&1 + &0))

/-- Right additive identity sentence `∀ x, x + 0 = x` in `Language.orderedPresburger`. -/
def addZeroSentence : Language.orderedPresburger.Sentence := ∀' ((&0 + 0) =' &0)

/-- Nontriviality sentence `0 ≠ 1` in `Language.orderedPresburger`. -/
def zeroNeOneSentence : Language.orderedPresburger.Sentence :=
  ∼((0 : Language.orderedPresburger.Term _) =' 1)

/-- Strict right additive monotonicity sentence `∀ x y z, x < y → x + z < y + z`. -/
def addLtAddRightSentence : Language.orderedPresburger.Sentence :=
  ∀' ∀' ∀' (Term.lt (L := Language.orderedPresburger) (&0) (&1) ⟹
    Term.lt (L := Language.orderedPresburger) (&0 + &2) (&1 + &2))

/-- Canonical subtractibility sentence `∀ x y, x ≤ y ↔ ∃ z, x + z = y`. -/
def leIffExistsAddSentence : Language.orderedPresburger.Sentence :=
  ∀' ∀' (Term.le (L := Language.orderedPresburger) (&0) (&1) ⇔ ∃' ((&0 + &2) =' &1))

/-- Discreteness sentence `∀ x y, x < y ↔ x + 1 ≤ y` in `Language.orderedPresburger`. -/
def discreteSentence : Language.orderedPresburger.Sentence :=
  ∀' ∀' (Term.lt (L := Language.orderedPresburger) (&0) (&1) ⇔
    Term.le (L := Language.orderedPresburger) (&0 + 1) (&1))

/-- Euclidean division sentence `∀ x, ⨆ r : Fin d, ∃ q, x = d • q + r` for modulus `d`. -/
noncomputable def euclideanDivSentence (d : ℕ) : Language.orderedPresburger.Sentence :=
  ∀' BoundedFormula.iSup fun r : Fin d ↦
    ∃' ((&0).bdEqual (d • &1 + (r.val : Language.orderedPresburger.Term _)))

/-- The first-order theory `Pr_≤` of ordered Presburger arithmetic in `Language.orderedPresburger`:
linear-order axioms, commutative monoid axioms with `0 ≠ 1`, strict additive monotonicity,
canonical subtractibility, discreteness, and Euclidean division by every integer `d ≥ 1`. -/
noncomputable def orderedPresburgerTheory : Language.orderedPresburger.Theory :=
  Language.orderedPresburger.linearOrderTheory ∪
    {addAssocSentence, addCommSentence, addZeroSentence, zeroNeOneSentence,
      addLtAddRightSentence, leIffExistsAddSentence, discreteSentence} ∪
    (euclideanDivSentence '' {d : ℕ | 1 ≤ d})

/-- Definitional equation unfolding `orderedPresburgerTheory`. -/
theorem orderedPresburgerTheory_def :
    orderedPresburgerTheory = Language.orderedPresburger.linearOrderTheory ∪
      {addAssocSentence, addCommSentence, addZeroSentence, zeroNeOneSentence,
        addLtAddRightSentence, leIffExistsAddSentence, discreteSentence} ∪
      (euclideanDivSentence '' {d : ℕ | 1 ≤ d}) := rfl

section AxiomSemantics

variable {M : Type*}

section BasicAxioms

variable [Zero M] [One M] [Add M] [LE M] [CompatibleOrderedPresburger M]

/-- Semantics of `addAssocSentence` in a compatible ordered Presburger structure. -/
@[simp, grind =] theorem realize_addAssocSentence :
    M ⊨ OrderedPresburger.addAssocSentence ↔ ∀ x y z : M, (x + y) + z = x + (y + z) := by
  simp [addAssocSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `addCommSentence` in a compatible ordered Presburger structure. -/
@[simp, grind =] theorem realize_addCommSentence :
    M ⊨ OrderedPresburger.addCommSentence ↔ ∀ x y : M, x + y = y + x := by
  simp [addCommSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `addZeroSentence` in a compatible ordered Presburger structure. -/
@[simp, grind =] theorem realize_addZeroSentence :
    M ⊨ OrderedPresburger.addZeroSentence ↔ ∀ x : M, x + 0 = x := by
  simp [addZeroSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `zeroNeOneSentence` in a compatible ordered Presburger structure. -/
@[simp, grind =] theorem realize_zeroNeOneSentence :
    M ⊨ OrderedPresburger.zeroNeOneSentence ↔ (0 : M) ≠ 1 := by
  simp [zeroNeOneSentence, Sentence.Realize, Formula.Realize]

/-- Semantics of `leIffExistsAddSentence` in a compatible ordered Presburger structure. -/
@[simp, grind =] theorem realize_leIffExistsAddSentence :
    M ⊨ OrderedPresburger.leIffExistsAddSentence ↔ ∀ x y : M, x ≤ y ↔ ∃ z : M, x + z = y := by
  simp [leIffExistsAddSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

end BasicAxioms

section PreorderAxioms

variable [Zero M] [One M] [Add M] [Preorder M] [CompatibleOrderedPresburger M]

/-- Semantics of `addLtAddRightSentence` in a compatible preordered Presburger structure. -/
@[simp, grind =] theorem realize_addLtAddRightSentence :
    M ⊨ OrderedPresburger.addLtAddRightSentence ↔ ∀ x y z : M, x < y → x + z < y + z := by
  simp [addLtAddRightSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `discreteSentence` in a compatible preordered Presburger structure. -/
@[simp, grind =] theorem realize_discreteSentence :
    M ⊨ discreteSentence ↔ ∀ x y : M, x < y ↔ x + 1 ≤ y := by
  simp [discreteSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

end PreorderAxioms

/-- Semantics of `euclideanDivSentence d` in a compatible `AddMonoidWithOne` structure. -/
@[simp, grind =] theorem realize_euclideanDivSentence [AddMonoidWithOne M] [LE M]
    [CompatibleOrderedPresburger M] (d : ℕ) : M ⊨ euclideanDivSentence d ↔
      ∀ x : M, ∃ r : Fin d, ∃ q : M, x = d • q + (r.val : M) := by
  simp [euclideanDivSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

end AxiomSemantics

end OrderedPresburger

end FirstOrder

/-! ### 2. Soundness, Negative Witness (`ℚ≥0`), Unique Division, and Modular Homomorphisms -/

namespace Nat

/-- Standard natural numbers `ℕ` model the ordered Presburger theory `orderedPresburgerTheory`. -/
instance models_orderedPresburgerTheory :
    ℕ ⊨ FirstOrder.OrderedPresburger.orderedPresburgerTheory := by
  rw [FirstOrder.OrderedPresburger.orderedPresburgerTheory_def,
    FirstOrder.Language.Theory.model_union_iff, FirstOrder.Language.Theory.model_union_iff]
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · simp only [FirstOrder.Language.Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    exact ⟨by rw [FirstOrder.OrderedPresburger.realize_addAssocSentence]; exact add_assoc,
      by rw [FirstOrder.OrderedPresburger.realize_addCommSentence]; exact add_comm,
      by rw [FirstOrder.OrderedPresburger.realize_addZeroSentence]; exact add_zero,
      by rw [FirstOrder.OrderedPresburger.realize_zeroNeOneSentence]; exact zero_ne_one,
      by rw [FirstOrder.OrderedPresburger.realize_addLtAddRightSentence]
         exact fun _ _ z hxy ↦ Nat.add_lt_add_right hxy z,
      by rw [FirstOrder.OrderedPresburger.realize_leIffExistsAddSentence]
         exact fun _ _ ↦ le_iff_exists_add.trans (exists_congr fun _ ↦ eq_comm),
      by rw [FirstOrder.OrderedPresburger.realize_discreteSentence]
         exact fun _ _ ↦ Nat.lt_iff_add_one_le⟩
  · rw [FirstOrder.Language.Theory.model_iff]
    rintro φ ⟨d, hd, rfl⟩
    rw [FirstOrder.OrderedPresburger.realize_euclideanDivSentence]
    intro x
    refine ⟨⟨x % d, Nat.mod_lt x (Nat.succ_le_iff.mp hd)⟩, x / d, ?_⟩
    simp only [smul_eq_mul, Nat.cast_id]
    exact (Nat.div_add_mod x d).symm

end Nat

namespace FirstOrder.OrderedPresburger

open Language Structure

/-- Nonnegative rationals `ℚ≥0` (with `compatibleOrderedPresburgerOf ℚ≥0`) refute discreteness at
`x = 0`, `y = 1 / 2`. -/
theorem not_realize_discreteSentence_nnrat :
    let _ : CompatibleOrderedPresburger ℚ≥0 := compatibleOrderedPresburgerOf ℚ≥0
    ¬ (ℚ≥0 ⊨ discreteSentence) := by
  dsimp only
  let _ : CompatibleOrderedPresburger ℚ≥0 := compatibleOrderedPresburgerOf ℚ≥0
  rw [realize_discreteSentence]; push Not
  refine ⟨0, 1 / 2, Or.inl ⟨by positivity, ?_⟩⟩
  have hmul : (1 / 2 : ℚ≥0) * 2 < 1 * 2 := by simp
  simpa only [zero_add] using lt_of_mul_lt_mul_right hmul (by positivity : (0 : ℚ≥0) ≤ 2)

/-- Nonnegative rationals `ℚ≥0` (with `compatibleOrderedPresburgerOf ℚ≥0`) do not model
`orderedPresburgerTheory`. -/
theorem not_models_orderedPresburgerTheory_nnrat :
    let _ : CompatibleOrderedPresburger ℚ≥0 := compatibleOrderedPresburgerOf ℚ≥0
    ¬ (ℚ≥0 ⊨ orderedPresburgerTheory) := by
  dsimp only
  let _ : CompatibleOrderedPresburger ℚ≥0 := compatibleOrderedPresburgerOf ℚ≥0
  intro hmodel
  have hmem : discreteSentence ∈ orderedPresburgerTheory := by simp [orderedPresburgerTheory_def]
  exact not_realize_discreteSentence_nnrat
    (@Theory.realize_sentence_of_mem _ ℚ≥0 _ orderedPresburgerTheory hmodel _ hmem)

/-- Any model of `orderedPresburgerTheory` carrying compatible `(0, 1, +, ≤)` operations inherits
`AddCommMonoidWithOne M` whose unary numerals and `ℕ`-multiples match term realization. -/
@[instance_reducible]
def addCommMonoidWithOneOfModels (M : Type*) [Zero M] [One M] [Add M] [LE M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory] : AddCommMonoidWithOne M := by
  have hassoc : ∀ x y z : M, (x + y) + z = x + (y + z) :=
    realize_addAssocSentence.mp (Theory.realize_sentence_of_mem orderedPresburgerTheory
      (by simp [orderedPresburgerTheory_def]))
  have hcomm : ∀ x y : M, x + y = y + x :=
    realize_addCommSentence.mp (Theory.realize_sentence_of_mem orderedPresburgerTheory
      (by simp [orderedPresburgerTheory_def]))
  have haddZero : ∀ x : M, x + 0 = x :=
    realize_addZeroSentence.mp (Theory.realize_sentence_of_mem orderedPresburgerTheory
      (by simp [orderedPresburgerTheory_def]))
  exact
    { add_assoc := hassoc, zero_add := fun x ↦ (hcomm 0 x).trans (haddZero x),
      add_zero := haddZero, add_comm := hcomm, nsmul := nsmulRec, nsmul_zero := fun _ ↦ rfl,
      nsmul_succ := fun _ _ ↦ rfl, natCast := Nat.unaryCast, natCast_zero := rfl,
      natCast_succ := fun _ ↦ rfl }

private lemma nsmul_natCast_eq {N : Type*} [AddMonoidWithOne N] (d m : ℕ) :
    d • (m : N) = ((d * m : ℕ) : N) := by
  rw [← nsmul_one m, ← mul_nsmul, mul_comm, nsmul_one]

section ModelTheory

variable {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
  [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]

/-- Every compatible model of `orderedPresburgerTheory` satisfies `0 ≠ 1`. -/
theorem zero_ne_one_of_models : (0 : M) ≠ 1 :=
  realize_zeroNeOneSentence.mp (Theory.realize_sentence_of_mem orderedPresburgerTheory
    (by simp [orderedPresburgerTheory_def]))

/-- Every compatible model of `orderedPresburgerTheory` is `Nontrivial`. -/
theorem nontrivial_of_models : Nontrivial M := ⟨⟨0, 1, zero_ne_one_of_models⟩⟩

/-- Strict right additive monotonicity in any compatible model of `orderedPresburgerTheory`. -/
theorem add_lt_add_right_of_models {x y : M} (h : x < y) (z : M) : x + z < y + z :=
  realize_addLtAddRightSentence.mp (Theory.realize_sentence_of_mem orderedPresburgerTheory
    (by simp [orderedPresburgerTheory_def])) x y z h

/-- Strict left additive monotonicity in any compatible model of `orderedPresburgerTheory`. -/
theorem add_lt_add_left_of_models {x y : M} (h : x < y) (z : M) : z + x < z + y := by
  simpa only [add_comm z] using add_lt_add_right_of_models h z

/-- Canonical subtractibility `x ≤ y ↔ ∃ z, x + z = y` in a compatible model. -/
theorem le_iff_exists_add_of_models {x y : M} : x ≤ y ↔ ∃ z : M, x + z = y :=
  realize_leIffExistsAddSentence.mp (Theory.realize_sentence_of_mem orderedPresburgerTheory
    (by simp [orderedPresburgerTheory_def])) x y

/-- Discreteness `x < y ↔ x + 1 ≤ y` in a compatible model of `orderedPresburgerTheory`. -/
theorem lt_iff_add_one_le_of_models {x y : M} : x < y ↔ x + 1 ≤ y :=
  realize_discreteSentence.mp (Theory.realize_sentence_of_mem orderedPresburgerTheory
    (by simp [orderedPresburgerTheory_def])) x y

/-- Right additive cancellation `x + z = y + z → x = y` in a compatible model. -/
theorem add_right_cancel_of_models {x y z : M} (h : x + z = y + z) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (add_lt_add_right_of_models hlt z))
  · rfl
  · exact absurd h (ne_of_gt (add_lt_add_right_of_models hgt z))

/-- Left additive cancellation `z + x = z + y → x = y` in a compatible model. -/
theorem add_left_cancel_of_models {x y z : M} (h : z + x = z + y) : x = y :=
  add_right_cancel_of_models (by simpa only [add_comm z] using h)

/-- Weak right additive monotonicity `x ≤ y → x + z ≤ y + z` in a compatible model. -/
theorem add_le_add_right_of_models {x y : M} (h : x ≤ y) (z : M) : x + z ≤ y + z :=
  (eq_or_lt_of_le h).elim (fun hxy ↦ hxy ▸ le_rfl) fun hlt ↦ (add_lt_add_right_of_models hlt z).le

/-- Nonnegativity `0 ≤ x` of every element in a compatible model of `orderedPresburgerTheory`. -/
theorem zero_le_of_models (x : M) : (0 : M) ≤ x := le_iff_exists_add_of_models.mpr ⟨x, zero_add x⟩

/-- Strict positivity `0 < 1` in a compatible model of `orderedPresburgerTheory`. -/
theorem zero_lt_one_of_models : (0 : M) < 1 :=
  lt_of_le_of_ne (zero_le_of_models 1) zero_ne_one_of_models

/-- Predecessor dichotomy in a compatible model: every element is `0` or `y + 1`. -/
theorem eq_zero_or_exists_eq_add_one (x : M) : x = 0 ∨ ∃ y : M, x = y + 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inl rfl
  · right
    have hpos : (0 : M) < x := lt_of_le_of_ne (zero_le_of_models x) hx.symm
    have hone : (1 : M) ≤ x := by simpa only [zero_add] using lt_iff_add_one_le_of_models.mp hpos
    obtain ⟨y, hy⟩ := le_iff_exists_add_of_models.mp hone
    exact ⟨y, by rw [← hy, add_comm]⟩

/-- Every nonzero element in a compatible model of `orderedPresburgerTheory` has a predecessor. -/
theorem exists_eq_add_one_of_ne_zero {x : M} (hx : x ≠ 0) : ∃ y : M, x = y + 1 :=
  (eq_zero_or_exists_eq_add_one x).resolve_left hx

/-- Strict monotonicity of `(· : ℕ → M)` in any compatible model of `orderedPresburgerTheory`. -/
theorem natCast_strictMono : StrictMono (Nat.cast : ℕ → M) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [Nat.cast_succ]
    simpa only [add_zero] using add_lt_add_left_of_models zero_lt_one_of_models (n : M)

/-- Order-reflection and preservation of `(· : ℕ → M)` in any compatible model of
`orderedPresburgerTheory`. -/
@[simp, grind =] theorem natCast_le_iff {m n : ℕ} : ((m : M) ≤ (n : M)) ↔ m ≤ n :=
  natCast_strictMono.le_iff_le

/-- Strict order-reflection and preservation of `(· : ℕ → M)` in any compatible model of
`orderedPresburgerTheory`. -/
@[simp, grind =] theorem natCast_lt_iff {m n : ℕ} : ((m : M) < (n : M)) ↔ m < n :=
  natCast_strictMono.lt_iff_lt

/-- Injectivity of `(· : ℕ → M)` in any compatible model of `orderedPresburgerTheory`. -/
theorem natCast_injective : Function.Injective (Nat.cast : ℕ → M) := natCast_strictMono.injective

/-- Injectivity equivalence for `(· : ℕ → M)` in any compatible model of
`orderedPresburgerTheory`. -/
@[simp, grind =] theorem natCast_inj {m n : ℕ} : ((m : M) = (n : M)) ↔ m = n :=
  natCast_injective.eq_iff

/-- **Unique Euclidean Division** in any compatible model of `orderedPresburgerTheory`: for every
positive integer `d` (`[NeZero d]`) and `x : M`, there exists a unique `(q, r) : M × Fin d` with
`x = d • q + (r.1 : M)`. -/
theorem existsUnique_div_mod (d : ℕ) [NeZero d] (x : M) :
    ∃! qr : M × Fin d, x = d • qr.1 + (qr.2.val : M) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hmem : euclideanDivSentence d ∈ orderedPresburgerTheory := by
    rw [orderedPresburgerTheory_def]; exact Or.inr ⟨d, hd, rfl⟩
  obtain ⟨r, q, hqr⟩ := (realize_euclideanDivSentence d).mp
    (Theory.realize_sentence_of_mem orderedPresburgerTheory hmem) x
  refine ⟨(q, r), hqr, ?_⟩
  rintro ⟨q', r'⟩ hqr'
  have heq : d • q' + (r'.val : M) = d • q + (r.val : M) := hqr'.symm.trans hqr
  have hnotlt : ∀ {q₁ q₂ : M} {r₁ r₂ : Fin d},
      d • q₁ + (r₁.val : M) = d • q₂ + (r₂.val : M) → ¬ q₁ < q₂ := by
    intro q₁ q₂ r₁ r₂ h hlt
    obtain ⟨u, hu⟩ := le_iff_exists_add_of_models.mp (lt_iff_add_one_le_of_models.mp hlt)
    have hcalc : d • q₁ + (r₁.val : M) = d • q₁ + ((d + r₂.val : ℕ) : M) + d • u := by
      rw [h, ← hu, smul_add, smul_add, nsmul_one, Nat.cast_add]; ac_rfl
    have hge : ((d : ℕ) : M) ≤ (r₁.val : M) := by
      have h1 : (r₁.val : M) = ((d + r₂.val : ℕ) : M) + d • u :=
        add_left_cancel_of_models (by simpa only [add_assoc] using hcalc)
      rw [h1, Nat.cast_add, add_assoc]
      exact le_iff_exists_add_of_models.mpr ⟨_, rfl⟩
    exact (not_le_of_gt (natCast_lt_iff.mpr r₁.isLt)) hge
  have hqeq : q' = q := by
    rcases lt_trichotomy q' q with hlt | hq | hgt
    · exact (hnotlt heq hlt).elim
    · exact hq
    · exact (hnotlt heq.symm hgt).elim
  subst hqeq
  exact Prod.ext rfl (Fin.ext (natCast_inj.mp (add_left_cancel_of_models heq)))

/-- Euclidean quotient-and-remainder pair `(q, r) : M × Fin d` of `x : M` modulo `d`. -/
noncomputable def divMod (d : ℕ) [NeZero d] (x : M) : M × Fin d :=
  (existsUnique_div_mod d x).choose

/-- Definitional equation unfolding `divMod`. -/
theorem divMod_def (d : ℕ) [NeZero d] (x : M) :
    divMod d x = (existsUnique_div_mod d x).choose := rfl

/-- Euclidean quotient of `x : M` upon division by `d` (`[NeZero d]`). -/
noncomputable def quotient (d : ℕ) [NeZero d] (x : M) : M := (divMod d x).1

/-- Definitional equation unfolding `quotient`. -/
theorem quotient_def (d : ℕ) [NeZero d] (x : M) : quotient d x = (divMod d x).1 := rfl

/-- Euclidean remainder in `Fin d` of `x : M` upon division by `d` (`[NeZero d]`). -/
noncomputable def remainder (d : ℕ) [NeZero d] (x : M) : Fin d := (divMod d x).2

/-- Definitional equation unfolding `remainder`. -/
theorem remainder_def (d : ℕ) [NeZero d] (x : M) : remainder d x = (divMod d x).2 := rfl

/-- The first component of `divMod d x` is `quotient d x`. -/
@[simp, grind =] theorem divMod_fst (d : ℕ) [NeZero d] (x : M) :
    (divMod d x).1 = quotient d x := rfl

/-- The second component of `divMod d x` is `remainder d x`. -/
@[simp, grind =] theorem divMod_snd (d : ℕ) [NeZero d] (x : M) :
    (divMod d x).2 = remainder d x := rfl

/-- Fundamental Euclidean division identity `x = d • quotient d x + (remainder d x : M)`. -/
theorem divMod_spec (d : ℕ) [NeZero d] (x : M) :
    x = d • quotient d x + ((remainder d x).val : M) := (existsUnique_div_mod d x).choose_spec.1

/-- Uniqueness characterization: `divMod d x = qr` iff `x = d • qr.1 + (qr.2.1 : M)`. -/
theorem divMod_eq_iff (d : ℕ) [NeZero d] {x : M} {qr : M × Fin d} :
    divMod d x = qr ↔ x = d • qr.1 + (qr.2.val : M) :=
  ⟨fun h ↦ h ▸ divMod_spec d x, fun h ↦ ((existsUnique_div_mod d x).choose_spec.2 qr h).symm⟩

/-- Euclidean division of `0` yields quotient `0` and remainder `0`. -/
@[simp, grind =] theorem divMod_zero (d : ℕ) [NeZero d] :
    divMod d (0 : M) = (0, ⟨0, NeZero.pos d⟩) := by rw [divMod_eq_iff]; simp

/-- The Euclidean remainder of `0` modulo `d` is `0`. -/
@[simp, grind =] theorem remainder_zero (d : ℕ) [NeZero d] :
    remainder d (0 : M) = ⟨0, NeZero.pos d⟩ := by rw [remainder_def, divMod_zero]

/-- The Euclidean quotient of `0` modulo `d` is `0`. -/
@[simp, grind =] theorem quotient_zero (d : ℕ) [NeZero d] : quotient d (0 : M) = 0 := by
  rw [quotient_def, divMod_zero]

/-- Euclidean division of a standard natural numeral `(n : M)` agrees with `(n / d, n % d)`. -/
@[simp, grind =] theorem divMod_natCast (d : ℕ) [NeZero d] (n : ℕ) :
    divMod d (n : M) = (((n / d : ℕ) : M), ⟨n % d, Nat.mod_lt n (NeZero.pos d)⟩) := by
  rw [divMod_eq_iff]
  calc
    (n : M) = ((d * (n / d) + n % d : ℕ) : M) := by rw [Nat.div_add_mod]
    _ = ((d * (n / d) : ℕ) : M) + ((n % d : ℕ) : M) := Nat.cast_add _ _
    _ = d • ((n / d : ℕ) : M) + ((n % d : ℕ) : M) := by rw [nsmul_natCast_eq]

/-- The Euclidean remainder of a standard natural numeral `(n : M)` modulo `d` is `n % d`. -/
@[simp, grind =] theorem remainder_natCast (d : ℕ) [NeZero d] (n : ℕ) :
    ((remainder d (n : M)).val : ℕ) = n % d := by rw [remainder_def, divMod_natCast]

/-- Bundled modular residue homomorphism `M →+ ZMod d` sending `x : M` to
`((remainder d x : ℕ) : ZMod d)`. -/
noncomputable def modAddMonoidHom (d : ℕ) [NeZero d] : M →+ ZMod d where
  toFun x := ((remainder d x).val : ZMod d)
  map_zero' := by simp
  map_add' x y := by
    have hx := divMod_spec d x
    have hy := divMod_spec d y
    set r₁ : ℕ := (remainder d x).val
    set r₂ : ℕ := (remainder d y).val
    let r₃ : Fin d := ⟨(r₁ + r₂) % d, Nat.mod_lt _ (NeZero.pos d)⟩
    let s : ℕ := (r₁ + r₂) / d
    have hr12 : r₁ + r₂ = d * s + r₃.val := (Nat.div_add_mod (r₁ + r₂) d).symm
    have hsum : x + y = d • (quotient d x + quotient d y + (s : M)) + (r₃.val : M) := by
      calc
        x + y = (d • quotient d x + (r₁ : M)) + (d • quotient d y + (r₂ : M)) :=
          congrArg₂ (· + ·) hx hy
        _ = d • (quotient d x + quotient d y) + ((r₁ + r₂ : ℕ) : M) := by
          rw [smul_add, Nat.cast_add]; ac_rfl
        _ = d • (quotient d x + quotient d y) + (d • (s : M) + (r₃.val : M)) := by
          rw [hr12, Nat.cast_add, nsmul_natCast_eq]
        _ = (d • (quotient d x + quotient d y) + d • (s : M)) + (r₃.val : M) :=
          (add_assoc _ _ _).symm
        _ = d • (quotient d x + quotient d y + (s : M)) + (r₃.val : M) := by rw [← smul_add]
    have hdiv : divMod d (x + y) = (quotient d x + quotient d y + (s : M), r₃) :=
      (divMod_eq_iff d).mpr hsum
    have hrem : (remainder d (x + y)).val = (r₁ + r₂) % d :=
      congrArg (fun p : M × Fin d ↦ p.2.val) hdiv
    rw [hrem, ZMod.natCast_mod, Nat.cast_add]

/-- Evaluation of `modAddMonoidHom d` as the cast of `remainder d x` to `ZMod d`. -/
@[grind =] theorem modAddMonoidHom_apply (d : ℕ) [NeZero d] (x : M) :
    modAddMonoidHom d x = ((remainder d x).val : ZMod d) := rfl

/-- `modAddMonoidHom d` maps `0` to `0`. -/
@[simp, grind =] theorem modAddMonoidHom_zero (d : ℕ) [NeZero d] :
    modAddMonoidHom d (0 : M) = 0 := map_zero (modAddMonoidHom d)

/-- `modAddMonoidHom d` preserves addition. -/
@[grind =] theorem modAddMonoidHom_add (d : ℕ) [NeZero d] (x y : M) :
    modAddMonoidHom d (x + y) = modAddMonoidHom d x + modAddMonoidHom d y :=
  map_add (modAddMonoidHom d) x y

/-- `modAddMonoidHom d` maps a standard natural numeral `(n : M)` to `(n : ZMod d)`. -/
@[simp, grind =] theorem modAddMonoidHom_natCast (d : ℕ) [NeZero d] (n : ℕ) :
    modAddMonoidHom d (n : M) = (n : ZMod d) := by
  rw [modAddMonoidHom_apply, remainder_natCast, ZMod.natCast_mod]

/-- `modAddMonoidHom d` maps `1` to `1`. -/
@[simp, grind =] theorem modAddMonoidHom_one (d : ℕ) [NeZero d] :
    modAddMonoidHom d (1 : M) = 1 := by simpa using modAddMonoidHom_natCast (M := M) d 1

/-- `modAddMonoidHom d` preserves `ℕ`-scalar multiplication. -/
theorem modAddMonoidHom_nsmul (d : ℕ) [NeZero d] (n : ℕ) (x : M) :
    modAddMonoidHom d (n • x) = n • modAddMonoidHom d x := map_nsmul (modAddMonoidHom d) n x

/-- Exact kernel characterization: `modAddMonoidHom d x = 0 ↔ ∃ q : M, x = d • q`. -/
@[simp, grind =] theorem modAddMonoidHom_eq_zero_iff (d : ℕ) [NeZero d] {x : M} :
    modAddMonoidHom d x = 0 ↔ ∃ q : M, x = d • q := by
  constructor
  · intro h0
    rw [modAddMonoidHom_apply, ZMod.natCast_eq_zero_iff] at h0
    have hr0 : (remainder d x).val = 0 := Nat.eq_zero_of_dvd_of_lt h0 (remainder d x).isLt
    refine ⟨quotient d x, ?_⟩
    have hspec := divMod_spec d x
    rw [hr0, Nat.cast_zero, add_zero] at hspec; exact hspec
  · rintro ⟨q, rfl⟩
    rw [modAddMonoidHom_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

end ModelTheory

/-! ### 3. Formula Elimination of `≤` over `ℕ`, Semilinear Sets, and Undefinability -/

section FormulaElimination

open BoundedFormula

/-- Binary addition symbol in `Language.presburger` with explicit function-symbol type. -/
abbrev presburgerAddSym : Language.presburger.Functions 2 := presburgerFunc.add

/-- Addition of terms in `Language.presburger[[A]]`, lifted from `Language.presburger`. -/
instance instAddPresburgerWithConstantsTerm {A β : Type*} :
    Add (Language.presburger[[A]].Term β) where
  add := ((Language.presburger.lhomWithConstants A).onFunction presburgerAddSym).apply₂

/-- Definitional equation for addition of terms in `Language.presburger[[A]]`. -/
theorem presburgerWithConstants_add_def {A β : Type*}
    (t₁ t₂ : Language.presburger[[A]].Term β) :
    t₁ + t₂ =
      ((Language.presburger.lhomWithConstants A).onFunction presburgerAddSym).apply₂ t₁ t₂ := rfl

/-- Realization of a sum of `Language.presburger[[A]]`-terms in `ℕ`. -/
@[simp, grind =] theorem realize_presburgerWithConstants_add {A : Set ℕ} {β : Type*}
    (t₁ t₂ : Language.presburger[[A]].Term β) (v : β → ℕ) :
    (t₁ + t₂).realize v = t₁.realize v + t₂.realize v :=
  Term.realize_functions_apply₂.trans <|
    LHom.map_onFunction (Language.presburger.lhomWithConstants A) presburgerAddSym
      ![t₁.realize v, t₂.realize v]

/-- Translates any term of `Language.orderedPresburger[[A]]` to `Language.presburger[[A]]`. -/
def elimOrderTerm {A : Set ℕ} {β : Type*} :
    Language.orderedPresburger[[A]].Term β → Language.presburger[[A]].Term β
  | .var i => .var i
  | .func f ts =>
    match f with
    | Sum.inl (Sum.inl g) => .func (Sum.inl g) fun i ↦ elimOrderTerm (ts i)
    | Sum.inl (Sum.inr e) => isEmptyElim e
    | Sum.inr c => .func (Sum.inr c) fun i ↦ elimOrderTerm (ts i)

/-- `elimOrderTerm` fixes variable terms. -/
@[simp, grind =] theorem elimOrderTerm_var {A : Set ℕ} {β : Type*} (i : β) :
    elimOrderTerm (Term.var i : Language.orderedPresburger[[A]].Term β) = Term.var i := rfl

/-- Lifting `elimOrderTerm t` back into `Language.orderedPresburger[[A]]` recovers `t`. -/
@[simp, grind =] theorem onTerm_addConstants_elimOrderTerm {A : Set ℕ} {β : Type*}
    (t : Language.orderedPresburger[[A]].Term β) :
    (Language.presburgerToOrderedPresburgerLHom.addConstants A).onTerm (elimOrderTerm t) = t := by
  induction t with
  | var _ => rfl
  | func f _ ih =>
    rcases f with (g | e) | c
    · exact congr rfl (funext ih)
    · exact isEmptyElim e
    · exact congr rfl (funext ih)

/-- `elimOrderTerm` preserves term evaluation in `ℕ` for every parameter set `A : Set ℕ`. -/
@[simp, grind =] theorem realize_elimOrderTerm {A : Set ℕ} {β : Type*}
    (t : Language.orderedPresburger[[A]].Term β) (v : β → ℕ) :
    (elimOrderTerm t).realize v = t.realize v := by
  have h := LHom.realize_onTerm (Language.presburgerToOrderedPresburgerLHom.addConstants A)
    (elimOrderTerm t) v
  rw [onTerm_addConstants_elimOrderTerm] at h; exact h.symm

/-- Recursive translation eliminating `≤` from bounded formulas of `Language.orderedPresburger[[A]]`
by replacing each atomic inequality `t₁ ≤ t₂` with `∃ z, t₁ + z = t₂`. -/
def elimOrderBoundedFormula {A : Set ℕ} {α : Type*} :
    ∀ {n : ℕ}, Language.orderedPresburger[[A]].BoundedFormula α n →
      Language.presburger[[A]].BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (elimOrderTerm t₁) (elimOrderTerm t₂)
  | n, @BoundedFormula.rel _ _ _ l R ts =>
    match l, R with
    | _, Sum.inl (Sum.inl e) => isEmptyElim e
    | 2, Sum.inl (Sum.inr .le) =>
      let t₁' : Language.presburger[[A]].Term (α ⊕ Fin (n + 1)) :=
        (elimOrderTerm (ts 0)).relabel (Sum.map id Fin.castSucc)
      let t₂' : Language.presburger[[A]].Term (α ⊕ Fin (n + 1)) :=
        (elimOrderTerm (ts 1)).relabel (Sum.map id Fin.castSucc)
      ∃' ((t₁' + Term.var (Sum.inr (Fin.last n))).bdEqual t₂')
    | _, Sum.inr e => isEmptyElim e
  | _, .imp φ₁ φ₂ => (elimOrderBoundedFormula φ₁).imp (elimOrderBoundedFormula φ₂)
  | _, .all φ => (elimOrderBoundedFormula φ).all

/-- `elimOrderBoundedFormula` maps `⊥` to `⊥`. -/
@[simp, grind =] theorem elimOrderBoundedFormula_falsum {A : Set ℕ} {α : Type*} {n : ℕ} :
    elimOrderBoundedFormula (BoundedFormula.falsum :
      Language.orderedPresburger[[A]].BoundedFormula α n) = BoundedFormula.falsum := rfl

/-- `elimOrderBoundedFormula` preserves term equations while translating their terms. -/
@[simp, grind =] theorem elimOrderBoundedFormula_equal {A : Set ℕ} {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.orderedPresburger[[A]].Term (α ⊕ Fin n)) :
    elimOrderBoundedFormula (.equal t₁ t₂) = .equal (elimOrderTerm t₁) (elimOrderTerm t₂) := rfl

/-- `elimOrderBoundedFormula` preserves implication. -/
@[simp, grind =] theorem elimOrderBoundedFormula_imp {A : Set ℕ} {α : Type*} {n : ℕ}
    (φ₁ φ₂ : Language.orderedPresburger[[A]].BoundedFormula α n) :
    elimOrderBoundedFormula (φ₁.imp φ₂) =
      (elimOrderBoundedFormula φ₁).imp (elimOrderBoundedFormula φ₂) := rfl

/-- `elimOrderBoundedFormula` commutes with universal quantification. -/
@[simp, grind =] theorem elimOrderBoundedFormula_all {A : Set ℕ} {α : Type*} {n : ℕ}
    (φ : Language.orderedPresburger[[A]].BoundedFormula α (n + 1)) :
    elimOrderBoundedFormula φ.all = (elimOrderBoundedFormula φ).all := rfl

private lemma orderedPresburger_withConstants_rel_cases {A : Set ℕ}
    {P : ∀ (l : ℕ), Language.orderedPresburger[[A]].Relations l → Prop}
    (h : P 2 ((Language.orderedPresburger.lhomWithConstants A).onRelation
      (leSymb : Language.orderedPresburger.Relations 2))) :
    ∀ (l : ℕ) (R : Language.orderedPresburger[[A]].Relations l), P l R
  | _, Sum.inl (Sum.inl e) => isEmptyElim e
  | 2, Sum.inl (Sum.inr .le) => h
  | _, Sum.inr e => isEmptyElim e

/-- Semantic equivalence of `elimOrderBoundedFormula` over `ℕ` under all variable assignments. -/
@[simp, grind =] theorem realize_elimOrderBoundedFormula {A : Set ℕ} {α : Type*} {n : ℕ}
    (φ : Language.orderedPresburger[[A]].BoundedFormula α n) (v : α → ℕ) (xs : Fin n → ℕ) :
    (elimOrderBoundedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [BoundedFormula.Realize]
  | @rel n l R ts =>
    refine orderedPresburger_withConstants_rel_cases
      (P := fun k S ↦ ∀ us : Fin k → Language.orderedPresburger[[A]].Term (α ⊕ Fin n),
        (elimOrderBoundedFormula (BoundedFormula.rel S us)).Realize v xs ↔
          (BoundedFormula.rel S us).Realize v xs) ?_ l R ts
    intro us
    change (∃' (((elimOrderTerm (us 0)).relabel (Sum.map id Fin.castSucc) +
        Term.var (Sum.inr (Fin.last n))).bdEqual
      ((elimOrderTerm (us 1)).relabel (Sum.map id Fin.castSucc)))).Realize v xs ↔
      (BoundedFormula.rel
        ((Language.orderedPresburger.lhomWithConstants A).onRelation
          (leSymb : Language.orderedPresburger.Relations 2)) us).Realize v xs
    have h0 : ∀ z : ℕ, Sum.elim v (Fin.snoc xs z) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
      fun _ ↦ by ext (a | i) <;> simp
    rw [BoundedFormula.realize_ex]
    simp only [realize_bdEqual, realize_presburgerWithConstants_add, Term.realize_relabel,
      Term.realize_var, Sum.elim_inr, Fin.snoc_last, h0, realize_elimOrderTerm]
    have hrel :
        (BoundedFormula.rel
          ((Language.orderedPresburger.lhomWithConstants A).onRelation
            (leSymb : Language.orderedPresburger.Relations 2)) us).Realize v xs ↔
          (us 0).realize (Sum.elim v xs) ≤ (us 1).realize (Sum.elim v xs) := by
      rw [BoundedFormula.Realize, LHom.map_onRelation, CompatibleOrderedPresburger.relMap_le]
    rw [hrel, le_iff_exists_add]
    exact exists_congr fun z ↦ eq_comm
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

/-- Formula-level specialization of `elimOrderBoundedFormula`. -/
def elimOrderFormula {A : Set ℕ} {α : Type*}
    (φ : Language.orderedPresburger[[A]].Formula α) : Language.presburger[[A]].Formula α :=
  elimOrderBoundedFormula φ

/-- Definitional equation unfolding `elimOrderFormula`. -/
theorem elimOrderFormula_def {A : Set ℕ} {α : Type*}
    (φ : Language.orderedPresburger[[A]].Formula α) :
    elimOrderFormula φ = elimOrderBoundedFormula φ := rfl

/-- Semantic equivalence of `elimOrderFormula` over `ℕ` under all variable assignments. -/
@[simp, grind =] theorem realize_elimOrderFormula {A : Set ℕ} {α : Type*}
    (φ : Language.orderedPresburger[[A]].Formula α) (v : α → ℕ) :
    (elimOrderFormula φ).Realize v ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, elimOrderFormula_def, realize_elimOrderBoundedFormula]

/-- Over `ℕ`, `A`-definability in `Language.orderedPresburger` coincides with `A`-definability in
`Language.presburger`. -/
@[simp, grind =] theorem definable_orderedPresburger_iff_definable_presburger {A : Set ℕ}
    {α : Type*} {s : Set (α → ℕ)} :
    A.Definable Language.orderedPresburger s ↔ A.Definable Language.presburger s := by
  constructor
  · rintro ⟨φ, rfl⟩; refine ⟨elimOrderFormula φ, ?_⟩; ext v; simp [Set.mem_ofPred_eq]
  · exact fun hs ↦ hs.map_expansion Language.presburgerToOrderedPresburgerLHom

/-- Unary `A`-definability in `Language.orderedPresburger` coincides with unary `A`-definability in
`Language.presburger`. -/
@[simp, grind =] theorem definable₁_orderedPresburger_iff_definable₁_presburger {A : Set ℕ}
    {s : Set ℕ} :
    A.Definable₁ Language.orderedPresburger s ↔ A.Definable₁ Language.presburger s :=
  definable_orderedPresburger_iff_definable_presburger

/-- **Ginsburg–Spanier Theorem for Ordered Presburger Arithmetic**: over `ℕ` with `[Finite α]`,
`A`-definability in `Language.orderedPresburger` is equivalent to `IsSemilinearSet s`. -/
theorem definable_orderedPresburger_iff_isSemilinearSet {A : Set ℕ} {α : Type*} [Finite α]
    {s : Set (α → ℕ)} : A.Definable Language.orderedPresburger s ↔ IsSemilinearSet s :=
  definable_orderedPresburger_iff_definable_presburger.trans
    Language.presburger.definable_iff_isSemilinearSet

/-- **Ultimate Periodicity Characterization**: unary `A`-definable subsets of `ℕ` in
`Language.orderedPresburger` are precisely the ultimately periodic sets. -/
theorem definable₁_orderedPresburger_iff_ultimately_periodic {A : Set ℕ} {s : Set ℕ} :
    A.Definable₁ Language.orderedPresburger s ↔ ∃ k, ∃ p > 0, ∀ x ≥ k, x ∈ s ↔ x + p ∈ s :=
  definable₁_orderedPresburger_iff_definable₁_presburger.trans
    Language.presburger.definable₁_iff_ultimately_periodic

/-- Multiplication `{v : Fin 3 → ℕ | v 0 = v 1 * v 2}` is not `A`-definable in
`Language.orderedPresburger` over `ℕ`. -/
theorem mul_not_definable_orderedPresburger {A : Set ℕ} :
    ¬ A.Definable Language.orderedPresburger {v : Fin 3 → ℕ | v 0 = v 1 * v 2} := by
  rw [definable_orderedPresburger_iff_definable_presburger]
  exact Language.presburger.mul_not_definable

/-- Squares `{n : ℕ | ∃ x : ℕ, n = x * x}` are not unary `A`-definable in
`Language.orderedPresburger` over `ℕ`. -/
theorem squares_not_definable₁_orderedPresburger {A : Set ℕ} :
    ¬ A.Definable₁ Language.orderedPresburger {n : ℕ | ∃ x : ℕ, n = x * x} := by
  rw [definable₁_orderedPresburger_iff_ultimately_periodic]
  rintro ⟨k, p, hp, hper⟩
  let m : ℕ := max k p
  have hm_ge_k : k ≤ m * m := (le_max_left k p).trans (Nat.le_mul_self m)
  have hm_ge_p : p ≤ m := le_max_right k p
  obtain ⟨x, hx⟩ := (hper (m * m) hm_ge_k).mp ⟨m, rfl⟩
  by_cases hxm : x ≤ m
  · have hsq : x * x ≤ m * m := Nat.mul_self_le_mul_self hxm
    omega
  · have hsq : (m + 1) * (m + 1) ≤ x * x :=
      Nat.mul_self_le_mul_self (Nat.add_one_le_iff.mpr (not_le.mp hxm))
    have hexpand : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    omega

/-- Prime numbers `{p : ℕ | Nat.Prime p}` are not unary `A`-definable in
`Language.orderedPresburger` over `ℕ`. -/
theorem primes_not_definable₁_orderedPresburger {A : Set ℕ} :
    ¬ A.Definable₁ Language.orderedPresburger {p : ℕ | Nat.Prime p} := by
  rw [definable₁_orderedPresburger_iff_ultimately_periodic]
  rintro ⟨k, d, hd, hper⟩
  obtain ⟨q, hqk, hqprime⟩ := Nat.exists_infinite_primes k
  have hiter : ∀ m : ℕ, Nat.Prime (q + m * d) := fun m ↦ by
    induction m with
    | zero => simpa using hqprime
    | succ m ih =>
      have hge : k ≤ q + m * d := hqk.trans (Nat.le_add_right q (m * d))
      have hstep : q + (m + 1) * d = (q + m * d) + d := by ring
      rw [hstep]; exact (hper (q + m * d) hge).mp ih
  have hcomp : Nat.Prime (q * (1 + d)) := by
    have heq : q + q * d = q * (1 + d) := by ring
    simpa only [heq] using hiter q
  rcases hcomp.eq_one_or_self_of_dvd q (dvd_mul_right q (1 + d)) with hq1 | hqd
  · exact hqprime.ne_one hq1
  · have h1d : 1 + d = 1 := Nat.eq_of_mul_eq_mul_left hqprime.pos (by simpa using hqd.symm)
    omega

end FormulaElimination

end FirstOrder.OrderedPresburger
