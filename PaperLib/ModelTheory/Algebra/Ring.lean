module

public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import PaperLib.ModelTheory.Semantics.Diagram.Basic
public import PaperLib.ModelTheory.Semantics.Diagram.Examples
public import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.ModelTheory.Algebra.Field.Basic

import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NormNum

/-!
# First-Order Theories of Rings, Integral Domains, and Universal Subrings

This module formalizes finite first-order axiomatizations in `FirstOrder.Language.ring` for
associative unital rings (`FirstOrder.Language.Theory.ring`), commutative rings
(`FirstOrder.Language.Theory.commRing`), and integral domains
(`FirstOrder.Language.Theory.integralDomain`), establishes bidirectional model extraction and
morphism/subring equivalences (`FirstOrder.Language.ringEmbeddingEquiv`,
`FirstOrder.Language.ringSubstructureEquivSubring`), proves via fraction fields that integral
domains are the exact models of `FirstOrder.Language.Theory.field.universalConsequences`, and
establishes strict universal Horn product preservation for rings and commutative rings alongside
binary product failure for integral domains and model-completeness / quantifier-elimination
obstructions for commutative rings, integral domains, and fields.

## Main declarations

- `FirstOrder.Ring.RingAxiom`, `FirstOrder.Ring.RingAxiom.toSentence`,
  `FirstOrder.Ring.RingAxiom.toProp`, `FirstOrder.Ring.RingAxiom.realize_toSentence_iff_toProp`,
  `FirstOrder.Language.Theory.ring`: minimal ring axioms and the theory of associative unital rings.
- `FirstOrder.Ring.mulCommSentence`, `FirstOrder.Ring.zeroNeOneSentence`,
  `FirstOrder.Ring.mulEqZeroImpSentence`, `FirstOrder.Language.Theory.commRing`,
  `FirstOrder.Language.Theory.integralDomain`: commutativity, nontriviality, zero-product
  disjunction, and the theories of commutative rings and integral domains.
- `FirstOrder.Ring.ringOfModelRing`, `FirstOrder.Ring.compatibleRingOfModelRing`,
  `FirstOrder.Ring.commRingOfModelCommRing`, `FirstOrder.Ring.compatibleRingOfModelCommRing`,
  `FirstOrder.Ring.nontrivial_of_model_integralDomain`,
  `FirstOrder.Ring.isDomain_of_model_integralDomain`,
  `FirstOrder.Ring.modelIntegralDomain_of_modelField`: bidirectional model extraction and hierarchy.
- `FirstOrder.Language.ringEmbeddingEquiv`, `FirstOrder.Language.ringSubstructureEquivSubring`:
  bijection with injective ring homomorphisms and order isomorphism with `Subring R`.
- `FirstOrder.Language.Theory.model_integralDomain_iff_exists_embedding_field`,
  `FirstOrder.Language.Theory.model_integralDomain_iff_model_universalConsequences_field`,
  `FirstOrder.Language.Theory.model_integralDomain_tfae`,
  `FirstOrder.Language.Theory.models_field_iff_models_integralDomain_of_isUniversal`: fraction-field
  universal consequence theorem (`List.TFAE` and universal sentence equivalence).
- `FirstOrder.Language.Theory.IsUniversalStrictHorn`,
  `FirstOrder.Language.Theory.isStrictHorn_ring`,
  `FirstOrder.Language.Theory.isStrictHorn_commRing`,
  `FirstOrder.Ring.instModelPiRing`, `FirstOrder.Ring.instModelProdRing`,
  `FirstOrder.Ring.instModelPiCommRing`, `FirstOrder.Ring.instModelProdCommRing`,
  `FirstOrder.Ring.int_models_integralDomain`,
  `FirstOrder.Ring.not_int_prod_models_integralDomain`,
  `FirstOrder.Language.Theory.not_isUniversalStrictHorn_integralDomain`: strict universal Horn
  direct-product closure vs. binary product failure on `ℤ × ℤ`.
- `FirstOrder.Language.Theory.not_isModelComplete_commRing`,
  `FirstOrder.Language.Theory.not_isModelComplete_integralDomain`,
  `FirstOrder.Language.Theory.not_isModelComplete_field`,
  `FirstOrder.Language.Theory.not_hasQuantifierElimination_commRing`,
  `FirstOrder.Language.Theory.not_hasQuantifierElimination_integralDomain`: model-completeness and
  quantifier-elimination refutations via `ℤ ↪ ℚ` and `ℚ ↪ ℂ`.
-/

@[expose] public section

universe u v

namespace FirstOrder

namespace Ring

open Language Structure BoundedFormula

/-! ### 1. Ring, Commutative Ring, and Integral Domain Theories -/

/-- Index type for the eight minimal equational axioms of an associative unital ring in
`FirstOrder.Language.ring`. -/
inductive RingAxiom : Type
  /-- Additive associativity axiom `(x + y) + z = x + (y + z)`. -/
  | addAssoc : RingAxiom
  /-- Left additive identity axiom `0 + x = x`. -/
  | zeroAdd : RingAxiom
  /-- Left additive inverse axiom `-x + x = 0`. -/
  | negAddCancel : RingAxiom
  /-- Multiplicative associativity axiom `(x * y) * z = x * (y * z)`. -/
  | mulAssoc : RingAxiom
  /-- Left multiplicative identity axiom `1 * x = x`. -/
  | oneMul : RingAxiom
  /-- Right multiplicative identity axiom `x * 1 = x`. -/
  | mulOne : RingAxiom
  /-- Left distributivity axiom `x * (y + z) = x * y + x * z`. -/
  | leftDistrib : RingAxiom
  /-- Right distributivity axiom `(x + y) * z = x * z + y * z`. -/
  | rightDistrib : RingAxiom
  deriving DecidableEq

/-- Explicit finite enumeration of all eight minimal ring axioms. -/
instance instFintypeRingAxiom : Fintype RingAxiom where
  elems := {.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .oneMul, .mulOne, .leftDistrib,
    .rightDistrib}
  complete := fun ax ↦ by cases ax <;> decide

/-- The universal equational `Language.ring`-sentence corresponding to each minimal ring axiom. -/
@[simp]
def RingAxiom.toSentence : RingAxiom → Language.ring.Sentence
  | .addAssoc => ∀' ∀' ∀' (((&0 + &1) + &2) =' (&0 + (&1 + &2)))
  | .zeroAdd => ∀' (((0 : Language.ring.Term _) + &0) =' &0)
  | .negAddCancel => ∀' ((-&0 + &0) =' 0)
  | .mulAssoc => ∀' ∀' ∀' (((&0 * &1) * &2) =' (&0 * (&1 * &2)))
  | .oneMul => ∀' (((1 : Language.ring.Term _) * &0) =' &0)
  | .mulOne => ∀' ((&0 * (1 : Language.ring.Term _)) =' &0)
  | .leftDistrib => ∀' ∀' ∀' ((&0 * (&1 + &2)) =' ((&0 * &1) + (&0 * &2)))
  | .rightDistrib => ∀' ∀' ∀' (((&0 + &1) * &2) =' ((&0 * &2) + (&1 * &2)))

/-- The algebraic proposition on a carrier `R` corresponding to each minimal ring axiom. -/
@[simp]
def RingAxiom.toProp (R : Type*) [Add R] [Mul R] [Neg R] [Zero R] [One R] :
    RingAxiom → Prop
  | .addAssoc => ∀ x y z : R, (x + y) + z = x + (y + z)
  | .zeroAdd => ∀ x : R, 0 + x = x
  | .negAddCancel => ∀ x : R, -x + x = 0
  | .mulAssoc => ∀ x y z : R, (x * y) * z = x * (y * z)
  | .oneMul => ∀ x : R, 1 * x = x
  | .mulOne => ∀ x : R, x * 1 = x
  | .leftDistrib => ∀ x y z : R, x * (y + z) = x * y + x * z
  | .rightDistrib => ∀ x y z : R, (x + y) * z = x * z + y * z

/-- In any compatible `Language.ring`-structure `R`, `ax.toSentence` holds if and only if
`ax.toProp R` holds. -/
@[grind =]
theorem RingAxiom.realize_toSentence_iff_toProp {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [CompatibleRing R] (ax : RingAxiom) :
    R ⊨ ax.toSentence ↔ ax.toProp R := by
  cases ax <;> simp [Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Every minimal ring axiom sentence is universal (`IsUniversal`). -/
theorem RingAxiom.isUniversal_toSentence (ax : RingAxiom) : ax.toSentence.IsUniversal := by
  cases ax <;>
    first
    | exact (IsAtomic.equal _ _).isUniversal.all.all.all
    | exact (IsAtomic.equal _ _).isUniversal.all

/-- The first-order theory of associative unital rings over `Language.ring`. -/
def _root_.FirstOrder.Language.Theory.ring : Language.ring.Theory :=
  Set.range RingAxiom.toSentence

/-- Definitional equation for `FirstOrder.Language.Theory.ring`. -/
theorem _root_.FirstOrder.Language.Theory.ring_def :
    Theory.ring = Set.range RingAxiom.toSentence := rfl

/-- Membership characterization for `FirstOrder.Language.Theory.ring`. -/
@[simp, grind =]
theorem _root_.FirstOrder.Language.Theory.mem_ring_iff {σ : Language.ring.Sentence} :
    σ ∈ Theory.ring ↔ ∃ ax : RingAxiom, ax.toSentence = σ := Iff.rfl

/-- Multiplicative commutativity sentence `∀ x ∀ y, x * y = y * x` in `Language.ring`. -/
def mulCommSentence : Language.ring.Sentence :=
  ∀' ∀' ((&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2)) =' (&1 * &0))

/-- Definitional equation for `mulCommSentence`. -/
theorem mulCommSentence_def :
    mulCommSentence = ∀' ∀' ((&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2)) =' (&1 * &0)) := rfl

/-- `mulCommSentence` holds in a compatible `Language.ring`-structure `R` iff multiplication is
commutative. -/
@[simp, grind =]
theorem realize_mulCommSentence_iff {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [CompatibleRing R] :
    R ⊨ mulCommSentence ↔ ∀ x y : R, x * y = y * x := by
  simp [mulCommSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- `mulCommSentence` is a universal sentence. -/
theorem isUniversal_mulCommSentence : mulCommSentence.IsUniversal :=
  (IsAtomic.equal _ _).isUniversal.all.all

/-- The first-order theory of commutative rings over `Language.ring`. -/
def _root_.FirstOrder.Language.Theory.commRing : Language.ring.Theory :=
  Theory.ring ∪ {mulCommSentence}

/-- Definitional equation for `FirstOrder.Language.Theory.commRing`. -/
theorem _root_.FirstOrder.Language.Theory.commRing_def :
    Theory.commRing = Theory.ring ∪ {mulCommSentence} := rfl

/-- Membership characterization for `FirstOrder.Language.Theory.commRing`. -/
@[simp, grind =]
theorem _root_.FirstOrder.Language.Theory.mem_commRing_iff {σ : Language.ring.Sentence} :
    σ ∈ Theory.commRing ↔ σ ∈ Theory.ring ∨ σ = mulCommSentence := by
  rw [Theory.commRing, Set.mem_union, Set.mem_singleton_iff]

/-- Nontriviality sentence `¬(0 = 1)` in `Language.ring`. -/
def zeroNeOneSentence : Language.ring.Sentence :=
  ∼((0 : Language.ring.Term (Empty ⊕ Fin 0)) =' 1)

/-- Definitional equation for `zeroNeOneSentence`. -/
theorem zeroNeOneSentence_def :
    zeroNeOneSentence = ∼((0 : Language.ring.Term (Empty ⊕ Fin 0)) =' 1) := rfl

/-- `zeroNeOneSentence` holds in a compatible `Language.ring`-structure `R` iff `(0 : R) ≠ 1`. -/
@[simp, grind =]
theorem realize_zeroNeOneSentence_iff {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [CompatibleRing R] :
    R ⊨ zeroNeOneSentence ↔ (0 : R) ≠ 1 := by
  simp [zeroNeOneSentence, Sentence.Realize, Formula.Realize]

/-- `zeroNeOneSentence` is quantifier-free and universal. -/
theorem isUniversal_zeroNeOneSentence : zeroNeOneSentence.IsUniversal :=
  (IsAtomic.equal _ _).isQF.not.isUniversal

/-- Zero-product disjunction sentence `∀ x ∀ y, (x * y = 0 → x = 0 ∨ y = 0)` in `Language.ring`. -/
def mulEqZeroImpSentence : Language.ring.Sentence :=
  ∀' ∀' (((&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2)) =' 0) ⟹ ((&0 =' 0) ⊔ (&1 =' 0)))

/-- Definitional equation for `mulEqZeroImpSentence`. -/
theorem mulEqZeroImpSentence_def :
    mulEqZeroImpSentence =
      ∀' ∀' (((&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2)) =' 0) ⟹ ((&0 =' 0) ⊔ (&1 =' 0))) :=
  rfl

/-- `mulEqZeroImpSentence` holds in a compatible `Language.ring`-structure `R` iff `R` has no
nonzero zero divisors (`∀ x y : R, x * y = 0 → x = 0 ∨ y = 0`). -/
@[simp, grind =]
theorem realize_mulEqZeroImpSentence_iff {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [CompatibleRing R] :
    R ⊨ mulEqZeroImpSentence ↔ ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0 := by
  simp [mulEqZeroImpSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- `mulEqZeroImpSentence` is a universal sentence. -/
theorem isUniversal_mulEqZeroImpSentence : mulEqZeroImpSentence.IsUniversal :=
  (((IsAtomic.equal _ _).isQF).imp
    (((IsAtomic.equal _ _).isQF).sup ((IsAtomic.equal _ _).isQF))).isUniversal.all.all

/-- The first-order theory of integral domains over `Language.ring`, obtained by adjoining
`zeroNeOneSentence` and `mulEqZeroImpSentence` to `Theory.commRing`. -/
def _root_.FirstOrder.Language.Theory.integralDomain : Language.ring.Theory :=
  Theory.commRing ∪ {zeroNeOneSentence, mulEqZeroImpSentence}

/-- Definitional equation for `FirstOrder.Language.Theory.integralDomain`. -/
theorem _root_.FirstOrder.Language.Theory.integralDomain_def :
    Theory.integralDomain = Theory.commRing ∪ {zeroNeOneSentence, mulEqZeroImpSentence} := rfl

/-- Membership characterization for `FirstOrder.Language.Theory.integralDomain`. -/
@[simp, grind =]
theorem _root_.FirstOrder.Language.Theory.mem_integralDomain_iff {σ : Language.ring.Sentence} :
    σ ∈ Theory.integralDomain ↔
      σ ∈ Theory.commRing ∨ σ = zeroNeOneSentence ∨ σ = mulEqZeroImpSentence := by
  rw [Theory.integralDomain, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

/-! ### 2. Hierarchy Inclusions, Universal Complexity, and Bidirectional Model Extraction -/

/-- `Theory.ring` is contained in `Theory.commRing`. -/
theorem _root_.FirstOrder.Language.Theory.ring_subset_commRing :
    Theory.ring ⊆ Theory.commRing := Set.subset_union_left

/-- `Theory.commRing` is contained in `Theory.integralDomain`. -/
theorem _root_.FirstOrder.Language.Theory.commRing_subset_integralDomain :
    Theory.commRing ⊆ Theory.integralDomain := Set.subset_union_left

/-- `Theory.ring` is contained in `Theory.integralDomain`. -/
theorem _root_.FirstOrder.Language.Theory.ring_subset_integralDomain :
    Theory.ring ⊆ Theory.integralDomain :=
  Theory.ring_subset_commRing.trans Theory.commRing_subset_integralDomain

end Ring

end FirstOrder

namespace FirstOrder.Language.Theory

open FirstOrder.Ring

/-- `Theory.ring` is a universal (`Π₁`) first-order theory. -/
instance instIsUniversalRing : Theory.ring.IsUniversal :=
  ⟨by rintro _ ⟨ax, rfl⟩; exact ax.isUniversal_toSentence⟩

/-- `Theory.commRing` is a universal (`Π₁`) first-order theory. -/
instance instIsUniversalCommRing : Theory.commRing.IsUniversal :=
  ⟨by
    rintro σ hσ
    rcases Theory.mem_commRing_iff.mp hσ with hR | rfl
    · exact Theory.IsUniversal.isUniversal_of_mem hR
    · exact isUniversal_mulCommSentence⟩

/-- `Theory.integralDomain` is a universal (`Π₁`) first-order theory. -/
instance instIsUniversalIntegralDomain : Theory.integralDomain.IsUniversal :=
  ⟨by
    rintro σ hσ
    rcases Theory.mem_integralDomain_iff.mp hσ with hCR | rfl | rfl
    · exact Theory.IsUniversal.isUniversal_of_mem hCR
    · exact isUniversal_zeroNeOneSentence
    · exact isUniversal_mulEqZeroImpSentence⟩

end FirstOrder.Language.Theory

namespace FirstOrder

namespace Ring

open Language Structure BoundedFormula

/-- Every compatible associative unital ring models `Theory.ring`. -/
instance instModelRingOfCompatibleRing {R : Type*} [_root_.Ring R] [CompatibleRing R] :
    R ⊨ Theory.ring where
  realize_of_mem := by
    rintro _ ⟨ax, rfl⟩
    rw [ax.realize_toSentence_iff_toProp]
    cases ax with
    | addAssoc => exact add_assoc
    | zeroAdd => exact zero_add
    | negAddCancel => exact neg_add_cancel
    | mulAssoc => exact mul_assoc
    | oneMul => exact one_mul
    | mulOne => exact mul_one
    | leftDistrib => exact mul_add
    | rightDistrib => exact add_mul

/-- Every compatible commutative ring models `Theory.commRing`. -/
instance instModelCommRingOfCompatibleRing {R : Type*} [CommRing R] [CompatibleRing R] :
    R ⊨ Theory.commRing := by
  refine Theory.model_union_iff.mpr ⟨inferInstance, ?_⟩
  rw [Theory.model_singleton_iff, realize_mulCommSentence_iff]
  exact mul_comm

/-- Every compatible commutative integral domain models `Theory.integralDomain`. -/
instance instModelIntegralDomainOfCompatibleRing {R : Type*}
    [CommRing R] [IsDomain R] [CompatibleRing R] : R ⊨ Theory.integralDomain := by
  refine Theory.model_union_iff.mpr ⟨inferInstance, ⟨?_⟩⟩
  rintro σ (rfl | rfl)
  · exact realize_zeroNeOneSentence_iff.mpr zero_ne_one
  · exact realize_mulEqZeroImpSentence_iff.mpr fun _ _ ↦ mul_eq_zero.mp

/-- Every minimal ring axiom holds in a compatible model of `Theory.ring`. -/
theorem RingAxiom.toProp_of_model {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [CompatibleRing R] [R ⊨ Theory.ring]
    (ax : RingAxiom) : ax.toProp R :=
  ax.realize_toSentence_iff_toProp.mp
    (Theory.realize_sentence_of_mem Theory.ring (Set.mem_range_self ax))

/-- Every model of `Theory.commRing` is a model of `Theory.ring`. -/
instance modelRing_of_modelCommRing (R : Type*) [Language.ring.Structure R]
    [h : R ⊨ Theory.commRing] : R ⊨ Theory.ring :=
  h.mono Theory.ring_subset_commRing

/-- Every model of `Theory.integralDomain` is a model of `Theory.commRing`. -/
instance modelCommRing_of_modelIntegralDomain (R : Type*) [Language.ring.Structure R]
    [h : R ⊨ Theory.integralDomain] : R ⊨ Theory.commRing :=
  h.mono Theory.commRing_subset_integralDomain

/-- Every model of `Theory.integralDomain` is a model of `Theory.ring`. -/
theorem modelRing_of_modelIntegralDomain (R : Type*) [Language.ring.Structure R]
    [R ⊨ Theory.integralDomain] : R ⊨ Theory.ring := inferInstance

section ExtractRing

attribute [local instance] addOfRingStructure mulOfRingStructure negOfRingStructure
  zeroOfRingStructure oneOfRingStructure compatibleRingOfRingStructure

/-- Canonical `_root_.Ring` structure extracted from a `Language.ring`-structure modeling
`Theory.ring`. -/
@[instance_reducible]
def ringOfModelRing (R : Type*) [Language.ring.Structure R] [R ⊨ Theory.ring] : _root_.Ring R :=
  _root_.Ring.ofMinimalAxioms
    (RingAxiom.toProp_of_model .addAssoc)
    (RingAxiom.toProp_of_model .zeroAdd)
    (RingAxiom.toProp_of_model .negAddCancel)
    (RingAxiom.toProp_of_model .mulAssoc)
    (RingAxiom.toProp_of_model .oneMul)
    (RingAxiom.toProp_of_model .mulOne)
    (RingAxiom.toProp_of_model .leftDistrib)
    (RingAxiom.toProp_of_model .rightDistrib)

end ExtractRing

section CompatibleRingOfModelRing

attribute [local instance] ringOfModelRing

/-- Compatibility of `ringOfModelRing R` with the given `Language.ring.Structure` on `R`. -/
@[instance_reducible]
def compatibleRingOfModelRing (R : Type*) [Language.ring.Structure R] [R ⊨ Theory.ring] :
    CompatibleRing R :=
  compatibleRingOfRingStructure R

end CompatibleRingOfModelRing

section ExtractCommRing

attribute [local instance] addOfRingStructure mulOfRingStructure negOfRingStructure
  zeroOfRingStructure oneOfRingStructure compatibleRingOfRingStructure

/-- Canonical `CommRing` structure extracted from a `Language.ring`-structure modeling
`Theory.commRing`. -/
@[instance_reducible]
def commRingOfModelCommRing (R : Type*) [Language.ring.Structure R] [R ⊨ Theory.commRing] :
    CommRing R :=
  CommRing.ofMinimalAxioms
    (RingAxiom.toProp_of_model .addAssoc)
    (RingAxiom.toProp_of_model .zeroAdd)
    (RingAxiom.toProp_of_model .negAddCancel)
    (RingAxiom.toProp_of_model .mulAssoc)
    (realize_mulCommSentence_iff.mp
      (Theory.realize_sentence_of_mem Theory.commRing (Set.mem_union_right _ rfl)))
    (RingAxiom.toProp_of_model .oneMul)
    (RingAxiom.toProp_of_model .leftDistrib)

end ExtractCommRing

section CompatibleRingOfModelCommRing

attribute [local instance] commRingOfModelCommRing

/-- Compatibility of `commRingOfModelCommRing R` with the given `Language.ring.Structure` on `R`. -/
@[instance_reducible]
def compatibleRingOfModelCommRing (R : Type*) [Language.ring.Structure R] [R ⊨ Theory.commRing] :
    CompatibleRing R :=
  compatibleRingOfRingStructure R

end CompatibleRingOfModelCommRing

/-- Any compatible ring modeling `Theory.integralDomain` is nontrivial (`0 ≠ 1`). -/
theorem nontrivial_of_model_integralDomain (R : Type*) [_root_.Ring R] [CompatibleRing R]
    [R ⊨ Theory.integralDomain] : Nontrivial R := by
  have h01 : R ⊨ zeroNeOneSentence :=
    Theory.realize_sentence_of_mem Theory.integralDomain
      (Set.mem_union_right _ (Set.mem_insert _ _))
  exact ⟨⟨0, 1, realize_zeroNeOneSentence_iff.mp h01⟩⟩

/-- Any compatible commutative ring modeling `Theory.integralDomain` is an integral domain
(`IsDomain R`). -/
theorem isDomain_of_model_integralDomain (R : Type*) [CommRing R] [CompatibleRing R]
    [R ⊨ Theory.integralDomain] : IsDomain R := by
  have _ : Nontrivial R := nontrivial_of_model_integralDomain R
  have hnzd : R ⊨ mulEqZeroImpSentence :=
    Theory.realize_sentence_of_mem Theory.integralDomain
      (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl))
  have _ : NoZeroDivisors R := ⟨fun {x y} ↦ realize_mulEqZeroImpSentence_iff.mp hnzd x y⟩
  exact NoZeroDivisors.to_isDomain R

/-- Every model of `Theory.field` models `Theory.integralDomain` (hence also `Theory.commRing` and
`Theory.ring`). -/
instance modelIntegralDomain_of_modelField (K : Type*) [Language.ring.Structure K]
    [K ⊨ Theory.field] : K ⊨ Theory.integralDomain := by
  let _ : _root_.Field K := FirstOrder.Field.fieldOfModelField K
  let _ : CompatibleRing K := FirstOrder.Field.compatibleRingOfModelField K
  exact inferInstance

end Ring

/-! ### 3. Ring Embeddings, Subrings, and Fraction-Field Universal Consequences -/

namespace Language

open FirstOrder.Ring BoundedFormula

/-- Canonical equivalence between `Language.ring`-embeddings `R ↪[Language.ring] S` and injective
ring homomorphisms `{f : R →+* S // Function.Injective f}` between compatible rings. -/
def ringEmbeddingEquiv (R S : Type*) [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] :
    (R ↪[Language.ring] S) ≃ {f : R →+* S // Function.Injective f} where
  toFun f := ⟨ringHomEquiv R S f.toHom, f.injective⟩
  invFun f := Embedding.ofInjective (f := (ringHomEquiv R S).symm f.val) f.property
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

/-- Definitional equation for `ringEmbeddingEquiv`. -/
theorem ringEmbeddingEquiv_def {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R ↪[Language.ring] S) :
    ringEmbeddingEquiv R S f = ⟨ringHomEquiv R S f.toHom, f.injective⟩ := rfl

/-- Evaluation of the ring homomorphism `ringEmbeddingEquiv R S f` at `x` equals `f x`. -/
@[simp, grind =]
theorem ringEmbeddingEquiv_apply {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R ↪[Language.ring] S) (x : R) :
    (ringEmbeddingEquiv R S f).val x = f x := rfl

/-- Underlying ring homomorphism of `ringEmbeddingEquiv R S f` equals `ringHomEquiv R S f.toHom`. -/
@[simp, grind =]
theorem coe_ringEmbeddingEquiv_apply {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R ↪[Language.ring] S) :
    (ringEmbeddingEquiv R S f).val = ringHomEquiv R S f.toHom := rfl

/-- Evaluation of the inverse `(ringEmbeddingEquiv R S).symm f` at `x` equals `f.1 x`. -/
@[simp, grind =]
theorem ringEmbeddingEquiv_symm_apply {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S]
    (f : {f : R →+* S // Function.Injective f}) (x : R) :
    (ringEmbeddingEquiv R S).symm f x = f.val x := rfl

/-- Canonical order isomorphism between first-order `Language.ring`-substructures of a compatible
ring `R` and bundled algebraic subrings `Subring R`. -/
def ringSubstructureEquivSubring (R : Type*) [NonAssocRing R] [CompatibleRing R] :
    Language.ring.Substructure R ≃o Subring R where
  toFun S :=
    { carrier := S
      zero_mem' := by simpa using S.fun_mem zeroFunc ![] finZeroElim
      one_mem' := by simpa using S.fun_mem oneFunc ![] finZeroElim
      add_mem' := fun {x y} hx hy ↦ by
        simpa using S.fun_mem addFunc ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
      mul_mem' := fun {x y} hx hy ↦ by
        simpa using S.fun_mem mulFunc ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
      neg_mem' := fun {x} hx ↦ by
        simpa using S.fun_mem negFunc ![x] (Fin.forall_fin_one.mpr hx) }
  invFun S :=
    { carrier := S
      fun_mem := fun {_} f x hx ↦ by
        cases f with
        | add => simpa using S.add_mem (hx 0) (hx 1)
        | mul => simpa using S.mul_mem (hx 0) (hx 1)
        | neg => simpa using S.neg_mem (hx 0)
        | zero => simp [S.zero_mem]
        | one => simp [S.one_mem] }
  left_inv S := by ext x; rfl
  right_inv S := by ext x; rfl
  map_rel_iff' := Iff.rfl

/-- Underlying carrier set of `ringSubstructureEquivSubring R S` equals the carrier of `S`. -/
@[simp, grind =]
theorem coe_ringSubstructureEquivSubring_apply {R : Type*} [NonAssocRing R] [CompatibleRing R]
    (S : Language.ring.Substructure R) :
    (ringSubstructureEquivSubring R S : Set R) = S := rfl

/-- Membership in `ringSubstructureEquivSubring R S` is equivalent to membership in `S`. -/
@[simp, grind =]
theorem mem_ringSubstructureEquivSubring_apply {R : Type*} [NonAssocRing R] [CompatibleRing R]
    (S : Language.ring.Substructure R) (x : R) :
    x ∈ ringSubstructureEquivSubring R S ↔ x ∈ S := Iff.rfl

/-- Underlying carrier set of `(ringSubstructureEquivSubring R).symm S` equals the carrier of
`S`. -/
@[simp, grind =]
theorem coe_ringSubstructureEquivSubring_symm_apply {R : Type*} [NonAssocRing R] [CompatibleRing R]
    (S : Subring R) :
    ((ringSubstructureEquivSubring R).symm S : Set R) = S := rfl

/-- Membership in `(ringSubstructureEquivSubring R).symm S` is equivalent to membership in `S`. -/
@[simp, grind =]
theorem mem_ringSubstructureEquivSubring_symm_apply {R : Type*} [NonAssocRing R] [CompatibleRing R]
    (S : Subring R) (x : R) :
    x ∈ (ringSubstructureEquivSubring R).symm S ↔ x ∈ S := Iff.rfl

namespace Theory

/-- A `Language.ring`-structure `R : Type u` models `Theory.integralDomain` if and only if `R`
embeds via a `Language.ring`-embedding into some model `K : Type u` of `Theory.field`. -/
theorem model_integralDomain_iff_exists_embedding_field {R : Type u} [Language.ring.Structure R] :
    R ⊨ Theory.integralDomain ↔
      ∃ (K : Type u) (_ : Language.ring.Structure K) (_ : K ⊨ Theory.field),
        Nonempty (R ↪[Language.ring] K) := by
  refine ⟨fun _ ↦ ?_, fun ⟨K, _, _, ⟨emb⟩⟩ ↦ ?_⟩
  · let _ : CommRing R := commRingOfModelCommRing R
    let _ : CompatibleRing R := compatibleRingOfModelCommRing R
    have _ : IsDomain R := isDomain_of_model_integralDomain R
    let _ : CompatibleRing (FractionRing R) := compatibleRingOfRing (FractionRing R)
    let emb : R ↪[Language.ring] FractionRing R :=
      (ringEmbeddingEquiv R (FractionRing R)).symm
        ⟨algebraMap R (FractionRing R), IsFractionRing.injective R (FractionRing R)⟩
    exact ⟨FractionRing R, inferInstance, inferInstance, ⟨emb⟩⟩
  · exact Theory.IsUniversal.models_of_embedding emb

/-- A `Language.ring`-structure `R : Type u` models `Theory.integralDomain` if and only if `R`
models the universal consequences `Theory.field.universalConsequences` of the theory of fields. -/
theorem model_integralDomain_iff_model_universalConsequences_field {R : Type u}
    [Language.ring.Structure R] :
    R ⊨ Theory.integralDomain ↔ R ⊨ Theory.field.universalConsequences := by
  rw [model_integralDomain_iff_exists_embedding_field,
    model_universalConsequences_iff_exists_embedding]
  refine ⟨fun ⟨K, strK, modK, ⟨emb⟩⟩ ↦ ?_, fun ⟨K, strK, _, modK, ⟨emb⟩⟩ ↦
    ⟨K, strK, modK, ⟨emb⟩⟩⟩
  let _ : Language.ring.Structure K := strK
  let _ : _root_.Field K := FirstOrder.Field.fieldOfModelField K
  exact ⟨K, strK, inferInstance, modK, ⟨emb⟩⟩

/-- Three-way fraction-field universal consequence equivalence (`List.TFAE`) for any
`Language.ring`-structure `R : Type u`: modeling `Theory.integralDomain`, embedding into a model of
`Theory.field`, and modeling `Theory.field.universalConsequences`. -/
theorem model_integralDomain_tfae (R : Type u) [Language.ring.Structure R] :
    List.TFAE
      [R ⊨ Theory.integralDomain,
       ∃ (K : Type u) (_ : Language.ring.Structure K) (_ : K ⊨ Theory.field),
         Nonempty (R ↪[Language.ring] K),
       R ⊨ Theory.field.universalConsequences] := by
  tfae_have 1 ↔ 2 := model_integralDomain_iff_exists_embedding_field
  tfae_have 1 ↔ 3 := model_integralDomain_iff_model_universalConsequences_field
  tfae_finish

/-- Every universal `Language.ring`-sentence `σ` is semantically entailed by `Theory.field` if and
only if it is semantically entailed by `Theory.integralDomain`. -/
theorem models_field_iff_models_integralDomain_of_isUniversal {σ : Language.ring.Sentence}
    (hσ : σ.IsUniversal) :
    (Theory.field ⊨ᵇ σ) ↔ (Theory.integralDomain ⊨ᵇ σ) := by
  refine ⟨fun hF ↦ models_sentence_iff.mpr fun R ↦ ?_,
    fun hD ↦ models_sentence_iff.mpr fun K ↦ ?_⟩
  · have _ : (R : Type) ⊨ Theory.field.universalConsequences :=
      model_integralDomain_iff_model_universalConsequences_field.mp R.is_model
    exact realize_sentence_of_mem Theory.field.universalConsequences ⟨hσ, hF⟩
  · have _ : (K : Type) ⊨ Theory.integralDomain := inferInstance
    exact hD.realize_sentence K

/-! ### 4. Strict Horn Product Preservation and Model-Completeness / QE Obstructions -/

/-- A first-order theory `T` is *strict universal Horn* (`IsUniversalStrictHorn`) if every sentence
in `T` has the form `φ.alls` for a strict Horn matrix `φ` (`BoundedFormula.IsStrictHornMatrix`). -/
class IsUniversalStrictHorn {L : Language} (T : L.Theory) : Prop where
  /-- Every axiom of `T` is the universal closure of a strict Horn matrix. -/
  exists_isStrictHorn_alls :
    ∀ ⦃σ : L.Sentence⦄, σ ∈ T → ∃ (n : ℕ) (φ : L.BoundedFormula Empty n),
      φ.IsStrictHornMatrix ∧ σ = φ.alls

/-- Characterization of `IsUniversalStrictHorn` via universal closures of strict Horn matrices. -/
@[simp, grind =]
theorem isUniversalStrictHorn_iff {L : Language} {T : L.Theory} :
    T.IsUniversalStrictHorn ↔
      ∀ σ ∈ T, ∃ (n : ℕ) (φ : L.BoundedFormula Empty n), φ.IsStrictHornMatrix ∧ σ = φ.alls :=
  ⟨fun h ↦ h.exists_isStrictHorn_alls, fun h ↦ ⟨h⟩⟩

/-- Every strict universal Horn theory is closed under arbitrary indexed direct products
`∀ i, M i` (including over an empty index type). -/
theorem IsUniversalStrictHorn.model_pi {L : Language} {T : L.Theory}
    (hT : T.IsUniversalStrictHorn) {ι : Type*} {M : ι → Type*}
    [∀ i, L.Structure (M i)] (hM : ∀ i, M i ⊨ T) : (∀ i, M i) ⊨ T :=
  ⟨fun _ hσ ↦ by
    obtain ⟨_, φ, hφ, rfl⟩ := hT.exists_isStrictHorn_alls hσ
    exact hφ.realize_pi fun i ↦ (hM i).realize_of_mem _ hσ⟩

/-- Every strict universal Horn theory is closed under binary direct products `M × N`. -/
theorem IsUniversalStrictHorn.model_prod {L : Language} {T : L.Theory}
    (hT : T.IsUniversalStrictHorn) {M : Type u} {N : Type v}
    [L.Structure M] [L.Structure N] (hM : M ⊨ T) (hN : N ⊨ T) : (M × N) ⊨ T :=
  ⟨fun _ hσ ↦ by
    obtain ⟨_, φ, hφ, rfl⟩ := hT.exists_isStrictHorn_alls hσ
    exact hφ.realize_prod (hM.realize_of_mem _ hσ) (hN.realize_of_mem _ hσ)⟩

/-- Every minimal ring axiom sentence `ax.toSentence` has the strict universal Horn form `φ.alls`
with `φ.IsStrictHornMatrix`. -/
theorem _root_.FirstOrder.Ring.RingAxiom.exists_isStrictHorn_alls (ax : RingAxiom) :
    ∃ (n : ℕ) (φ : Language.ring.BoundedFormula Empty n),
      φ.IsStrictHornMatrix ∧ ax.toSentence = φ.alls := by
  cases ax with
  | addAssoc => exact ⟨3, _, .of_isAtomic (.equal _ _), rfl⟩
  | zeroAdd => exact ⟨1, _, .of_isAtomic (.equal _ _), rfl⟩
  | negAddCancel => exact ⟨1, _, .of_isAtomic (.equal _ _), rfl⟩
  | mulAssoc => exact ⟨3, _, .of_isAtomic (.equal _ _), rfl⟩
  | oneMul => exact ⟨1, _, .of_isAtomic (.equal _ _), rfl⟩
  | mulOne => exact ⟨1, _, .of_isAtomic (.equal _ _), rfl⟩
  | leftDistrib => exact ⟨3, _, .of_isAtomic (.equal _ _), rfl⟩
  | rightDistrib => exact ⟨3, _, .of_isAtomic (.equal _ _), rfl⟩

/-- `Theory.ring` is a strict universal Horn theory. -/
instance isStrictHorn_ring : Theory.ring.IsUniversalStrictHorn :=
  ⟨by rintro _ ⟨ax, rfl⟩; exact ax.exists_isStrictHorn_alls⟩

/-- `Theory.commRing` is a strict universal Horn theory. -/
instance isStrictHorn_commRing : Theory.commRing.IsUniversalStrictHorn :=
  ⟨by
    rintro σ hσ
    rcases mem_commRing_iff.mp hσ with hR | rfl
    · exact isStrictHorn_ring.exists_isStrictHorn_alls hR
    · exact ⟨2, _, .of_isAtomic (.equal _ _), rfl⟩⟩

end Theory

end Language

namespace Ring

open Language Structure BoundedFormula

/-- `Theory.ring` is closed under arbitrary indexed direct products `∀ i, R i` (including over an
empty index type). -/
instance instModelPiRing {ι : Type*} {R : ι → Type*} [∀ i, Language.ring.Structure (R i)]
    [hR : ∀ i, R i ⊨ Theory.ring] : (∀ i, R i) ⊨ Theory.ring :=
  Theory.isStrictHorn_ring.model_pi hR

/-- `Theory.ring` is closed under binary direct products `R × S`. -/
instance instModelProdRing {R : Type u} {S : Type v}
    [Language.ring.Structure R] [Language.ring.Structure S]
    [hR : R ⊨ Theory.ring] [hS : S ⊨ Theory.ring] : (R × S) ⊨ Theory.ring :=
  Theory.isStrictHorn_ring.model_prod hR hS

/-- `Theory.commRing` is closed under arbitrary indexed direct products `∀ i, R i` (including over
an empty index type). -/
instance instModelPiCommRing {ι : Type*} {R : ι → Type*} [∀ i, Language.ring.Structure (R i)]
    [hR : ∀ i, R i ⊨ Theory.commRing] : (∀ i, R i) ⊨ Theory.commRing :=
  Theory.isStrictHorn_commRing.model_pi hR

/-- `Theory.commRing` is closed under binary direct products `R × S`. -/
instance instModelProdCommRing {R : Type u} {S : Type v}
    [Language.ring.Structure R] [Language.ring.Structure S]
    [hR : R ⊨ Theory.commRing] [hS : S ⊨ Theory.commRing] : (R × S) ⊨ Theory.commRing :=
  Theory.isStrictHorn_commRing.model_prod hR hS

/-- The direct-product `Language.ring`-structure on `R × S` is compatible with the coordinatewise
ring operations on `R × S`. -/
instance instCompatibleRingProd {R : Type u} {S : Type v}
    [Add R] [Mul R] [Neg R] [One R] [Zero R] [CompatibleRing R]
    [Add S] [Mul S] [Neg S] [One S] [Zero S] [CompatibleRing S] :
    CompatibleRing (R × S) where
  funMap_add _ := Prod.ext (by simp) (by simp)
  funMap_mul _ := Prod.ext (by simp) (by simp)
  funMap_neg _ := Prod.ext (by simp) (by simp)
  funMap_zero _ := Prod.ext (by simp) (by simp)
  funMap_one _ := Prod.ext (by simp) (by simp)

/-- `ℤ` equipped with its canonical compatible `Language.ring`-structure models
`Theory.integralDomain`. -/
theorem int_models_integralDomain :
    let _ := compatibleRingOfRing ℤ
    ℤ ⊨ Theory.integralDomain := by
  intro _
  exact inferInstance

/-- `ℤ × ℤ` equipped with its direct-product `Language.ring`-structure fails to model
`Theory.integralDomain`, witnessed by `(1, 0) * (0, 1) = (0, 0)`. -/
theorem not_int_prod_models_integralDomain :
    let _ := compatibleRingOfRing ℤ
    ¬ (ℤ × ℤ) ⊨ Theory.integralDomain := by
  intro _ hmod
  have hnzd : (ℤ × ℤ) ⊨ mulEqZeroImpSentence :=
    hmod.realize_of_mem mulEqZeroImpSentence
      (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl))
  have hmul := realize_mulEqZeroImpSentence_iff.mp hnzd ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ)) rfl
  rcases hmul with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst h1)
  · exact one_ne_zero (congrArg Prod.snd h2)

/-- Existential sentence `∃ y, (1 + 1) * y = 1` asserting invertibility of `2` in
`Language.ring`. -/
def doubleEqOneSentence : Language.ring.Sentence :=
  ∃' (((1 + 1 : Language.ring.Term (Empty ⊕ Fin 1)) * &0) =' 1)

/-- Definitional equation for `doubleEqOneSentence`. -/
theorem doubleEqOneSentence_def :
    doubleEqOneSentence = ∃' (((1 + 1 : Language.ring.Term (Empty ⊕ Fin 1)) * &0) =' 1) := rfl

/-- `doubleEqOneSentence` holds in a compatible `Language.ring`-structure `R` iff `1 + 1` has a
right inverse in `R`. -/
@[simp, grind =]
theorem realize_doubleEqOneSentence_iff {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [CompatibleRing R] :
    R ⊨ doubleEqOneSentence ↔ ∃ y : R, (1 + 1) * y = 1 := by
  simp [doubleEqOneSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Existential sentence `∃ y, y * y + 1 = 0` asserting a square root of `-1` in `Language.ring`. -/
def sqAddOneEqZeroSentence : Language.ring.Sentence :=
  ∃' (((&0 * &0 : Language.ring.Term (Empty ⊕ Fin 1)) + 1) =' 0)

/-- Definitional equation for `sqAddOneEqZeroSentence`. -/
theorem sqAddOneEqZeroSentence_def :
    sqAddOneEqZeroSentence = ∃' (((&0 * &0 : Language.ring.Term (Empty ⊕ Fin 1)) + 1) =' 0) := rfl

/-- `sqAddOneEqZeroSentence` holds in a compatible `Language.ring`-structure `R` iff `-1` has a
square root in `R` (written `y * y + 1 = 0`). -/
@[simp, grind =]
theorem realize_sqAddOneEqZeroSentence_iff {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [CompatibleRing R] :
    R ⊨ sqAddOneEqZeroSentence ↔ ∃ y : R, y * y + 1 = 0 := by
  simp [sqAddOneEqZeroSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

end Ring

namespace Language.Theory

open FirstOrder.Ring

/-- `Theory.integralDomain` is not a strict universal Horn theory (since `ℤ ⊨ Theory.integralDomain`
while `¬ (ℤ × ℤ) ⊨ Theory.integralDomain`). -/
theorem not_isUniversalStrictHorn_integralDomain :
    ¬ Theory.integralDomain.IsUniversalStrictHorn := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  exact fun hH ↦ not_int_prod_models_integralDomain
    (hH.model_prod int_models_integralDomain int_models_integralDomain)

private lemma not_elementary_int_to_rat :
    let _ := compatibleRingOfRing ℤ
    let _ := compatibleRingOfRing ℚ
    ¬ Nonempty (ℤ ↪ₑ[Language.ring] ℚ) := by
  rintro _ _ ⟨g⟩
  have hQ : ℚ ⊨ doubleEqOneSentence :=
    realize_doubleEqOneSentence_iff.mpr ⟨1 / 2, by norm_num⟩
  have hZ : ℤ ⊨ doubleEqOneSentence := (g.map_sentence doubleEqOneSentence).mpr hQ
  obtain ⟨y, hy⟩ := realize_doubleEqOneSentence_iff.mp hZ
  omega

/-- `Theory.commRing` is not model-complete, witnessed by the ring embedding `ℤ ↪ ℚ` and the
existential sentence `∃ y, (1 + 1) * y = 1`. -/
theorem not_isModelComplete_commRing : ¬ Theory.commRing.IsModelComplete := by
  intro hMC
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing ℚ := compatibleRingOfRing ℚ
  let M : Theory.commRing.ModelType.{0, 0, 0} := Theory.ModelType.of Theory.commRing ℤ
  let N : Theory.commRing.ModelType.{0, 0, 0} := Theory.ModelType.of Theory.commRing ℚ
  let f : ℤ ↪[Language.ring] ℚ :=
    (ringEmbeddingEquiv ℤ ℚ).symm ⟨Int.castRingHom ℚ, fun _ _ h ↦ Int.cast_injective h⟩
  obtain ⟨g, _⟩ := hMC M N f
  exact not_elementary_int_to_rat ⟨g⟩

/-- `Theory.integralDomain` is not model-complete, witnessed by the integral-domain embedding
`ℤ ↪ ℚ` and the existential sentence `∃ y, (1 + 1) * y = 1`. -/
theorem not_isModelComplete_integralDomain : ¬ Theory.integralDomain.IsModelComplete := by
  intro hMC
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing ℚ := compatibleRingOfRing ℚ
  let M : Theory.integralDomain.ModelType.{0, 0, 0} :=
    Theory.ModelType.of Theory.integralDomain ℤ
  let N : Theory.integralDomain.ModelType.{0, 0, 0} :=
    Theory.ModelType.of Theory.integralDomain ℚ
  let f : ℤ ↪[Language.ring] ℚ :=
    (ringEmbeddingEquiv ℤ ℚ).symm ⟨Int.castRingHom ℚ, fun _ _ h ↦ Int.cast_injective h⟩
  obtain ⟨g, _⟩ := hMC M N f
  exact not_elementary_int_to_rat ⟨g⟩

/-- `Theory.field` is not model-complete, witnessed by the field embedding `ℚ ↪ ℂ` and the
existential sentence `∃ y, y * y + 1 = 0`. -/
theorem not_isModelComplete_field : ¬ Theory.field.IsModelComplete := by
  intro hMC
  let _ : CompatibleRing ℚ := compatibleRingOfRing ℚ
  let _ : CompatibleRing ℂ := compatibleRingOfRing ℂ
  let M : Theory.field.ModelType.{0, 0, 0} := Theory.ModelType.of Theory.field ℚ
  let N : Theory.field.ModelType.{0, 0, 0} := Theory.ModelType.of Theory.field ℂ
  let f : ℚ ↪[Language.ring] ℂ :=
    (ringEmbeddingEquiv ℚ ℂ).symm ⟨Rat.castHom ℂ, fun _ _ h ↦ Rat.cast_injective h⟩
  obtain ⟨g, _⟩ := hMC M N f
  have hC : (N : Type) ⊨ sqAddOneEqZeroSentence := by
    change ℂ ⊨ sqAddOneEqZeroSentence
    exact realize_sqAddOneEqZeroSentence_iff.mpr
      ⟨Complex.I, by rw [← sq, Complex.I_sq]; ring⟩
  have hQ : (M : Type) ⊨ sqAddOneEqZeroSentence :=
    (g.map_sentence sqAddOneEqZeroSentence).mpr hC
  change ℚ ⊨ sqAddOneEqZeroSentence at hQ
  obtain ⟨q, hq⟩ := realize_sqAddOneEqZeroSentence_iff.mp hQ
  exact (add_pos_of_nonneg_of_pos (mul_self_nonneg q) zero_lt_one).ne' hq

/-- `Theory.commRing` does not admit quantifier elimination in `Language.ring`. -/
theorem not_hasQuantifierElimination_commRing : ¬ Theory.commRing.HasQuantifierElimination :=
  fun hQE ↦ not_isModelComplete_commRing hQE.isModelComplete

/-- `Theory.integralDomain` does not admit quantifier elimination in `Language.ring`. -/
theorem not_hasQuantifierElimination_integralDomain :
    ¬ Theory.integralDomain.HasQuantifierElimination :=
  fun hQE ↦ not_isModelComplete_integralDomain hQE.isModelComplete

end Language.Theory

end FirstOrder
