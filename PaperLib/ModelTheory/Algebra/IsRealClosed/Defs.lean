module

public import PaperLib.ModelTheory.Algebra.Ring
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import Mathlib.ModelTheory.Order

import PaperLib.FieldTheory.IsRealClosed.Basic

/-!
# First-Order Theories of Ordered Rings, Ordered Fields, and Real Closed Fields

First-order axiomatizations of linearly ordered commutative rings, strictly ordered fields, and
real closed ordered fields in `FirstOrder.Language.ring.sum FirstOrder.Language.order`
(`Theory.linearOrderedCommRing`, `Theory.orderedField`, `Theory.RCF`), canonical isomorphism
equivalence `FirstOrder.Language.orderedRingIsoEquiv`, model instances, and bidirectional
algebraic/order structure extraction (`fieldOfModelOrderedField`,
`linearOrderOfModelOrderedField`, `isStrictOrderedRing_of_model_orderedField`,
`isRealClosed_of_model_RCF`).

## Main declarations

- `FirstOrder.OrderedRing.addLeAddSentence`, `FirstOrder.OrderedRing.mulNonnegSentence`,
  `FirstOrder.OrderedRing.nonnegIsSquareSentence`, `FirstOrder.OrderedRing.oddMonicPolyHasRoot`,
  `FirstOrder.Language.Theory.linearOrderedCommRing`, `FirstOrder.Language.Theory.orderedField`,
  `FirstOrder.Language.Theory.RCF`, `FirstOrder.Language.Theory.orderedField_subset_RCF`.
- `FirstOrder.Language.orderedRingIsoEquiv`,
  `FirstOrder.OrderedRing.instModelLinearOrderedCommRing`,
  `FirstOrder.OrderedRing.instModelOrderedField`,
  `FirstOrder.OrderedRing.models_RCF_iff_isRealClosed`,
  `FirstOrder.OrderedRing.instModelRCF`.
- `FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure`,
  `FirstOrder.OrderedRing.orderStructureOfOrderedRingStructure`,
  `FirstOrder.OrderedRing.modelOrderedField_of_modelRCF`,
  `FirstOrder.OrderedRing.modelField_of_model_orderedField`,
  `FirstOrder.OrderedRing.modelLinearOrder_of_model_orderedField`,
  `FirstOrder.Language.Theory.linearOrderedCommRing_of_model_orderedField`,
  `FirstOrder.OrderedRing.fieldOfModelOrderedField`,
  `FirstOrder.OrderedRing.linearOrderOfModelOrderedField`,
  `FirstOrder.OrderedRing.compatibleRingOfModelOrderedField`,
  `FirstOrder.OrderedRing.orderedStructure_of_model_orderedField`,
  `FirstOrder.OrderedRing.isStrictOrderedRing_of_model_orderedField`,
  `FirstOrder.OrderedRing.isRealClosed_of_model_RCF`,
  `FirstOrder.Language.Theory.models_linearOrderedCommRing_of_orderedField`.

## References

* Takuma Imamura, *Hallucination, abstention, and computable inseparability*, arXiv:2604.28067
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial Set
open scoped Polynomial

namespace FirstOrder

namespace OrderedRing

open Language Structure BoundedFormula FirstOrder.Ring

/-! ### 1. Ordered Ring, Ordered Field, and Real Closed Field Theories -/

/-- Additive translation-invariance sentence `∀ x ∀ y ∀ z, x ≤ y → x + z ≤ y + z` in
`Language.ring.sum Language.order`. -/
def addLeAddSentence : (Language.ring.sum Language.order).Sentence :=
  ∀' ∀' ∀' (((&0).le &1) ⟹
    ((LHom.sumInl.onTerm (&0 + &2 : Language.ring.Term (Empty ⊕ Fin 3))).le
      (LHom.sumInl.onTerm (&1 + &2 : Language.ring.Term (Empty ⊕ Fin 3)))))

/-- Definitional equation for `addLeAddSentence`. -/
theorem addLeAddSentence_def :
    addLeAddSentence = ∀' ∀' ∀' (((&0).le &1) ⟹
      ((LHom.sumInl.onTerm (&0 + &2 : Language.ring.Term (Empty ⊕ Fin 3))).le
        (LHom.sumInl.onTerm (&1 + &2 : Language.ring.Term (Empty ⊕ Fin 3))))) := rfl

/-- `addLeAddSentence` holds in a compatible ordered ring-language structure `R` iff addition on
the right preserves `≤`. -/
@[simp, grind =]
theorem realize_addLeAddSentence_iff {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [LE R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R] :
    R ⊨ addLeAddSentence ↔ ∀ x y z : R, x ≤ y → x + z ≤ y + z := by
  simp [addLeAddSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Product-nonnegativity sentence `∀ x ∀ y, 0 ≤ x ∧ 0 ≤ y → 0 ≤ x * y` in
`Language.ring.sum Language.order`. -/
def mulNonnegSentence : (Language.ring.sum Language.order).Sentence :=
  ∀' ∀' (((LHom.sumInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 2))).le &0 ⊓
      (LHom.sumInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 2))).le &1) ⟹
    (LHom.sumInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 2))).le
      (LHom.sumInl.onTerm (&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2))))

/-- Definitional equation for `mulNonnegSentence`. -/
theorem mulNonnegSentence_def :
    mulNonnegSentence = ∀' ∀' (((LHom.sumInl.onTerm
        (0 : Language.ring.Term (Empty ⊕ Fin 2))).le &0 ⊓
      (LHom.sumInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 2))).le &1) ⟹
    (LHom.sumInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 2))).le
      (LHom.sumInl.onTerm (&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2)))) := rfl

/-- `mulNonnegSentence` holds in a compatible ordered ring-language structure `R` iff products of
nonnegative elements are nonnegative. -/
@[simp, grind =]
theorem realize_mulNonnegSentence_iff {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [LE R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R] :
    R ⊨ mulNonnegSentence ↔ ∀ x y : R, 0 ≤ x ∧ 0 ≤ y → 0 ≤ x * y := by
  simp [mulNonnegSentence, Sentence.Realize, Formula.Realize, Fin.snoc, and_imp]

/-- Positive-square-root sentence `∀ x, 0 ≤ x → ∃ y, y * y = x` in
`Language.ring.sum Language.order`. -/
def nonnegIsSquareSentence : (Language.ring.sum Language.order).Sentence :=
  ∀' ((LHom.sumInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 1))).le &0 ⟹
    ∃' (LHom.sumInl.onTerm (&1 * &1 : Language.ring.Term (Empty ⊕ Fin 2)) =' &0))

/-- Definitional equation for `nonnegIsSquareSentence`. -/
theorem nonnegIsSquareSentence_def :
    nonnegIsSquareSentence =
      ∀' ((LHom.sumInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 1))).le &0 ⟹
        ∃' (LHom.sumInl.onTerm (&1 * &1 : Language.ring.Term (Empty ⊕ Fin 2)) =' &0)) := rfl

/-- `nonnegIsSquareSentence` holds in a compatible ordered ring-language structure `R` iff every
nonnegative element of `R` is a square. -/
@[simp, grind =]
theorem realize_nonnegIsSquareSentence_iff {R : Type*}
    [Add R] [Mul R] [Neg R] [Zero R] [One R] [LE R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R] :
    R ⊨ nonnegIsSquareSentence ↔ ∀ x : R, 0 ≤ x → ∃ y : R, y * y = x := by
  simp [nonnegIsSquareSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Odd-degree monic polynomial root sentence `ω_k` in `Language.ring.sum Language.order`, asserting
that every monic polynomial of odd degree `2 * k + 1` has a root. -/
noncomputable def oddMonicPolyHasRoot (k : ℕ) : (Language.ring.sum Language.order).Sentence :=
  (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence
    (FirstOrder.Field.genericMonicPolyHasRoot (2 * k + 1))

/-- Definitional equation for `oddMonicPolyHasRoot`. -/
theorem oddMonicPolyHasRoot_def (k : ℕ) :
    oddMonicPolyHasRoot k =
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence
        (FirstOrder.Field.genericMonicPolyHasRoot (2 * k + 1)) := rfl

/-- `oddMonicPolyHasRoot k` holds in a compatible field `R` with an order structure iff every monic
polynomial over `R` of degree `2 * k + 1` has a root in `R`. -/
@[simp, grind =]
theorem realize_oddMonicPolyHasRoot_iff {R : Type*} [Field R] [CompatibleRing R]
    [Language.order.Structure R] (k : ℕ) :
    R ⊨ oddMonicPolyHasRoot k ↔
      ∀ p : {p : R[X] // p.Monic ∧ p.natDegree = 2 * k + 1}, ∃ x : R, p.val.eval x = 0 := by
  rw [oddMonicPolyHasRoot, LHom.realize_onSentence,
    FirstOrder.Field.realize_genericMonicPolyHasRoot]

/-- The first-order theory of linearly ordered commutative rings over
`Language.ring.sum Language.order`. -/
def _root_.FirstOrder.Language.Theory.linearOrderedCommRing :
    (Language.ring.sum Language.order).Theory :=
  (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTheory Theory.commRing ∪
    (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onTheory
      Language.order.linearOrderTheory ∪
    {addLeAddSentence, mulNonnegSentence}

/-- Definitional equation for `FirstOrder.Language.Theory.linearOrderedCommRing`. -/
theorem _root_.FirstOrder.Language.Theory.linearOrderedCommRing_def :
    Theory.linearOrderedCommRing =
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTheory Theory.commRing ∪
        (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onTheory
          Language.order.linearOrderTheory ∪
        {addLeAddSentence, mulNonnegSentence} := rfl

/-- The first-order theory of strictly linearly ordered fields over
`Language.ring.sum Language.order`. -/
def _root_.FirstOrder.Language.Theory.orderedField :
    (Language.ring.sum Language.order).Theory :=
  (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTheory Theory.field ∪
    (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onTheory
      Language.order.linearOrderTheory ∪
    {addLeAddSentence, mulNonnegSentence}

/-- Definitional equation for `FirstOrder.Language.Theory.orderedField`. -/
theorem _root_.FirstOrder.Language.Theory.orderedField_def :
    Theory.orderedField =
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTheory Theory.field ∪
        (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onTheory
          Language.order.linearOrderTheory ∪
        {addLeAddSentence, mulNonnegSentence} := rfl

/-- The first-order theory of real closed ordered fields over
`Language.ring.sum Language.order`. -/
noncomputable def _root_.FirstOrder.Language.Theory.RCF :
    (Language.ring.sum Language.order).Theory :=
  Theory.orderedField ∪ {nonnegIsSquareSentence} ∪ range oddMonicPolyHasRoot

/-- Definitional equation for `FirstOrder.Language.Theory.RCF`. -/
theorem _root_.FirstOrder.Language.Theory.RCF_def :
    Theory.RCF =
      Theory.orderedField ∪ {nonnegIsSquareSentence} ∪ range oddMonicPolyHasRoot := rfl

/-- `Theory.orderedField` is contained in `Theory.RCF`. -/
theorem _root_.FirstOrder.Language.Theory.orderedField_subset_RCF :
    Theory.orderedField ⊆ Theory.RCF :=
  subset_union_of_subset_left subset_union_left _

end OrderedRing

/-! ### 2. Ordered-Ring Isomorphism Equivalence and Bidirectional Model Extraction -/

namespace Language

open Structure

section OrderedRingIsoEquiv

variable (R S : Type*) [NonAssocRing R] [NonAssocRing S] [LE R] [LE S]
  [Ring.CompatibleRing R] [Ring.CompatibleRing S]
  [Language.order.Structure R] [Language.order.Structure S]
  [(Language.ring.sum Language.order).OrderedStructure R]
  [(Language.ring.sum Language.order).OrderedStructure S]

/-- Canonical equivalence between first-order `(Language.ring.sum Language.order)`-isomorphisms and
ordered ring isomorphisms `R ≃+*o S`. -/
def orderedRingIsoEquiv : (R ≃[Language.ring.sum Language.order] S) ≃ (R ≃+*o S) where
  toFun e :=
    { toEquiv := e.toEquiv
      map_mul' := fun x y ↦ by simpa using e.map_fun' (Sum.inl Ring.mulFunc) ![x, y]
      map_add' := fun x y ↦ by simpa using e.map_fun' (Sum.inl Ring.addFunc) ![x, y]
      map_le_map_iff' := fun {x y} ↦ by
        simpa [relMap_leSymb (L := Language.ring.sum Language.order)] using
          e.map_rel' (leSymb : (Language.ring.sum Language.order).Relations 2) ![x, y] }
  invFun e :=
    { toEquiv := e.toEquiv
      map_fun' := fun {_} f x ↦ by
        rcases f with f | f
        · rw [LHom.funMap_sumInl, LHom.funMap_sumInl]; cases f <;> simp
        · exact isEmptyElim f
      map_rel' := fun {_} r x ↦ by
        rcases r with r | r
        · exact isEmptyElim r
        · cases r
          change RelMap (leSymb : (Language.ring.sum Language.order).Relations 2) (e ∘ x) ↔
            RelMap (leSymb : (Language.ring.sum Language.order).Relations 2) x
          simp [map_le_map_iff] }
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

variable {R S}

/-- Underlying equivalence of `orderedRingIsoEquiv R S e` agrees with `e.toEquiv`. -/
theorem orderedRingIsoEquiv_def (e : R ≃[Language.ring.sum Language.order] S) :
    (orderedRingIsoEquiv R S e).toEquiv = e.toEquiv := rfl

/-- Evaluation of `orderedRingIsoEquiv R S e` at `x` equals `e x`. -/
@[simp, grind =]
theorem orderedRingIsoEquiv_apply (e : R ≃[Language.ring.sum Language.order] S) (x : R) :
    orderedRingIsoEquiv R S e x = e x := rfl

/-- Evaluation of `(orderedRingIsoEquiv R S).symm e` at `x` equals `e x`. -/
@[simp, grind =]
theorem orderedRingIsoEquiv_symm_apply (e : R ≃+*o S) (x : R) :
    (orderedRingIsoEquiv R S).symm e x = e x := rfl

end OrderedRingIsoEquiv

end Language

namespace OrderedRing

open Language Structure FirstOrder.Ring

/-- Every compatible linearly ordered commutative ring models `Theory.linearOrderedCommRing`. -/
instance instModelLinearOrderedCommRing {R : Type*}
    [CommRing R] [LinearOrder R] [IsOrderedRing R]
    [CompatibleRing R] [Language.order.Structure R]
    [h : (Language.ring.sum Language.order).OrderedStructure R] :
    R ⊨ Theory.linearOrderedCommRing := by
  have _ : Language.order.OrderedStructure R := ⟨fun x ↦
    ((LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).map_onRelation
      leSymb x).symm.to_iff.trans (@relMap_leSymb (Language.ring.sum Language.order) R _ _ _ h x)⟩
  have hlin_inr : R ⊨ (LHom.sumInr :
      Language.order →ᴸ Language.ring.sum Language.order).onTheory
        Language.order.linearOrderTheory :=
    (LHom.onTheory_model (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order)
      Language.order.linearOrderTheory).mpr inferInstance
  refine Theory.model_union_iff.mpr ⟨Theory.model_union_iff.mpr ⟨?_, hlin_inr⟩, ⟨?_⟩⟩
  · exact (LHom.onTheory_model
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order) Theory.commRing).mpr
      inferInstance
  · rintro σ (rfl | rfl)
    · exact realize_addLeAddSentence_iff.mpr fun x y z hxy ↦ add_le_add_left hxy z
    · exact realize_mulNonnegSentence_iff.mpr fun _ _ ⟨hx, hy⟩ ↦ mul_nonneg hx hy

/-- Every compatible strictly linearly ordered field models `Theory.orderedField`. -/
instance instModelOrderedField {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    R ⊨ Theory.orderedField := by
  have hlin : R ⊨ Theory.linearOrderedCommRing := inferInstance
  refine Theory.model_union_iff.mpr ⟨Theory.model_union_iff.mpr ⟨?_,
    (Theory.model_union_iff.mp (Theory.model_union_iff.mp hlin).1).2⟩,
    (Theory.model_union_iff.mp hlin).2⟩
  exact (LHom.onTheory_model
    (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order) Theory.field).mpr
    inferInstance

/-- A compatible strictly linearly ordered field models `Theory.RCF` if and only if it is real
closed (`IsRealClosed R`). -/
theorem models_RCF_iff_isRealClosed {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    R ⊨ Theory.RCF ↔ IsRealClosed R := by
  rw [Theory.RCF, Theory.model_union_iff, Theory.model_union_iff]
  refine ⟨fun ⟨⟨_, hsq⟩, hodd⟩ ↦ ?_, fun _ ↦ ⟨⟨inferInstance, ?_⟩, ⟨?_⟩⟩⟩
  · have hsq' : ∀ {x : R}, 0 ≤ x → IsSquare x := fun {x} hx ↦ by
      obtain ⟨y, hy⟩ := realize_nonnegIsSquareSentence_iff.mp
        (Theory.model_singleton_iff.mp hsq) x hx
      exact ⟨y, hy.symm⟩
    refine IsRealClosed.of_linearOrderedField hsq' fun {f} hf ↦ ?_
    obtain ⟨k, hk⟩ := hf
    have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
    let fm : R[X] := f * Polynomial.C f.leadingCoeff⁻¹
    have hfm_monic : fm.Monic := monic_mul_leadingCoeff_inv hf0
    have hfm_deg : fm.natDegree = 2 * k + 1 := by
      dsimp only [fm]
      rw [mul_comm, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)), hk]
    have hmod_k := hodd.realize_of_mem (oddMonicPolyHasRoot k) ⟨k, rfl⟩
    obtain ⟨x, hx⟩ := (realize_oddMonicPolyHasRoot_iff k).mp hmod_k ⟨fm, hfm_monic, hfm_deg⟩
    refine ⟨x, ?_⟩
    dsimp only [fm] at hx
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hx
    exact hx.resolve_right (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0))
  · rw [Theory.model_singleton_iff, realize_nonnegIsSquareSentence_iff]
    exact fun _ hx ↦ let ⟨y, hy⟩ := IsSquare.of_nonneg hx; ⟨y, hy.symm⟩
  · rintro _ ⟨k, rfl⟩
    exact (realize_oddMonicPolyHasRoot_iff k).mpr fun ⟨_, _, hpdeg⟩ ↦
      IsRealClosed.exists_isRoot_of_odd_natDegree ⟨k, hpdeg⟩

/-- Every compatible real closed ordered field models `Theory.RCF`. -/
instance instModelRCF {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    R ⊨ Theory.RCF :=
  models_RCF_iff_isRealClosed.mpr inferInstance

/-- Extract the underlying `Language.ring.Structure` reduct from a
`(Language.ring.sum Language.order)`-structure. -/
@[instance_reducible]
def ringStructureOfOrderedRingStructure (R : Type*)
    [(Language.ring.sum Language.order).Structure R] : Language.ring.Structure R :=
  (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).reduct R

/-- Extract the underlying `Language.order.Structure` reduct from a
`(Language.ring.sum Language.order)`-structure. -/
@[instance_reducible]
def orderStructureOfOrderedRingStructure (R : Type*)
    [(Language.ring.sum Language.order).Structure R] : Language.order.Structure R :=
  (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).reduct R

section ModelExtraction

/-- Every model of `Theory.RCF` is a model of `Theory.orderedField`. -/
instance modelOrderedField_of_modelRCF (R : Type*)
    [(Language.ring.sum Language.order).Structure R] [h : R ⊨ Theory.RCF] :
    R ⊨ Theory.orderedField :=
  h.mono Theory.orderedField_subset_RCF

attribute [local instance] ringStructureOfOrderedRingStructure orderStructureOfOrderedRingStructure

/-- Recovering a `(Language.ring.sum Language.order)`-structure as the sum of its ring and order
reducts. -/
theorem sum_eq_reduct_structures (R : Type*)
    [inst : (Language.ring.sum Language.order).Structure R] :
    inst = @Language.sumStructure Language.ring Language.order R
      (ringStructureOfOrderedRingStructure R) (orderStructureOfOrderedRingStructure R) := by
  cases inst
  congr <;> funext n s x <;> rcases s with s | s <;> rfl

/-- The `Language.ring`-reduct of a model of `Theory.orderedField` models `Theory.field`. -/
theorem modelField_of_model_orderedField (R : Type*)
    [(Language.ring.sum Language.order).Structure R] [h : R ⊨ Theory.orderedField] :
    @Theory.Model Language.ring R (ringStructureOfOrderedRingStructure R) Theory.field := by
  have hinl : R ⊨ (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTheory
      Theory.field := (Theory.model_union_iff.mp (Theory.model_union_iff.mp h).1).1
  exact (@LHom.onTheory_model Language.ring (Language.ring.sum Language.order) R
    (ringStructureOfOrderedRingStructure R) _ LHom.sumInl
    (LHom.isExpansionOn_reduct LHom.sumInl R) Theory.field).mp hinl

/-- The `Language.order`-reduct of a model of `Theory.orderedField` models
`Language.order.linearOrderTheory`. -/
theorem modelLinearOrder_of_model_orderedField (R : Type*)
    [(Language.ring.sum Language.order).Structure R] [h : R ⊨ Theory.orderedField] :
    @Theory.Model Language.order R (orderStructureOfOrderedRingStructure R)
      Language.order.linearOrderTheory := by
  have hinr : R ⊨ (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onTheory
      Language.order.linearOrderTheory :=
    (Theory.model_union_iff.mp (Theory.model_union_iff.mp h).1).2
  exact (@LHom.onTheory_model Language.order (Language.ring.sum Language.order) R
    (orderStructureOfOrderedRingStructure R) _ LHom.sumInr
    (LHom.isExpansionOn_reduct LHom.sumInr R) Language.order.linearOrderTheory).mp hinr

/-- Every model of `Theory.orderedField` models `Theory.linearOrderedCommRing`. -/
theorem _root_.FirstOrder.Language.Theory.linearOrderedCommRing_of_model_orderedField (R : Type*)
    [(Language.ring.sum Language.order).Structure R] [h : R ⊨ Theory.orderedField] :
    R ⊨ Theory.linearOrderedCommRing := by
  have _ : @Theory.Model Language.ring R (ringStructureOfOrderedRingStructure R) Theory.field :=
    modelField_of_model_orderedField R
  have hcr : @Theory.Model Language.ring R (ringStructureOfOrderedRingStructure R)
      Theory.commRing := inferInstance
  refine Theory.model_union_iff.mpr ⟨Theory.model_union_iff.mpr ⟨?_,
    (Theory.model_union_iff.mp (Theory.model_union_iff.mp h).1).2⟩, (Theory.model_union_iff.mp h).2⟩
  exact (@LHom.onTheory_model Language.ring (Language.ring.sum Language.order) R
    (ringStructureOfOrderedRingStructure R) _ LHom.sumInl
    (LHom.isExpansionOn_reduct LHom.sumInl R) Theory.commRing).mpr hcr

/-- Canonical `Field R` structure extracted from a `(Language.ring.sum Language.order)`-structure
modeling `Theory.orderedField`. -/
@[instance_reducible]
noncomputable def fieldOfModelOrderedField (R : Type*)
    [(Language.ring.sum Language.order).Structure R] [R ⊨ Theory.orderedField] : Field R :=
  have _ := modelField_of_model_orderedField R
  FirstOrder.Field.fieldOfModelField R

/-- Canonical `LinearOrder R` extracted from a `(Language.ring.sum Language.order)`-structure
modeling `Theory.orderedField`. -/
@[instance_reducible]
noncomputable def linearOrderOfModelOrderedField (R : Type*)
    [(Language.ring.sum Language.order).Structure R] [R ⊨ Theory.orderedField] : LinearOrder R := by
  classical
  have _ := modelLinearOrder_of_model_orderedField R
  exact Language.order.linearOrderOfModels R

section WithExtractedFieldAndOrder

attribute [local instance] fieldOfModelOrderedField linearOrderOfModelOrderedField

/-- Compatibility of `fieldOfModelOrderedField R` with `ringStructureOfOrderedRingStructure R`. -/
@[instance_reducible]
noncomputable def compatibleRingOfModelOrderedField (R : Type*)
    [(Language.ring.sum Language.order).Structure R] [R ⊨ Theory.orderedField] :
    CompatibleRing R :=
  have _ := modelField_of_model_orderedField R
  FirstOrder.Field.compatibleRingOfModelField R

attribute [local instance] compatibleRingOfModelOrderedField

/-- `OrderedStructure` compatibility of `linearOrderOfModelOrderedField R` with the given
`(Language.ring.sum Language.order)`-structure on `R`. -/
theorem orderedStructure_of_model_orderedField (R : Type*)
    [inst : (Language.ring.sum Language.order).Structure R] [R ⊨ Theory.orderedField] :
    @Language.OrderedStructure (Language.ring.sum Language.order) R _
      (linearOrderOfModelOrderedField R).toLE inst :=
  ⟨fun x ↦ by
    change @RelMap _ R inst 2 (Sum.inr Language.orderRel.le) x ↔
      @RelMap Language.order R (orderStructureOfOrderedRingStructure R) 2
        Language.orderRel.le ![x 0, x 1]
    have hx : (![x 0, x 1] : Fin 2 → R) = x := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx]; exact Iff.rfl⟩

/-- Every model of `Theory.orderedField` is a strictly ordered ring (`IsStrictOrderedRing R`) with
respect to its extracted field and linear order structures. -/
theorem isStrictOrderedRing_of_model_orderedField (R : Type*)
    [inst : (Language.ring.sum Language.order).Structure R] [h : R ⊨ Theory.orderedField] :
    @IsStrictOrderedRing R (fieldOfModelOrderedField R).toSemiring
      (linearOrderOfModelOrderedField R).toPartialOrder := by
  have hsum := sum_eq_reduct_structures R (inst := inst)
  have hord₀ := orderedStructure_of_model_orderedField R (inst := inst)
  have hord : @Language.OrderedStructure (Language.ring.sum Language.order) R _
      (linearOrderOfModelOrderedField R).toLE
      (@Language.sumStructure Language.ring Language.order R _ _) := hsum ▸ hord₀
  have hmod' : @Theory.Model _ R (@Language.sumStructure Language.ring Language.order R _ _)
      Theory.orderedField := hsum ▸ h
  have hadd : ∀ x y z : R, x ≤ y → x + z ≤ y + z :=
    (@realize_addLeAddSentence_iff R _ _ _ _ _ _ _ _ hord).mp
      (hmod'.realize_of_mem _ (mem_union_right _ (mem_insert _ _)))
  have hmul : ∀ x y : R, 0 ≤ x → 0 ≤ y → 0 ≤ x * y := fun x y hx hy ↦
    (@realize_mulNonnegSentence_iff R _ _ _ _ _ _ _ _ hord).mp
      (hmod'.realize_of_mem _ (mem_union_right _ (mem_insert_of_mem _ rfl))) x y ⟨hx, hy⟩
  have _ : IsOrderedAddMonoid R :=
    { add_le_add_left := fun x y hxy z ↦ by simpa [add_comm z] using hadd x y z hxy }
  have _ : ZeroLEOneClass R :=
    { zero_le_one := by
        rcases le_total (0 : R) 1 with h01 | h10
        · exact h01
        · have hneg : (0 : R) ≤ -1 := by simpa using hadd 1 0 (-1) h10
          simpa using hmul (-1) (-1) hneg hneg }
  have _ : IsOrderedRing R := IsOrderedRing.of_mul_nonneg hmul
  exact inferInstance

/-- Every model of `Theory.RCF` is a real closed field (`IsRealClosed R`) with respect to its
extracted field structure. -/
theorem isRealClosed_of_model_RCF (R : Type*)
    [inst : (Language.ring.sum Language.order).Structure R] [h : R ⊨ Theory.RCF] :
    @IsRealClosed R (fieldOfModelOrderedField R) := by
  have _ : IsStrictOrderedRing R := isStrictOrderedRing_of_model_orderedField R
  have hsum := sum_eq_reduct_structures R (inst := inst)
  have hord : @Language.OrderedStructure (Language.ring.sum Language.order) R _ _
      (@Language.sumStructure Language.ring Language.order R _ _) :=
    hsum ▸ orderedStructure_of_model_orderedField R (inst := inst)
  have hmod' : @Theory.Model _ R (@Language.sumStructure Language.ring Language.order R _ _)
      Theory.RCF := hsum ▸ h
  exact (@models_RCF_iff_isRealClosed R _ _ _ _ _ hord).mp hmod'

end WithExtractedFieldAndOrder

end ModelExtraction

/-- Semantic entailment: every sentence in `Theory.linearOrderedCommRing` holds in every model of
`Theory.orderedField`. -/
theorem _root_.FirstOrder.Language.Theory.models_linearOrderedCommRing_of_orderedField
    {σ : (Language.ring.sum Language.order).Sentence} (hσ : σ ∈ Theory.linearOrderedCommRing) :
    Theory.orderedField ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun M ↦
    (Theory.linearOrderedCommRing_of_model_orderedField M).realize_of_mem σ hσ

end OrderedRing

end FirstOrder
