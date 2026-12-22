module

public import PaperLib.ModelTheory.Arithmetic.EndExtension
public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
public import Mathlib.Algebra.Polynomial.Degree.Defs

import PaperLib.ModelTheory.Arithmetic.GalaxyOrder
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Discrete Ordered Semirings, Robinson's Base Theory $\mathsf{PA}^-$, and Kaye's Semiring

This module axiomatizes the finite first-order base theory `FirstOrder.Arithmetic.paMinusTheory`
($\mathsf{PA}^-$) in `FirstOrder.Language.arithmetic` (`(0, 1, +, *, ≤)`), characterizes its models
algebraically as nontrivial strictly ordered, canonically ordered commutative semirings with
successor `x ↦ x + 1`, constructs the canonical end-extension `ℕ ↪[Language.arithmetic] M` and
resulting $\Delta_0$-absoluteness, $\Sigma_1$-completeness, and $\Pi_1$-reflection, and builds
Kaye's nonstandard polynomial semiring `NonnegIntPoly` ($\mathbb{Z}[X]_{\ge 0}$) refuting
`paritySentence`.

## Main declarations

- `FirstOrder.Arithmetic.addAssocSentence`, `FirstOrder.Arithmetic.addCommSentence`,
  `FirstOrder.Arithmetic.addZeroSentence`, `FirstOrder.Arithmetic.mulAssocSentence`,
  `FirstOrder.Arithmetic.mulCommSentence`, `FirstOrder.Arithmetic.mulOneSentence`,
  `FirstOrder.Arithmetic.mulZeroSentence`, `FirstOrder.Arithmetic.leftDistribSentence`,
  `FirstOrder.Arithmetic.zeroNeOneSentence`, `FirstOrder.Arithmetic.addLtAddRightSentence`,
  `FirstOrder.Arithmetic.mulLtMulRightPosSentence`, `FirstOrder.Arithmetic.leIffExistsAddSentence`,
  `FirstOrder.Arithmetic.discreteArithSentence`, `FirstOrder.Arithmetic.paritySentence`,
  `FirstOrder.Arithmetic.paMinusTheory`, `FirstOrder.Arithmetic.paMinusTheory_finite`:
  first-order axiom sentences of $\mathsf{PA}^-$, parity sentence, and finite theory.
- `FirstOrder.Arithmetic.models_paMinusTheory_iff`,
  `FirstOrder.Arithmetic.models_paMinusTheory_of_discreteOrderedSemiring`,
  `Nat.models_paMinusTheory`, `FirstOrder.Arithmetic.commSemiringOfPaMinus`,
  `FirstOrder.Arithmetic.linearOrderOfPaMinus`,
  `FirstOrder.Arithmetic.isStrictOrderedRingOfPaMinus`,
  `FirstOrder.Arithmetic.canonicallyOrderedAddOfPaMinus`,
  `FirstOrder.Arithmetic.succAddOrderOfPaMinus`,
  `FirstOrder.Arithmetic.not_models_paMinusTheory_nnrat`: algebraic characterization, soundness on
  `ℕ`, canonical extractors on abstract models, and negative witness on `ℚ≥0`.
- `FirstOrder.Arithmetic.standardEmbeddingOfDiscrete`, `FirstOrder.Arithmetic.standardEmbedding`,
  `FirstOrder.Arithmetic.isEndExtension_standardEmbedding`,
  `FirstOrder.Arithmetic.nonempty_equiv_nat_iff_surjective_standardEmbedding`,
  `FirstOrder.Arithmetic.isCofinal_standardEmbedding_iff_surjective`: standard numeral end
  extension into discrete ordered semirings and abstract models of `paMinusTheory` (re-exporting
  `FirstOrder.Arithmetic.mem_range_natCast_of_le_natCast` and
  `FirstOrder.Arithmetic.natCast_lt_of_notMem_range` from `GalaxyOrder`).
- `FirstOrder.Arithmetic.realize_isOrderDelta0_standardEmbedding_iff`,
  `FirstOrder.Arithmetic.models_of_isOrderDelta0_iff`,
  `FirstOrder.Arithmetic.realize_isOrderSigma1_of_nat`,
  `FirstOrder.Arithmetic.models_of_isOrderSigma1`,
  `FirstOrder.Arithmetic.realize_nat_of_isOrderPi1`,
  `FirstOrder.Arithmetic.nat_models_of_isOrderPi1`: $\Delta_0$-absoluteness,
  $\Sigma_1$-completeness, and $\Pi_1$-reflection between `ℕ` and models of `paMinusTheory`.
- `FirstOrder.Arithmetic.nonnegIntPolySubsemiring`, `FirstOrder.Arithmetic.NonnegIntPoly`,
  `FirstOrder.Arithmetic.NonnegIntPoly.val`, `FirstOrder.Arithmetic.NonnegIntPoly.mk`,
  `FirstOrder.Arithmetic.NonnegIntPoly.X`,
  `FirstOrder.Arithmetic.NonnegIntPoly.models_paMinusTheory`,
  `FirstOrder.Arithmetic.NonnegIntPoly.natCast_lt_X`,
  `FirstOrder.Arithmetic.NonnegIntPoly.not_surjective_standardEmbedding`,
  `FirstOrder.Arithmetic.NonnegIntPoly.not_exists_even_or_odd_X`,
  `FirstOrder.Arithmetic.NonnegIntPoly.not_realize_paritySentence_nonnegIntPoly`: Kaye's
  nonstandard polynomial semiring $\mathbb{Z}[X]_{\ge 0}$ and independence of parity division.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 1. The Finite Base Theory `paMinusTheory` and `paritySentence` -/

/-- Associativity of addition `∀ x y z, (x + y) + z = x + (y + z)` in `Language.arithmetic`. -/
def addAssocSentence : Language.arithmetic.Sentence :=
  ∀' ∀' ∀' (((&0 + &1) + &2) =' (&0 + (&1 + &2)))

/-- Definitional equation unfolding `addAssocSentence`. -/
theorem addAssocSentence_def :
    addAssocSentence = (∀' ∀' ∀' (((&0 + &1) + &2) =' (&0 + (&1 + &2)))) := rfl

/-- Commutativity of addition `∀ x y, x + y = y + x` in `Language.arithmetic`. -/
def addCommSentence : Language.arithmetic.Sentence := ∀' ∀' ((&0 + &1) =' (&1 + &0))

/-- Definitional equation unfolding `addCommSentence`. -/
theorem addCommSentence_def : addCommSentence = (∀' ∀' ((&0 + &1) =' (&1 + &0))) := rfl

/-- Right additive identity `∀ x, x + 0 = x` in `Language.arithmetic`. -/
def addZeroSentence : Language.arithmetic.Sentence := ∀' ((&0 + 0) =' &0)

/-- Definitional equation unfolding `addZeroSentence`. -/
theorem addZeroSentence_def : addZeroSentence = (∀' ((&0 + 0) =' &0)) := rfl

/-- Associativity of multiplication `∀ x y z, (x * y) * z = x * (y * z)` in
`Language.arithmetic`. -/
def mulAssocSentence : Language.arithmetic.Sentence :=
  ∀' ∀' ∀' (((&0 * &1) * &2) =' (&0 * (&1 * &2)))

/-- Definitional equation unfolding `mulAssocSentence`. -/
theorem mulAssocSentence_def :
    mulAssocSentence = (∀' ∀' ∀' (((&0 * &1) * &2) =' (&0 * (&1 * &2)))) := rfl

/-- Commutativity of multiplication `∀ x y, x * y = y * x` in `Language.arithmetic`. -/
def mulCommSentence : Language.arithmetic.Sentence := ∀' ∀' ((&0 * &1) =' (&1 * &0))

/-- Definitional equation unfolding `mulCommSentence`. -/
theorem mulCommSentence_def : mulCommSentence = (∀' ∀' ((&0 * &1) =' (&1 * &0))) := rfl

/-- Right multiplicative identity `∀ x, x * 1 = x` in `Language.arithmetic`. -/
def mulOneSentence : Language.arithmetic.Sentence := ∀' ((&0 * 1) =' &0)

/-- Definitional equation unfolding `mulOneSentence`. -/
theorem mulOneSentence_def : mulOneSentence = (∀' ((&0 * 1) =' &0)) := rfl

/-- Right annihilation by zero `∀ x, x * 0 = 0` in `Language.arithmetic`. -/
def mulZeroSentence : Language.arithmetic.Sentence := ∀' ((&0 * 0) =' 0)

/-- Definitional equation unfolding `mulZeroSentence`. -/
theorem mulZeroSentence_def : mulZeroSentence = (∀' ((&0 * 0) =' 0)) := rfl

/-- Left distributivity `∀ x y z, x * (y + z) = x * y + x * z` in `Language.arithmetic`. -/
def leftDistribSentence : Language.arithmetic.Sentence :=
  ∀' ∀' ∀' ((&0 * (&1 + &2)) =' ((&0 * &1) + (&0 * &2)))

/-- Definitional equation unfolding `leftDistribSentence`. -/
theorem leftDistribSentence_def :
    leftDistribSentence = (∀' ∀' ∀' ((&0 * (&1 + &2)) =' ((&0 * &1) + (&0 * &2)))) := rfl

/-- Nontriviality `0 ≠ 1` in `Language.arithmetic`. -/
def zeroNeOneSentence : Language.arithmetic.Sentence :=
  ∼((0 : Language.arithmetic.Term _) =' 1)

/-- Definitional equation unfolding `zeroNeOneSentence`. -/
theorem zeroNeOneSentence_def :
    zeroNeOneSentence = (∼((0 : Language.arithmetic.Term _) =' 1)) := rfl

/-- Strict right monotonicity of addition `∀ x y z, x < y → x + z < y + z` in
`Language.arithmetic`. -/
def addLtAddRightSentence : Language.arithmetic.Sentence :=
  ∀' ∀' ∀' (Term.lt (L := Language.arithmetic) (&0) (&1) ⟹
    Term.lt (L := Language.arithmetic) (&0 + &2) (&1 + &2))

/-- Definitional equation unfolding `addLtAddRightSentence`. -/
theorem addLtAddRightSentence_def :
    addLtAddRightSentence = (∀' ∀' ∀' (Term.lt (L := Language.arithmetic) (&0) (&1) ⟹
      Term.lt (L := Language.arithmetic) (&0 + &2) (&1 + &2))) := rfl

/-- Strict right monotonicity of positive multiplication
`∀ x y z, x < y ∧ 0 < z → x * z < y * z` in `Language.arithmetic`. -/
def mulLtMulRightPosSentence : Language.arithmetic.Sentence :=
  ∀' ∀' ∀' ((Term.lt (L := Language.arithmetic) (&0) (&1) ⊓
    Term.lt (L := Language.arithmetic) 0 (&2)) ⟹
      Term.lt (L := Language.arithmetic) (&0 * &2) (&1 * &2))

/-- Definitional equation unfolding `mulLtMulRightPosSentence`. -/
theorem mulLtMulRightPosSentence_def :
    mulLtMulRightPosSentence =
      (∀' ∀' ∀' ((Term.lt (L := Language.arithmetic) (&0) (&1) ⊓
        Term.lt (L := Language.arithmetic) 0 (&2)) ⟹
          Term.lt (L := Language.arithmetic) (&0 * &2) (&1 * &2))) := rfl

/-- Canonical subtractibility `∀ x y, x ≤ y ↔ ∃ z, x + z = y` in `Language.arithmetic`. -/
def leIffExistsAddSentence : Language.arithmetic.Sentence :=
  ∀' ∀' (Term.le (L := Language.arithmetic) (&0) (&1) ⇔ ∃' ((&0 + &2) =' &1))

/-- Definitional equation unfolding `leIffExistsAddSentence`. -/
theorem leIffExistsAddSentence_def :
    leIffExistsAddSentence =
      (∀' ∀' (Term.le (L := Language.arithmetic) (&0) (&1) ⇔ ∃' ((&0 + &2) =' &1))) := rfl

/-- Discreteness `∀ x y, x < y ↔ x + 1 ≤ y` in `Language.arithmetic`. -/
def discreteArithSentence : Language.arithmetic.Sentence :=
  ∀' ∀' (Term.lt (L := Language.arithmetic) (&0) (&1) ⇔
    Term.le (L := Language.arithmetic) (&0 + 1) (&1))

/-- Definitional equation unfolding `discreteArithSentence`. -/
theorem discreteArithSentence_def :
    discreteArithSentence =
      (∀' ∀' (Term.lt (L := Language.arithmetic) (&0) (&1) ⇔
        Term.le (L := Language.arithmetic) (&0 + 1) (&1))) := rfl

/-- Parity division sentence `∀ x, ∃ q, x = (1 + 1) * q ∨ x = (1 + 1) * q + 1` in
`Language.arithmetic`. -/
def paritySentence : Language.arithmetic.Sentence :=
  ∀' ∃' ((&0 =' ((1 + 1) * &1)) ⊔ (&0 =' ((1 + 1) * &1 + 1)))

/-- Definitional equation unfolding `paritySentence`. -/
theorem paritySentence_def :
    paritySentence = (∀' ∃' ((&0 =' ((1 + 1) * &1)) ⊔ (&0 =' ((1 + 1) * &1 + 1)))) := rfl

/-- The finite base theory `paMinusTheory` ($\mathsf{PA}^-$) of discrete canonically ordered
commutative semirings in `Language.arithmetic`: the linear-order axioms together with commutative
semiring axioms, `0 ≠ 1`, strict monotonicity of addition and positive multiplication, canonical
subtractibility, and discreteness. -/
def paMinusTheory : Language.arithmetic.Theory :=
  Language.arithmetic.linearOrderTheory ∪
    {addAssocSentence, addCommSentence, addZeroSentence, mulAssocSentence, mulCommSentence,
      mulOneSentence, mulZeroSentence, leftDistribSentence, zeroNeOneSentence,
      addLtAddRightSentence, mulLtMulRightPosSentence, leIffExistsAddSentence,
      discreteArithSentence}

/-- Definitional equation unfolding `paMinusTheory`. -/
theorem paMinusTheory_def :
    paMinusTheory = Language.arithmetic.linearOrderTheory ∪
      {addAssocSentence, addCommSentence, addZeroSentence, mulAssocSentence, mulCommSentence,
        mulOneSentence, mulZeroSentence, leftDistribSentence, zeroNeOneSentence,
        addLtAddRightSentence, mulLtMulRightPosSentence, leIffExistsAddSentence,
        discreteArithSentence} := rfl

/-- `paMinusTheory` consists of finitely many first-order sentences. -/
theorem paMinusTheory_finite : paMinusTheory.Finite := by
  refine Set.Finite.union ?_ (by simp)
  simp [Language.linearOrderTheory, Language.partialOrderTheory, Language.preorderTheory]

section AxiomSemantics
variable {M : Type*}

section BasicAxioms
variable [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]

/-- Semantics of `addAssocSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_addAssocSentence :
    M ⊨ Arithmetic.addAssocSentence ↔ ∀ x y z : M, (x + y) + z = x + (y + z) := by
  simp [addAssocSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `addCommSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_addCommSentence :
    M ⊨ Arithmetic.addCommSentence ↔ ∀ x y : M, x + y = y + x := by
  simp [addCommSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `addZeroSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_addZeroSentence :
    M ⊨ Arithmetic.addZeroSentence ↔ ∀ x : M, x + 0 = x := by
  simp [addZeroSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `mulAssocSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_mulAssocSentence :
    M ⊨ mulAssocSentence ↔ ∀ x y z : M, (x * y) * z = x * (y * z) := by
  simp [mulAssocSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `mulCommSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_mulCommSentence :
    M ⊨ mulCommSentence ↔ ∀ x y : M, x * y = y * x := by
  simp [mulCommSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `mulOneSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_mulOneSentence :
    M ⊨ mulOneSentence ↔ ∀ x : M, x * 1 = x := by
  simp [mulOneSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `mulZeroSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_mulZeroSentence :
    M ⊨ mulZeroSentence ↔ ∀ x : M, x * 0 = 0 := by
  simp [mulZeroSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `leftDistribSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_leftDistribSentence :
    M ⊨ leftDistribSentence ↔ ∀ x y z : M, x * (y + z) = x * y + x * z := by
  simp [leftDistribSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `zeroNeOneSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_zeroNeOneSentence :
    M ⊨ Arithmetic.zeroNeOneSentence ↔ (0 : M) ≠ 1 := by
  simp [zeroNeOneSentence, Sentence.Realize, Formula.Realize]

/-- Semantics of `leIffExistsAddSentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_leIffExistsAddSentence :
    M ⊨ Arithmetic.leIffExistsAddSentence ↔ ∀ x y : M, x ≤ y ↔ ∃ z : M, x + z = y := by
  simp [leIffExistsAddSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `paritySentence` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_paritySentence :
    M ⊨ paritySentence ↔ ∀ x : M, ∃ q : M, x = (1 + 1) * q ∨ x = (1 + 1) * q + 1 := by
  simp [paritySentence, Sentence.Realize, Formula.Realize, Fin.snoc]

end BasicAxioms

section PreorderAxioms
variable [Zero M] [One M] [Add M] [Mul M] [Preorder M] [CompatibleArithmetic M]

/-- Semantics of `addLtAddRightSentence` in a compatible preordered arithmetic structure. -/
@[simp, grind =] theorem realize_addLtAddRightSentence :
    M ⊨ Arithmetic.addLtAddRightSentence ↔ ∀ x y z : M, x < y → x + z < y + z := by
  simp [addLtAddRightSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `mulLtMulRightPosSentence` in a compatible preordered arithmetic structure. -/
@[simp, grind =] theorem realize_mulLtMulRightPosSentence :
    M ⊨ mulLtMulRightPosSentence ↔ ∀ x y z : M, x < y ∧ 0 < z → x * z < y * z := by
  simp [mulLtMulRightPosSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantics of `discreteArithSentence` in a compatible preordered arithmetic structure. -/
@[simp, grind =] theorem realize_discreteArithSentence :
    M ⊨ discreteArithSentence ↔ ∀ x y : M, x < y ↔ x + 1 ≤ y := by
  simp [discreteArithSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

end PreorderAxioms
end AxiomSemantics

/-! ### 2. Algebraic Characterization and Model Extractors for `paMinusTheory` -/

/-- Algebraic characterization of `paMinusTheory` on a compatible linearly ordered commutative
semiring: `M ⊨ paMinusTheory` iff `M` is a nontrivial strictly ordered commutative semiring, is
canonically ordered with respect to addition, and admits `x ↦ x + 1` as an order successor. -/
theorem models_paMinusTheory_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] :
    M ⊨ paMinusTheory ↔
      IsStrictOrderedRing M ∧ CanonicallyOrderedAdd M ∧ Nonempty (SuccAddOrder M) := by
  constructor
  · intro hmodel
    have hmem : ∀ {σ : Language.arithmetic.Sentence},
        σ ∈ ({addAssocSentence, addCommSentence, addZeroSentence, mulAssocSentence,
          mulCommSentence, mulOneSentence, mulZeroSentence, leftDistribSentence, zeroNeOneSentence,
          addLtAddRightSentence, mulLtMulRightPosSentence, leIffExistsAddSentence,
          discreteArithSentence} : Set Language.arithmetic.Sentence) → M ⊨ σ :=
      fun hσ ↦ Theory.realize_sentence_of_mem paMinusTheory (Or.inr hσ)
    have h01 : (0 : M) ≠ 1 := realize_zeroNeOneSentence.mp (hmem (by simp))
    have hadd : ∀ x y z : M, x < y → x + z < y + z :=
      realize_addLtAddRightSentence.mp (hmem (by simp))
    have hmul : ∀ x y z : M, x < y ∧ 0 < z → x * z < y * z :=
      realize_mulLtMulRightPosSentence.mp (hmem (by simp))
    have hcan : ∀ x y : M, x ≤ y ↔ ∃ z : M, x + z = y :=
      realize_leIffExistsAddSentence.mp (hmem (by simp))
    have hdisc : ∀ x y : M, x < y ↔ x + 1 ≤ y :=
      realize_discreteArithSentence.mp (hmem (by simp))
    have hcan_cls : CanonicallyOrderedAdd M :=
      { exists_add_of_le := fun {a b} hab ↦
          let ⟨c, hc⟩ := (hcan a b).mp hab; ⟨c, hc.symm⟩
        le_add_self := fun a b ↦ (hcan a (b + a)).mpr ⟨b, add_comm a b⟩
        le_self_add := fun a b ↦ (hcan a (a + b)).mpr ⟨b, rfl⟩ }
    have hcancel : IsOrderedCancelAddMonoid M :=
      IsOrderedCancelAddMonoid.of_add_lt_add_left fun a b c hbc ↦ by
        simpa only [add_comm a] using hadd b c a hbc
    have hstrict : IsStrictOrderedRing M :=
      { __ := hcancel
        zero_le_one := (hcan 0 1).mpr ⟨1, zero_add 1⟩
        exists_pair_ne := ⟨0, 1, h01⟩
        mul_lt_mul_of_pos_left := fun a ha b c hbc ↦ by
          simpa only [mul_comm a] using hmul b c a ⟨hbc, ha⟩
        mul_lt_mul_of_pos_right := fun a ha b c hbc ↦ hmul b c a ⟨hbc, ha⟩ }
    let succOrd : SuccOrder M :=
      SuccOrder.ofSuccLeIff (· + 1) fun {a b} ↦ (hdisc a b).symm
    exact ⟨hstrict, hcan_cls, ⟨{ __ := succOrd, succ_eq_add_one := fun _ ↦ rfl }⟩⟩
  · rintro ⟨hstrict, hcan, ⟨hsucc⟩⟩
    rw [paMinusTheory_def, Theory.model_union_iff]
    refine ⟨inferInstance, ?_⟩
    simp only [Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨by rw [realize_addAssocSentence]; exact add_assoc,
      by rw [realize_addCommSentence]; exact add_comm,
      by rw [realize_addZeroSentence]; exact add_zero,
      by rw [realize_mulAssocSentence]; exact mul_assoc,
      by rw [realize_mulCommSentence]; exact mul_comm,
      by rw [realize_mulOneSentence]; exact mul_one,
      by rw [realize_mulZeroSentence]; exact mul_zero,
      by rw [realize_leftDistribSentence]; exact mul_add,
      by rw [realize_zeroNeOneSentence]; exact zero_ne_one,
      by rw [realize_addLtAddRightSentence]; exact fun _ _ z hxy ↦ add_lt_add_left hxy z,
      by rw [realize_mulLtMulRightPosSentence]
         exact fun _ _ _ ⟨hxy, hz⟩ ↦ mul_lt_mul_of_pos_right hxy hz,
      by rw [realize_leIffExistsAddSentence]
         exact fun _ _ ↦ le_iff_exists_add.trans (exists_congr fun _ ↦ eq_comm),
      by rw [realize_discreteArithSentence]; exact fun _ _ ↦ Order.add_one_le_iff.symm⟩

/-- Every compatible nontrivial strictly ordered, canonically ordered commutative semiring with
order successor `x ↦ x + 1` models `paMinusTheory`. -/
theorem models_paMinusTheory_of_discreteOrderedSemiring (M : Type*)
    [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M]
    [SuccAddOrder M] [CompatibleArithmetic M] : M ⊨ paMinusTheory :=
  models_paMinusTheory_iff.mpr ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩

end FirstOrder.Arithmetic

namespace Nat

/-- Standard natural numbers `ℕ` model `FirstOrder.Arithmetic.paMinusTheory`. -/
instance models_paMinusTheory : ℕ ⊨ FirstOrder.Arithmetic.paMinusTheory :=
  FirstOrder.Arithmetic.models_paMinusTheory_of_discreteOrderedSemiring ℕ

end Nat

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-- Nonnegative rationals `ℚ≥0` (with `compatibleArithmeticOf ℚ≥0`) refute
`discreteArithSentence` at `x = 0`, `y = 1 / 2`. -/
theorem not_realize_discreteArithSentence_nnrat :
    let _ : CompatibleArithmetic ℚ≥0 := compatibleArithmeticOf ℚ≥0
    ¬ (ℚ≥0 ⊨ discreteArithSentence) := by
  dsimp only
  let _ : CompatibleArithmetic ℚ≥0 := compatibleArithmeticOf ℚ≥0
  rw [realize_discreteArithSentence]; push Not
  refine ⟨0, 1 / 2, Or.inl ⟨by positivity, ?_⟩⟩
  have hmul : (1 / 2 : ℚ≥0) * 2 < 1 * 2 := by simp
  simpa only [zero_add] using lt_of_mul_lt_mul_right hmul (by positivity : (0 : ℚ≥0) ≤ 2)

/-- Nonnegative rationals `ℚ≥0` (with `compatibleArithmeticOf ℚ≥0`) are a nontrivial strictly
ordered, canonically ordered commutative semiring that does not model `paMinusTheory`. -/
theorem not_models_paMinusTheory_nnrat :
    let _ : CompatibleArithmetic ℚ≥0 := compatibleArithmeticOf ℚ≥0
    Nontrivial ℚ≥0 ∧ ¬ (ℚ≥0 ⊨ paMinusTheory) := by
  dsimp only
  let _ : CompatibleArithmetic ℚ≥0 := compatibleArithmeticOf ℚ≥0
  refine ⟨inferInstance, fun hmodel ↦ not_realize_discreteArithSentence_nnrat ?_⟩
  exact @Theory.realize_sentence_of_mem _ ℚ≥0 _ paMinusTheory hmodel _ (Or.inr (by simp))

/-- Every model of `paMinusTheory` models `Language.arithmetic.linearOrderTheory`. -/
instance instModelsLinearOrderTheoryOfPaMinus (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ paMinusTheory] : M ⊨ Language.arithmetic.linearOrderTheory :=
  h.mono Set.subset_union_left

section AbstractExtractors
variable (M : Type*) [Language.arithmetic.Structure M] [M ⊨ paMinusTheory]

/-- Canonical `LinearOrder` extracted on an abstract `Language.arithmetic.Structure` modelling
`paMinusTheory`, interpreting `≤` via `leSymb`. -/
@[instance_reducible]
noncomputable def linearOrderOfPaMinus : LinearOrder M :=
  let _ : DecidableRel (fun a b : M ↦ RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b]) :=
    Classical.decRel _
  Language.arithmetic.linearOrderOfModels M

attribute [local instance] zeroOfStructure oneOfStructure addOfStructure mulOfStructure in
/-- Canonical `CommSemiring` extracted on an abstract `Language.arithmetic.Structure` modelling
`paMinusTheory`, interpreting `(0, 1, +, *)` via the structure's function symbols. -/
@[instance_reducible]
def commSemiringOfPaMinus : CommSemiring M := by
  let _ := leOfStructure M
  let _ := compatibleArithmeticOfStructure M
  have hmem : ∀ {σ : Language.arithmetic.Sentence},
      σ ∈ ({addAssocSentence, addCommSentence, addZeroSentence, mulAssocSentence, mulCommSentence,
        mulOneSentence, mulZeroSentence, leftDistribSentence} : Set Language.arithmetic.Sentence) →
        M ⊨ σ :=
    fun hσ ↦ Theory.realize_sentence_of_mem paMinusTheory
      (Or.inr (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ ⊢; tauto))
  have hassoc := realize_addAssocSentence.mp (hmem (by simp))
  have hcomm := realize_addCommSentence.mp (hmem (by simp))
  have hadd0 := realize_addZeroSentence.mp (hmem (by simp))
  have hmassoc := realize_mulAssocSentence.mp (hmem (by simp))
  have hmcomm := realize_mulCommSentence.mp (hmem (by simp))
  have hm1 := realize_mulOneSentence.mp (hmem (by simp))
  have hm0 := realize_mulZeroSentence.mp (hmem (by simp))
  have hldist := realize_leftDistribSentence.mp (hmem (by simp))
  exact
    { add_assoc := hassoc, zero_add := fun x ↦ (hcomm 0 x).trans (hadd0 x), add_zero := hadd0,
      nsmul := nsmulRec, add_comm := hcomm, left_distrib := hldist,
      right_distrib := fun x y w ↦ by rw [hmcomm, hldist, hmcomm x w, hmcomm y w],
      zero_mul := fun x ↦ (hmcomm 0 x).trans (hm0 x), mul_zero := hm0, mul_assoc := hmassoc,
      one_mul := fun x ↦ (hmcomm 1 x).trans (hm1 x), mul_one := hm1,
      natCast := Nat.unaryCast, natCast_zero := rfl, natCast_succ := fun _ ↦ rfl,
      npow := npowRec, mul_comm := hmcomm }

attribute [local instance] commSemiringOfPaMinus linearOrderOfPaMinus

/-- Compatibility of `commSemiringOfPaMinus M` and `linearOrderOfPaMinus M` with the given
`Language.arithmetic.Structure M` (`toStructure` is definitionally the ambient structure). -/
@[instance_reducible]
def compatibleArithmeticOfPaMinus : CompatibleArithmetic M where
  funMap_zero := by simp only [Fin.forall_fin_zero_pi]; rfl
  funMap_one := by simp only [Fin.forall_fin_zero_pi]; rfl
  funMap_add := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
  funMap_mul := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
  relMap_le := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl

attribute [local instance] compatibleArithmeticOfPaMinus

/-- Canonical `IsStrictOrderedRing` instance on an abstract model of `paMinusTheory`. -/
theorem isStrictOrderedRingOfPaMinus : IsStrictOrderedRing M := by
  have hm : M ⊨ paMinusTheory := ‹M ⊨ paMinusTheory›
  exact (@models_paMinusTheory_iff M (commSemiringOfPaMinus M) (linearOrderOfPaMinus M)
    (compatibleArithmeticOfPaMinus M)).mp hm |>.1

/-- Canonical `CanonicallyOrderedAdd` instance on an abstract model of `paMinusTheory`. -/
theorem canonicallyOrderedAddOfPaMinus : CanonicallyOrderedAdd M := by
  have hm : M ⊨ paMinusTheory := ‹M ⊨ paMinusTheory›
  exact (@models_paMinusTheory_iff M (commSemiringOfPaMinus M) (linearOrderOfPaMinus M)
    (compatibleArithmeticOfPaMinus M)).mp hm |>.2.1

/-- Canonical `SuccAddOrder` instance (`succ x = x + 1`) on an abstract model of
`paMinusTheory`. -/
@[instance_reducible]
noncomputable def succAddOrderOfPaMinus : SuccAddOrder M where
  __ := SuccOrder.ofSuccLeIff (· + 1) fun {a b} ↦ by
    have hm : M ⊨ paMinusTheory := ‹M ⊨ paMinusTheory›
    exact (realize_discreteArithSentence.mp
      (@Theory.realize_sentence_of_mem _ M _ paMinusTheory hm _ (Or.inr (by simp))) a b).symm
  succ_eq_add_one _ := rfl

end AbstractExtractors

/-! ### 3. Standard Numeral Initial Segment and End-Extension Embedding -/

/-- Canonical `Language.arithmetic`-embedding `ℕ ↪[Language.arithmetic] M` sending `n ↦ (n : M)`
into any compatible strictly ordered commutative semiring `M`. -/
def standardEmbeddingOfDiscrete (M : Type*) [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CompatibleArithmetic M] : ℕ ↪[Language.arithmetic] M :=
  embeddingOfOrderRingHom (Nat.castRingHom M) Nat.cast_injective fun _ _ ↦ Nat.cast_le

/-- Definitional equation unfolding `standardEmbeddingOfDiscrete M`. -/
theorem standardEmbeddingOfDiscrete_def (M : Type*) [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CompatibleArithmetic M] :
    standardEmbeddingOfDiscrete M =
      embeddingOfOrderRingHom (Nat.castRingHom M) Nat.cast_injective (fun _ _ ↦ Nat.cast_le) :=
  rfl

/-- Evaluation of `standardEmbeddingOfDiscrete M` at `n : ℕ` equals `(n : M)`. -/
@[simp, grind =] theorem standardEmbeddingOfDiscrete_apply (M : Type*) [CommSemiring M]
    [LinearOrder M] [IsStrictOrderedRing M] [CompatibleArithmetic M] (n : ℕ) :
    standardEmbeddingOfDiscrete M n = (n : M) := rfl

/-- `standardEmbeddingOfDiscrete M` is an end extension of `ℕ`. -/
theorem isEndExtension_standardEmbeddingOfDiscrete (M : Type*) [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]
    [CompatibleArithmetic M] :
    (standardEmbeddingOfDiscrete M).IsEndExtension := by
  rw [Embedding.isEndExtension_iff]; intro n b hb; exact mem_range_natCast_of_le_natCast hb

private lemma eq_natCast_of_arithmeticHom {M : Type*} [AddMonoidWithOne M] [Mul M] [LE M]
    [CompatibleArithmetic M] {F : Type*} [FunLike F ℕ M]
    [Language.arithmetic.HomClass F ℕ M] (f : F) (n : ℕ) : f n = (n : M) := by
  induction n with
  | zero => simpa [funMap_zero] using HomClass.map_fun f zeroFunc ![]
  | succ n ih =>
    have hadd := HomClass.map_fun f addFunc ![n, 1]
    have hone := HomClass.map_fun f oneFunc ![]
    simp only [funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply] at hadd
    simp only [funMap_one] at hone
    rw [hadd, ih, hone, Nat.cast_add, Nat.cast_one]

/-- Every `Language.arithmetic`-homomorphism `f : ℕ → M` into a compatible strictly ordered
commutative semiring coincides with `standardEmbeddingOfDiscrete M`. -/
theorem eq_standardEmbeddingOfDiscrete_of_homClass {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CompatibleArithmetic M]
    {F : Type*} [FunLike F ℕ M] [Language.arithmetic.HomClass F ℕ M] (f : F) (n : ℕ) :
    f n = standardEmbeddingOfDiscrete M n :=
  eq_natCast_of_arithmeticHom f n

section AbstractStandardEmbedding

/-- Canonical `Language.arithmetic`-embedding `ℕ ↪[Language.arithmetic] M` from standard
arithmetic `ℕ` into any abstract model `M ⊨ paMinusTheory`. -/
noncomputable def standardEmbedding (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] : ℕ ↪[Language.arithmetic] M :=
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  let _ := isStrictOrderedRingOfPaMinus M
  standardEmbeddingOfDiscrete M

/-- Definitional equation unfolding `standardEmbedding M` into `standardEmbeddingOfDiscrete M`. -/
theorem standardEmbedding_def (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] :
    standardEmbedding M =
      @standardEmbeddingOfDiscrete M (commSemiringOfPaMinus M) (linearOrderOfPaMinus M)
        (isStrictOrderedRingOfPaMinus M) (compatibleArithmeticOfPaMinus M) := rfl

/-- On any model `M ⊨ paMinusTheory` equipped with compatible `(0, 1, +, *, ≤)` and
`AddMonoidWithOne M`, `standardEmbedding M n` evaluates to `(n : M)`. -/
@[simp, grind =] theorem standardEmbedding_apply {M : Type*} [AddMonoidWithOne M] [Mul M] [LE M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (n : ℕ) :
    standardEmbedding M n = (n : M) :=
  eq_natCast_of_arithmeticHom (standardEmbedding M) n

/-- On an abstract model `M ⊨ paMinusTheory`, `standardEmbedding M n` realizes the numeral term
`(n : Language.arithmetic.Term Empty)`. -/
theorem standardEmbedding_eq_realize_natCast (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ paMinusTheory] (n : ℕ) :
    standardEmbedding M n = Term.realize default (n : Language.arithmetic.Term Empty) := by
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  rw [@standardEmbedding_apply M _ _ _ (compatibleArithmeticOfPaMinus M) h n, realize_natCast]

/-- On a compatible discrete ordered semiring `M`, `standardEmbedding M` agrees identically with
`standardEmbeddingOfDiscrete M`. -/
@[simp, grind =] theorem standardEmbedding_eq_standardEmbeddingOfDiscrete (M : Type*)
    [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M]
    [SuccAddOrder M] [CompatibleArithmetic M] :
    @standardEmbedding M _ (models_paMinusTheory_of_discreteOrderedSemiring M) =
      standardEmbeddingOfDiscrete M := by
  let _ : M ⊨ paMinusTheory := models_paMinusTheory_of_discreteOrderedSemiring M
  ext n; simp

/-- In any abstract model `M ⊨ paMinusTheory` (with `LE M` induced via `leOfStructure M`),
`standardEmbedding M` is an end extension of `ℕ`. -/
theorem isEndExtension_standardEmbedding_of_structure (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ paMinusTheory] :
    @Embedding.IsEndExtension _ ℕ M _ _ (leOfStructure M) (standardEmbedding M) := by
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  let _ := isStrictOrderedRingOfPaMinus M
  let _ := canonicallyOrderedAddOfPaMinus M
  let _ := succAddOrderOfPaMinus M
  exact isEndExtension_standardEmbeddingOfDiscrete M

/-- In any model `M ⊨ paMinusTheory` with an ordered `Language.arithmetic`-structure (`RelMap
leSymb ↔ ≤`), `standardEmbedding M` is an end extension of `ℕ`. -/
theorem isEndExtension_standardEmbedding (M : Type*) [Language.arithmetic.Structure M] [LE M]
    [Language.arithmetic.OrderedStructure M] [M ⊨ paMinusTheory] :
    (standardEmbedding M).IsEndExtension := by
  rw [Embedding.isEndExtension_iff]
  intro n b hb
  have hb' : @LE.le M (leOfStructure M) b (standardEmbedding M n) := by
    rw [leOfStructure_le_iff, relMap_leSymb]; exact hb
  exact (@Embedding.isEndExtension_iff _ ℕ M _ _ (leOfStructure M) (standardEmbedding M)).mp
    (isEndExtension_standardEmbedding_of_structure M) hb'

/-- Every nonstandard element `c ∉ Set.range (standardEmbedding M)` in an ordered model of
`paMinusTheory` strictly dominates `standardEmbedding M n` for all `n : ℕ`. -/
theorem standardEmbedding_lt_of_notMem_range {M : Type*} [Language.arithmetic.Structure M]
    [LinearOrder M] [Language.arithmetic.OrderedStructure M] [M ⊨ paMinusTheory]
    {c : M} (hc : c ∉ Set.range (standardEmbedding M)) (n : ℕ) :
    standardEmbedding M n < c :=
  (Embedding.isEndExtension_iff_forall_notMem_lt.mp (isEndExtension_standardEmbedding M)) hc n

/-- For any model `M ⊨ paMinusTheory`, `ℕ` and `M` are `Language.arithmetic`-isomorphic iff
`standardEmbedding M` is surjective. -/
theorem nonempty_equiv_nat_iff_surjective_standardEmbedding (M : Type*)
    [Language.arithmetic.Structure M] [h : M ⊨ paMinusTheory] :
    Nonempty (ℕ ≃[Language.arithmetic] M) ↔ Function.Surjective (standardEmbedding M) := by
  constructor
  · rintro ⟨e⟩
    let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have he : (e : ℕ → M) = standardEmbedding M := by
      ext n
      rw [@standardEmbedding_apply M _ _ _ (compatibleArithmeticOfPaMinus M) h n]
      exact eq_natCast_of_arithmeticHom e n
    exact he ▸ e.surjective
  · intro hsurj
    exact ⟨{ Equiv.ofBijective (standardEmbedding M) ⟨(standardEmbedding M).injective, hsurj⟩ with
      map_fun' := (standardEmbedding M).map_fun'
      map_rel' := (standardEmbedding M).map_rel' }⟩

/-- In any preordered model `M ⊨ paMinusTheory` with `Language.arithmetic.OrderedStructure M`,
`standardEmbedding M` is cofinal iff it is surjective. -/
theorem isCofinal_standardEmbedding_iff_surjective (M : Type*) [Language.arithmetic.Structure M]
    [Preorder M] [Language.arithmetic.OrderedStructure M] [M ⊨ paMinusTheory] :
    (standardEmbedding M).IsCofinal ↔ Function.Surjective (standardEmbedding M) := by
  rw [← Embedding.isEndExtension_and_isCofinal_iff_surjective]
  exact ⟨fun hcof ↦ ⟨isEndExtension_standardEmbedding M, hcof⟩, And.right⟩

end AbstractStandardEmbedding

/-! ### 4. $\Delta_0$-Absoluteness, $\Sigma_1$-Completeness, and $\Pi_1$-Reflection -/

section Persistence
variable {M : Type*} [Language.arithmetic.Structure M] [M ⊨ paMinusTheory]

/-- $\Delta_0$-absoluteness along `standardEmbedding M` for bounded formulas over any model
`M ⊨ paMinusTheory`. -/
theorem realize_isOrderDelta0_standardEmbedding_iff {α : Type*} {n : ℕ}
    {φ : Language.arithmetic.BoundedFormula α n} (hφ : φ.IsOrderDelta0)
    (v : α → ℕ) (xs : Fin n → ℕ) :
    φ.Realize (standardEmbedding M ∘ v) (standardEmbedding M ∘ xs) ↔ φ.Realize v xs := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_isOrderDelta0_iff hφ

/-- Formula-level $\Delta_0$-absoluteness along `standardEmbedding M` over `M ⊨ paMinusTheory`. -/
theorem realize_formula_isOrderDelta0_standardEmbedding_iff {α : Type*}
    {φ : Language.arithmetic.Formula α} (hφ : φ.IsOrderDelta0) (v : α → ℕ) :
    φ.Realize (standardEmbedding M ∘ v) ↔ φ.Realize v := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_formula_of_isOrderDelta0_iff hφ

/-- Sentence-level $\Delta_0$-absoluteness: every `IsOrderDelta0` sentence holds in a model
`M ⊨ paMinusTheory` iff it holds in `ℕ`. -/
theorem models_of_isOrderDelta0_iff {σ : Language.arithmetic.Sentence} (hσ : σ.IsOrderDelta0) :
    M ⊨ σ ↔ ℕ ⊨ σ := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_sentence_of_isOrderDelta0_iff hσ

/-- $\Sigma_1$-upward persistence along `standardEmbedding M` for bounded formulas from `ℕ` to any
model `M ⊨ paMinusTheory`. -/
theorem realize_isOrderSigma1_of_nat {α : Type*} {n : ℕ}
    {φ : Language.arithmetic.BoundedFormula α n} (hφ : φ.IsOrderSigma1)
    {v : α → ℕ} {xs : Fin n → ℕ} (h : φ.Realize v xs) :
    φ.Realize (standardEmbedding M ∘ v) (standardEmbedding M ∘ xs) := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_of_isOrderSigma1 hφ h

/-- Formula-level $\Sigma_1$-upward persistence along `standardEmbedding M` from `ℕ` to `M`. -/
theorem realize_formula_isOrderSigma1_of_nat {α : Type*}
    {φ : Language.arithmetic.Formula α} (hφ : φ.IsOrderSigma1)
    {v : α → ℕ} (h : φ.Realize v) : φ.Realize (standardEmbedding M ∘ v) := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_formula_of_isOrderSigma1 hφ h

/-- $\Sigma_1$-completeness of `paMinusTheory`: every `IsOrderSigma1` sentence true in `ℕ` holds
in every model `M ⊨ paMinusTheory`. -/
theorem models_of_isOrderSigma1 {σ : Language.arithmetic.Sentence} (hσ : σ.IsOrderSigma1)
    (h : ℕ ⊨ σ) : M ⊨ σ := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_sentence_of_isOrderSigma1 hσ h

/-- $\Pi_1$-downward reflection along `standardEmbedding M` for bounded formulas from any model
`M ⊨ paMinusTheory` to `ℕ`. -/
theorem realize_nat_of_isOrderPi1 {α : Type*} {n : ℕ}
    {φ : Language.arithmetic.BoundedFormula α n} (hφ : φ.IsOrderPi1)
    {v : α → ℕ} {xs : Fin n → ℕ}
    (h : φ.Realize (standardEmbedding M ∘ v) (standardEmbedding M ∘ xs)) :
    φ.Realize v xs := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_of_isOrderPi1 hφ h

/-- Formula-level $\Pi_1$-downward reflection along `standardEmbedding M` from `M` to `ℕ`. -/
theorem realize_formula_nat_of_isOrderPi1 {α : Type*}
    {φ : Language.arithmetic.Formula α} (hφ : φ.IsOrderPi1)
    {v : α → ℕ} (h : φ.Realize (standardEmbedding M ∘ v)) : φ.Realize v := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_formula_of_isOrderPi1 hφ h

/-- $\Pi_1$-reflection from `paMinusTheory`: every `IsOrderPi1` sentence satisfied in some model
`M ⊨ paMinusTheory` is true in `ℕ`. -/
theorem nat_models_of_isOrderPi1 {σ : Language.arithmetic.Sentence} (hσ : σ.IsOrderPi1)
    (h : M ⊨ σ) : ℕ ⊨ σ := by
  let _ : LE M := leOfStructure M
  exact (isEndExtension_standardEmbedding_of_structure M).realize_sentence_of_isOrderPi1 hσ h

end Persistence

/-! ### 5. Kaye's Nonstandard Polynomial Semiring $\mathbb{Z}[X]_{\ge 0}$ -/

/-- Kaye's subsemiring $\mathbb{Z}[X]_{\ge 0}$ of integer polynomials that are either `0` or have
strictly positive leading coefficient. -/
def nonnegIntPolySubsemiring : Subsemiring (Polynomial ℤ) where
  carrier := {p : Polynomial ℤ | p = 0 ∨ 0 < p.leadingCoeff}
  mul_mem' {p q} hp hq := by
    rcases hp with rfl | hp
    · exact Or.inl (zero_mul q)
    rcases hq with rfl | hq
    · exact Or.inl (mul_zero p)
    exact Or.inr (by rw [Polynomial.leadingCoeff_mul]; exact mul_pos hp hq)
  one_mem' := Or.inr (by simp)
  add_mem' {p q} hp hq := by
    rcases hp with rfl | hp
    · simpa using hq
    rcases hq with rfl | hq
    · simpa using Or.inr hp
    refine Or.inr ?_
    rcases lt_trichotomy p.degree q.degree with hlt | heq | hgt
    · rw [Polynomial.leadingCoeff_add_of_degree_lt hlt]; exact hq
    · rw [Polynomial.leadingCoeff_add_of_degree_eq heq (by omega)]; omega
    · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hgt]; exact hp
  zero_mem' := Or.inl rfl

/-- Underlying set characterization of `nonnegIntPolySubsemiring`. -/
theorem nonnegIntPolySubsemiring_def :
    (nonnegIntPolySubsemiring : Set (Polynomial ℤ)) =
      {p : Polynomial ℤ | p = 0 ∨ 0 < p.leadingCoeff} := rfl

/-- Membership characterization for `nonnegIntPolySubsemiring`. -/
@[simp, grind =] theorem mem_nonnegIntPolySubsemiring_iff {p : Polynomial ℤ} :
    p ∈ nonnegIntPolySubsemiring ↔ p = 0 ∨ 0 < p.leadingCoeff := Iff.rfl

/-- Carrier type $\mathbb{Z}[X]_{\ge 0}$ of Kaye's nonstandard polynomial semiring. -/
abbrev NonnegIntPoly : Type := nonnegIntPolySubsemiring

namespace NonnegIntPoly

/-- Underlying integer polynomial of an element of `NonnegIntPoly`. -/
def val (p : NonnegIntPoly) : Polynomial ℤ := Subtype.val p

/-- `NonnegIntPoly.val p` coincides with the subtype coercion `(p : Polynomial ℤ)`. -/
@[simp, grind =] theorem val_eq_coe (p : NonnegIntPoly) : p.val = (p : Polynomial ℤ) := rfl

/-- Explicit constructor packaging `p : Polynomial ℤ` with `hp : p ∈ nonnegIntPolySubsemiring`. -/
def mk (p : Polynomial ℤ) (hp : p ∈ nonnegIntPolySubsemiring) : NonnegIntPoly := ⟨p, hp⟩

/-- Definitional equation unfolding `NonnegIntPoly.mk`. -/
theorem mk_def (p : Polynomial ℤ) (hp : p ∈ nonnegIntPolySubsemiring) : mk p hp = ⟨p, hp⟩ := rfl

/-- Coercion of `NonnegIntPoly.mk p hp` to `Polynomial ℤ` equals `p`. -/
@[simp, grind =] theorem coe_mk (p : Polynomial ℤ) (hp : p ∈ nonnegIntPolySubsemiring) :
    (mk p hp : Polynomial ℤ) = p := rfl

/-- The indeterminate `X` as an element of `NonnegIntPoly`. -/
noncomputable def X : NonnegIntPoly := ⟨Polynomial.X, Or.inr (by simp)⟩

/-- Definitional equation unfolding `NonnegIntPoly.X`. -/
theorem X_def : X = ⟨Polynomial.X, Or.inr (by simp)⟩ := rfl

/-- The underlying polynomial of `NonnegIntPoly.X` is `Polynomial.X`. -/
@[simp, grind =] theorem val_X : (X : Polynomial ℤ) = Polynomial.X := rfl

/-- Coercing `(n : NonnegIntPoly)` to `Polynomial ℤ` yields `(n : Polynomial ℤ)`. -/
@[simp, grind =] theorem val_natCast (n : ℕ) :
    ((n : NonnegIntPoly) : Polynomial ℤ) = (n : Polynomial ℤ) := rfl

private lemma mem_or_neg_mem (r : Polynomial ℤ) :
    r ∈ nonnegIntPolySubsemiring ∨ -r ∈ nonnegIntPolySubsemiring := by
  by_cases hr : r = 0
  · exact Or.inl (Or.inl hr)
  · have hlc : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · right; refine Or.inr ?_; rw [Polynomial.leadingCoeff_neg]; omega
    · exact Or.inl (Or.inr hpos)

private lemma eq_zero_of_mem_of_neg_mem {r : Polynomial ℤ}
    (hr : r ∈ nonnegIntPolySubsemiring) (hnr : -r ∈ nonnegIntPolySubsemiring) : r = 0 := by
  rcases hr with rfl | hr
  · rfl
  rcases hnr with h0 | hnr
  · exact neg_eq_zero.mp h0
  · rw [Polynomial.leadingCoeff_neg] at hnr; omega

/-- Decidability of membership in `nonnegIntPolySubsemiring` via `Polynomial ℤ`'s decidable
equality and `ℤ`'s decidable order. -/
noncomputable instance instDecidablePredMem : DecidablePred (· ∈ nonnegIntPolySubsemiring) :=
  fun p ↦ inferInstanceAs (Decidable (p = 0 ∨ 0 < p.leadingCoeff))

/-- Lexicographic leading-coefficient `LinearOrder` on `NonnegIntPoly`, given by
`p ≤ q ↔ (q : Polynomial ℤ) - (p : Polynomial ℤ) ∈ nonnegIntPolySubsemiring`. -/
noncomputable instance instLinearOrder : LinearOrder NonnegIntPoly where
  le p q := (q : Polynomial ℤ) - (p : Polynomial ℤ) ∈ nonnegIntPolySubsemiring
  le_refl p := by simp
  le_trans p q r hpq hqr := by
    have heq : (r : Polynomial ℤ) - p = ((r : Polynomial ℤ) - q) + ((q : Polynomial ℤ) - p) := by
      ring
    rw [heq]; exact nonnegIntPolySubsemiring.add_mem hqr hpq
  le_antisymm p q hpq hqp := by
    exact Subtype.ext <| sub_eq_zero.mp <|
      eq_zero_of_mem_of_neg_mem hqp (by simpa only [neg_sub] using hpq)
  le_total p q := by
    exact (mem_or_neg_mem ((q : Polynomial ℤ) - p)).imp_right (by simpa only [neg_sub] using ·)
  toDecidableLE p q := instDecidablePredMem ((q : Polynomial ℤ) - p)

/-- Order characterization on `NonnegIntPoly`: `p ≤ q` iff
`(q : Polynomial ℤ) - (p : Polynomial ℤ) ∈ nonnegIntPolySubsemiring`. -/
theorem le_iff {p q : NonnegIntPoly} :
    p ≤ q ↔ (q : Polynomial ℤ) - (p : Polynomial ℤ) ∈ nonnegIntPolySubsemiring := Iff.rfl

/-- Strict order characterization on `NonnegIntPoly`: `p < q` iff
`0 < ((q : Polynomial ℤ) - (p : Polynomial ℤ)).leadingCoeff`. -/
theorem lt_iff {p q : NonnegIntPoly} :
    p < q ↔ 0 < ((q : Polynomial ℤ) - (p : Polynomial ℤ)).leadingCoeff := by
  rw [lt_iff_le_and_ne, le_iff, mem_nonnegIntPolySubsemiring_iff]
  refine ⟨fun ⟨hor, hne⟩ ↦ hor.elim (fun h0 ↦ absurd (Subtype.ext (sub_eq_zero.mp h0).symm) hne) id,
    fun hpos ↦ ⟨Or.inr hpos, fun heq ↦ by subst heq; simp at hpos⟩⟩

/-- `NonnegIntPoly` is canonically ordered with respect to addition (`p ≤ q ↔ ∃ r, q = p + r`). -/
instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd NonnegIntPoly where
  exists_add_of_le {p q} hpq :=
    ⟨⟨(q : Polynomial ℤ) - p, hpq⟩, Subtype.ext (add_sub_cancel (p : Polynomial ℤ) q).symm⟩
  le_add_self p q := by
    rw [le_iff]; simpa only [Subsemiring.coe_add, add_sub_cancel_right] using q.property
  le_self_add p q := by
    rw [le_iff]; simpa only [Subsemiring.coe_add, add_sub_cancel_left] using q.property

/-- `NonnegIntPoly` is a nontrivial strictly ordered commutative semiring. -/
instance instIsStrictOrderedRing : IsStrictOrderedRing NonnegIntPoly :=
  { __ := IsOrderedCancelAddMonoid.of_add_lt_add_left fun a b c hbc ↦ by
      rw [lt_iff] at hbc ⊢; simpa only [Subsemiring.coe_add, add_sub_add_left_eq_sub] using hbc
    zero_le_one := by rw [le_iff]; simp
    exists_pair_ne := ⟨0, 1, fun h ↦ by have h1 := congr_arg Subtype.val h; simp at h1⟩
    mul_lt_mul_of_pos_left := fun a ha b c hbc ↦ by
      rw [lt_iff] at ha hbc ⊢; simp only [Subsemiring.coe_zero, sub_zero] at ha
      rw [show ((a * c : NonnegIntPoly) : Polynomial ℤ) - ((a * b : NonnegIntPoly) : Polynomial ℤ) =
          (a : Polynomial ℤ) * ((c : Polynomial ℤ) - b) by simp [mul_sub],
        Polynomial.leadingCoeff_mul]
      exact mul_pos ha hbc
    mul_lt_mul_of_pos_right := fun a ha b c hbc ↦ by
      rw [lt_iff] at ha hbc ⊢; simp only [Subsemiring.coe_zero, sub_zero] at ha
      rw [show ((c * a : NonnegIntPoly) : Polynomial ℤ) - ((b * a : NonnegIntPoly) : Polynomial ℤ) =
          ((c : Polynomial ℤ) - b) * (a : Polynomial ℤ) by simp [sub_mul],
        Polynomial.leadingCoeff_mul]
      exact mul_pos hbc ha }

private lemma sub_one_mem_of_leadingCoeff_pos {r : Polynomial ℤ}
    (hr : 0 < r.leadingCoeff) : r - 1 ∈ nonnegIntPolySubsemiring := by
  by_cases hdeg : r.degree ≤ 0
  · rw [Polynomial.eq_C_of_degree_le_zero hdeg] at hr ⊢
    simp only [Polynomial.leadingCoeff_C] at hr
    rw [← Polynomial.C_1, ← map_sub, mem_nonnegIntPolySubsemiring_iff,
      Polynomial.C_eq_zero, Polynomial.leadingCoeff_C]; omega
  · push Not at hdeg
    refine Or.inr ?_
    rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
    · exact hr
    · simpa only [Polynomial.degree_neg, Polynomial.degree_one] using hdeg

private lemma add_one_le_iff_lt_aux {p q : NonnegIntPoly} : p + 1 ≤ q ↔ p < q := by
  rw [le_iff, lt_iff, Subsemiring.coe_add, Subsemiring.coe_one, ← sub_sub]
  refine ⟨fun h ↦ ?_, sub_one_mem_of_leadingCoeff_pos⟩
  have hsum := nonnegIntPolySubsemiring.add_mem h nonnegIntPolySubsemiring.one_mem
  rw [sub_add_cancel] at hsum
  rcases hsum with h0 | hpos
  · rw [h0, zero_sub, mem_nonnegIntPolySubsemiring_iff, neg_eq_zero,
      Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_one] at h
    exact h.elim (fun h10 ↦ absurd h10 one_ne_zero) fun hlt ↦ by omega
  · exact hpos

/-- Order successor `p ↦ p + 1` on `NonnegIntPoly`. -/
noncomputable instance instSuccOrder : SuccOrder NonnegIntPoly :=
  SuccOrder.ofSuccLeIff (· + 1) fun {_ _} ↦ by exact add_one_le_iff_lt_aux

/-- `NonnegIntPoly` is a `SuccAddOrder` with `succ p = p + 1`. -/
noncomputable instance instSuccAddOrder : SuccAddOrder NonnegIntPoly where
  succ_eq_add_one _ := rfl

/-- Canonical `CompatibleArithmetic` structure on `NonnegIntPoly`. -/
noncomputable instance instCompatibleArithmetic : CompatibleArithmetic NonnegIntPoly :=
  compatibleArithmeticOf NonnegIntPoly

/-- Kaye's polynomial semiring `NonnegIntPoly` models `paMinusTheory`. -/
instance models_paMinusTheory : NonnegIntPoly ⊨ paMinusTheory :=
  models_paMinusTheory_of_discreteOrderedSemiring NonnegIntPoly

/-- Every standard numeral `(n : NonnegIntPoly)` is strictly below `NonnegIntPoly.X`. -/
theorem natCast_lt_X (n : ℕ) : (n : NonnegIntPoly) < X := by
  rw [lt_iff, val_X, val_natCast]
  by_cases hn : n = 0
  · subst hn; simp
  · have hdeg : ((n : Polynomial ℤ)).degree < (Polynomial.X : Polynomial ℤ).degree :=
      (Polynomial.degree_natCast_le n).trans_lt (by rw [Polynomial.degree_X]; decide)
    rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
    · simp
    · simpa only [Polynomial.degree_neg] using hdeg

/-- The indeterminate `NonnegIntPoly.X` is a nonstandard element outside
`Set.range (Nat.cast : ℕ → NonnegIntPoly)`. -/
theorem X_notMem_range_natCast : X ∉ Set.range (Nat.cast : ℕ → NonnegIntPoly) :=
  fun ⟨n, hn⟩ ↦ (natCast_lt_X n).ne hn

/-- The standard numeral embedding `standardEmbedding NonnegIntPoly` is not surjective. -/
theorem not_surjective_standardEmbedding :
    ¬ Function.Surjective (standardEmbedding NonnegIntPoly) := by
  intro hsurj; obtain ⟨n, hn⟩ := hsurj X; rw [standardEmbedding_apply] at hn
  exact X_notMem_range_natCast ⟨n, hn⟩

/-- `standardEmbedding NonnegIntPoly` is a proper end extension of `ℕ`. -/
theorem isProperEndExtension_standardEmbedding :
    (standardEmbedding NonnegIntPoly).IsProperEndExtension :=
  ⟨isEndExtension_standardEmbedding NonnegIntPoly, not_surjective_standardEmbedding⟩

/-- In `NonnegIntPoly`, `X` is neither `2 * q` nor `2 * q + 1` for any `q : NonnegIntPoly`. -/
theorem not_exists_even_or_odd_X :
    ¬ ∃ q : NonnegIntPoly, X = 2 * q ∨ X = 2 * q + 1 := by
  rintro ⟨q, hq | hq⟩
  · have h1 := congr_arg (fun p : NonnegIntPoly ↦ (p : Polynomial ℤ).coeff 1) hq
    simp only [val_X, Polynomial.coeff_X_one, Subsemiring.coe_mul,
      show ((2 : NonnegIntPoly) : Polynomial ℤ) = 2 from rfl, Polynomial.coeff_ofNat_mul] at h1
    omega
  · have h1 := congr_arg (fun p : NonnegIntPoly ↦ (p : Polynomial ℤ).coeff 1) hq
    simp only [val_X, Polynomial.coeff_X_one, Subsemiring.coe_add, Subsemiring.coe_mul,
      Subsemiring.coe_one, show ((2 : NonnegIntPoly) : Polynomial ℤ) = 2 from rfl,
      Polynomial.coeff_add, Polynomial.coeff_one, one_ne_zero, ↓reduceIte, add_zero,
      Polynomial.coeff_ofNat_mul] at h1
    omega

/-- Kaye's polynomial semiring `NonnegIntPoly` refutes `paritySentence`. -/
theorem not_realize_paritySentence_nonnegIntPoly : ¬ (NonnegIntPoly ⊨ paritySentence) := by
  rw [realize_paritySentence]; intro hall; obtain ⟨q, hq⟩ := hall X
  rw [one_add_one_eq_two] at hq; exact not_exists_even_or_odd_X ⟨q, hq⟩

end NonnegIntPoly

/-- Semantic independence of parity division from `paMinusTheory`: `NonnegIntPoly` is a nontrivial
model of `paMinusTheory` in which `paritySentence` fails, whereas `ℕ` models both `paMinusTheory`
and `paritySentence`. -/
theorem not_entails_paritySentence_paMinusTheory :
    (ℕ ⊨ paMinusTheory ∧ ℕ ⊨ paritySentence) ∧
      (Nontrivial NonnegIntPoly ∧ NonnegIntPoly ⊨ paMinusTheory ∧
        ¬ (NonnegIntPoly ⊨ paritySentence)) := by
  refine ⟨⟨inferInstance, ?_⟩, ⟨inferInstance, inferInstance,
    NonnegIntPoly.not_realize_paritySentence_nonnegIntPoly⟩⟩
  rw [realize_paritySentence]; intro n; refine ⟨n / 2, ?_⟩
  have hmod := Nat.div_add_mod n 2
  have hlt := Nat.mod_lt n (by positivity : 0 < 2)
  omega

end FirstOrder.Arithmetic
