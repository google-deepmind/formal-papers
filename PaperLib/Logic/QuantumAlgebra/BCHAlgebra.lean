module

public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Mathlib.Algebra.Group.Defs

import Mathlib.Tactic.FinCases

/-!
# BCH-Algebras, BCK-Algebra Embeddings, and First-Order Quasivariety Semantics

This module formalizes Hu–Li BCH-algebras `(X, *, 0)` of type `(2, 0)` satisfying self-annihilation
`bchMul x x = 0` (`B1`), antisymmetry `bchMul x y = 0 → bchMul y x = 0 → x = y` (`B2`), and right
commutativity `bchMul (bchMul x y) z = bchMul (bchMul x z) y` (`B3`), together with their
fundamental algebraic identities, additive-group subtraction structures, canonical bridge and
characterization inside `BCKAlgebra`, a four-element proper (non-BCI) BCH-algebra witness, and a
universal-algebraic equivalence with models of the standard BCH quasivariety over the type-`(2, 0)`
first-order language `FirstOrder.Language.bch`.

## Main declarations

- `BCHAlgebra`: typeclass of BCH-algebras `(X, *, 0)` with extensionality `BCHAlgebra.ext`.
- `BCHAlgebra.zero_bchMul_zero`, `BCHAlgebra.bchMul_bchMul_self`,
  `BCHAlgebra.bchMul_bchMul_bchMul_self`, `BCHAlgebra.zero_bchMul_bchMul_bchMul`,
  `BCHAlgebra.bchMul_zero`, `BCHAlgebra.bchMul_bchMul_self_bchMul`: fundamental algebraic
  identities of BCH-algebras.
- `BCHAlgebra.instPUnit`, `BCHAlgebra.instProd`, `BCHAlgebra.instPi`,
  `BCHAlgebra.ofAddCommGroup`: canonical unit, product, indexed power, and additive-group
  subtraction BCH-algebra structures.
- `BCHAlgebra.IsBCK`, `BCHAlgebra.IsBCI`, `BCKAlgebra.toBCHAlgebra`,
  `BCHAlgebra.toBCKAlgebraOfIsBCIOfIsBCK`, `BCHAlgebra.equivBCKAlgebra`: exact embedding and
  bijective characterization of `BCKAlgebra` among BCH-algebras satisfying `IsBCI` and `IsBCK`.
- `BCHAlgebra.FourElemProperBCH`: explicit four-element proper BCH-algebra satisfying `IsBCK`
  while violating `IsBCI`.
- `FirstOrder.BchFunc`, `FirstOrder.Language.bch`, `FirstOrder.Language.bchTermZero`,
  `FirstOrder.Language.bchTermMul`, `FirstOrder.Language.bchB1Eq`,
  `FirstOrder.Language.bchB3Eq`, `FirstOrder.Language.bchB2Quasi`,
  `FirstOrder.Language.bchQuasivariety`, `BCHAlgebra.toBchStructure`,
  `BCHAlgebra.equivBchQuasivariety`: first-order signature and quasivariety representation of
  BCH-algebras.

## References

* Dudek, W. A. and Thomys, J. (1990), On decompositions of BCH-algebras, Math. Japonica 35,
  1131-1138 (relevant for basic BCH calculus and proper BCH examples)
* Mahesh Ramani, Shlok Kumar, *An Optimal 14-Symbol Hybrid Basis for BCH-Algebras*,
  arXiv:2603.29137 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### Hu–Li BCH-Algebras and Fundamental Calculus -/

/-- A *BCH-algebra* `(X, *, 0)` in the sense of Hu and Li (1983): an algebra of type `(2, 0)`
satisfying self-annihilation `x * x = 0`, antisymmetry `x * y = 0 → y * x = 0 → x = y`, and
right commutativity `(x * y) * z = (x * z) * y`. -/
class BCHAlgebra (X : Type*) extends Zero X where
  /-- Binary BCH operation `x * y`. -/
  bchMul : X → X → X
  /-- Self-annihilation (`B1`): `x * x = 0`. -/
  bchMul_self (x : X) : bchMul x x = 0
  /-- Antisymmetry (`B2`): if `x * y = 0` and `y * x = 0`, then `x = y`. -/
  bchMul_antisymm {x y : X} : bchMul x y = 0 → bchMul y x = 0 → x = y
  /-- Right commutativity (`B3`): `(x * y) * z = (x * z) * y`. -/
  bchMul_left_comm (x y z : X) : bchMul (bchMul x y) z = bchMul (bchMul x z) y

attribute [simp, grind =] BCHAlgebra.bchMul_self

namespace BCHAlgebra

/-- Extensionality for `BCHAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : BCHAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hmul : ∀ x y : X, @bchMul X A x y = @bchMul X B x y) : A = B := by
  cases A
  cases B
  dsimp only at h0 hmul
  rename_i zA mulA _ _ _ zB mulB _ _ _
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  subst hz
  have hf : mulA = mulB := funext₂ hmul
  subst hf
  rfl

section BasicCalculus

variable {X : Type*} [BCHAlgebra X]

/-- Right commutativity `(x * y) * z = (x * z) * y` (alias for `bchMul_left_comm` matching
Mathlib's `sub_right_comm` convention). -/
theorem bchMul_right_comm (x y z : X) : bchMul (bchMul x y) z = bchMul (bchMul x z) y :=
  bchMul_left_comm x y z

/-- In any BCH-algebra, `0 * 0 = 0`. -/
theorem zero_bchMul_zero : bchMul (0 : X) 0 = 0 :=
  bchMul_self 0

/-- Cancellation identity `(x * y) * x = 0 * y` in any BCH-algebra. -/
theorem bchMul_bchMul_self (x y : X) : bchMul (bchMul x y) x = bchMul 0 y := by
  rw [bchMul_left_comm, bchMul_self]

/-- Left cancellation identity `((x * y) * z) * (x * z) = 0 * y` in any BCH-algebra. -/
theorem bchMul_bchMul_bchMul_self (x y z : X) :
    bchMul (bchMul (bchMul x y) z) (bchMul x z) = bchMul 0 y := by
  rw [bchMul_left_comm x y z, bchMul_bchMul_self]

/-- Double-left-application identity `0 * (x * (x * y)) = 0 * y` in any BCH-algebra. -/
theorem zero_bchMul_bchMul_bchMul (x y : X) :
    bchMul 0 (bchMul x (bchMul x y)) = bchMul 0 y := by
  simpa only [bchMul_self] using bchMul_bchMul_bchMul_self x y (bchMul x y)

/-- Fundamental absorption identity `(x * (x * y)) * y = 0` in any BCH-algebra. -/
@[simp, grind =]
theorem bchMul_bchMul_self_bchMul (x y : X) :
    bchMul (bchMul x (bchMul x y)) y = 0 := by
  rw [bchMul_left_comm, bchMul_self]

/-- Right identity `x * 0 = x` in any BCH-algebra. -/
@[simp, grind =]
theorem bchMul_zero (x : X) : bchMul x 0 = x := by
  have h1 : bchMul (bchMul x 0) x = 0 := by
    rw [bchMul_left_comm, bchMul_self, zero_bchMul_zero]
  have h2 : bchMul x (bchMul x 0) = 0 := by
    have hL : bchMul (bchMul x (bchMul x 0)) 0 = 0 :=
      bchMul_bchMul_self_bchMul x 0
    have hR : bchMul 0 (bchMul x (bchMul x 0)) = 0 := by
      rw [zero_bchMul_bchMul_bchMul x 0, zero_bchMul_zero]
    exact bchMul_antisymm hL hR
  exact bchMul_antisymm h1 h2

end BasicCalculus

/-! ### Canonical Constructions: Unit, Products, Powers, and Additive Groups -/

section Constructions

/-- Canonical trivial BCH-algebra structure on `PUnit`. -/
instance instPUnit : BCHAlgebra PUnit.{u + 1} where
  bchMul _ _ := PUnit.unit
  bchMul_self _ := rfl
  bchMul_antisymm _ _ := rfl
  bchMul_left_comm _ _ _ := rfl

/-- Evaluation of `bchMul` on `PUnit`. -/
@[simp]
theorem punit_bchMul (x y : PUnit.{u + 1}) : bchMul x y = PUnit.unit := rfl

/-- Canonical componentwise BCH-algebra structure on a binary product `X × Y`. -/
instance instProd {X : Type u} {Y : Type v} [BCHAlgebra X] [BCHAlgebra Y] :
    BCHAlgebra (X × Y) where
  bchMul a b := (bchMul a.1 b.1, bchMul a.2 b.2)
  bchMul_self a := Prod.ext (bchMul_self a.1) (bchMul_self a.2)
  bchMul_antisymm h₁ h₂ :=
    Prod.ext
      (bchMul_antisymm (congrArg Prod.fst h₁) (congrArg Prod.fst h₂))
      (bchMul_antisymm (congrArg Prod.snd h₁) (congrArg Prod.snd h₂))
  bchMul_left_comm a b c := Prod.ext (bchMul_left_comm a.1 b.1 c.1) (bchMul_left_comm a.2 b.2 c.2)

/-- Evaluation of `bchMul` on a product `X × Y`. -/
@[simp]
theorem prod_bchMul {X : Type u} {Y : Type v} [BCHAlgebra X] [BCHAlgebra Y] (a b : X × Y) :
    bchMul a b = (bchMul a.1 b.1, bchMul a.2 b.2) := rfl

/-- Canonical pointwise BCH-algebra structure on an indexed product `∀ i, F i`. -/
instance instPi {ι : Type u} {F : ι → Type v} [∀ i, BCHAlgebra (F i)] :
    BCHAlgebra (∀ i, F i) where
  bchMul f g i := bchMul (f i) (g i)
  bchMul_self f := funext fun i ↦ bchMul_self (f i)
  bchMul_antisymm h₁ h₂ := funext fun i ↦ bchMul_antisymm (congr_fun h₁ i) (congr_fun h₂ i)
  bchMul_left_comm f g h := funext fun i ↦ bchMul_left_comm (f i) (g i) (h i)

/-- Evaluation of `bchMul` on an indexed product `∀ i, F i`. -/
@[simp]
theorem pi_bchMul {ι : Type u} {F : ι → Type v} [∀ i, BCHAlgebra (F i)]
    (f g : ∀ i, F i) (i : ι) :
    bchMul f g i = bchMul (f i) (g i) := rfl

/-- Any additive commutative group `(G, +, 0)` becomes a BCH-algebra under subtraction
`x * y := x - y`. -/
@[instance_reducible]
def ofAddCommGroup (G : Type*) [AddCommGroup G] : BCHAlgebra G where
  bchMul x y := x - y
  bchMul_self := sub_self
  bchMul_antisymm hxy _ := sub_eq_zero.mp hxy
  bchMul_left_comm := sub_right_comm

/-- Definitional zero in `BCHAlgebra.ofAddCommGroup G` agrees with `0 : G`. -/
@[simp]
theorem ofAddCommGroup_zero (G : Type*) [AddCommGroup G] :
    @Zero.zero G (ofAddCommGroup G).toZero = 0 := by rfl

/-- Evaluation of `bchMul` in `BCHAlgebra.ofAddCommGroup G`. -/
@[simp]
theorem ofAddCommGroup_bchMul (G : Type*) [AddCommGroup G] (x y : G) :
    @bchMul G (ofAddCommGroup G) x y = x - y := by rfl

end Constructions

/-! ### Subclasses `IsBCK` and `IsBCI` and Equivalence with `BCKAlgebra` -/

section BCKBridge

/-- A BCH-algebra `(X, *, 0)` satisfies the BCK positivity condition (`IsBCK`) if `0 * x = 0` for
all `x : X`. Alone this is strictly weaker than being a BCK-algebra (see `FourElemProperBCH`);
together with `IsBCI` it characterizes `BCKAlgebra` via `equivBCKAlgebra`. -/
def IsBCK (X : Type*) [BCHAlgebra X] : Prop :=
  ∀ x : X, bchMul 0 x = 0

/-- Definitional equality for `BCHAlgebra.IsBCK`. -/
theorem isBCK_def (X : Type*) [BCHAlgebra X] : IsBCK X = (∀ x : X, bchMul 0 x = 0) := by rfl

/-- Unfolding lemma for `BCHAlgebra.IsBCK`. -/
theorem isBCK_iff (X : Type*) [BCHAlgebra X] : IsBCK X ↔ ∀ x : X, bchMul 0 x = 0 := by rfl

/-- A BCH-algebra `(X, *, 0)` satisfies the BCI identity (`IsBCI`) if
`((x * y) * (x * z)) * (z * y) = 0` for all `x, y, z : X`. -/
def IsBCI (X : Type*) [BCHAlgebra X] : Prop :=
  ∀ x y z : X, bchMul (bchMul (bchMul x y) (bchMul x z)) (bchMul z y) = 0

/-- Definitional equality for `BCHAlgebra.IsBCI`. -/
theorem isBCI_def (X : Type*) [BCHAlgebra X] :
    IsBCI X = ∀ x y z : X, bchMul (bchMul (bchMul x y) (bchMul x z)) (bchMul z y) = 0 := by rfl

/-- Unfolding lemma for `BCHAlgebra.IsBCI`. -/
theorem isBCI_iff (X : Type*) [BCHAlgebra X] :
    IsBCI X ↔ ∀ x y z : X, bchMul (bchMul (bchMul x y) (bchMul x z)) (bchMul z y) = 0 := by rfl

/-- Convert a BCH-algebra satisfying `IsBCI` and `IsBCK` to an implicational `BCKAlgebra` via
`1 := 0`, `x ≤ y ↔ y * x = 0`, and `x → y := y * x`. -/
@[instance_reducible]
def toBCKAlgebraOfIsBCIOfIsBCK (X : Type*) [A : BCHAlgebra X]
    (hBCI : IsBCI X) (hBCK : IsBCK X) : BCKAlgebra X where
  toOne := ⟨@Zero.zero X A.toZero⟩
  toLE := ⟨fun x y ↦ bchMul y x = 0⟩
  bckImp x y := bchMul y x
  bckImp_trans x y z := hBCI z x y
  one_bckImp x := bchMul_zero x
  bckImp_one x := hBCK x
  bckImp_antisymm hxy hyx := bchMul_antisymm hyx hxy
  le_iff_bckImp_eq_one _ _ := Iff.rfl

/-- Top element of `toBCKAlgebraOfIsBCIOfIsBCK` agrees with `0 : X`. -/
@[simp]
theorem toBCKAlgebraOfIsBCIOfIsBCK_one (X : Type*) [A : BCHAlgebra X]
    (hBCI : IsBCI X) (hBCK : IsBCK X) :
    @One.one X (toBCKAlgebraOfIsBCIOfIsBCK X hBCI hBCK).toOne = 0 := by rfl

/-- Implication in `toBCKAlgebraOfIsBCIOfIsBCK` reverses the arguments of `bchMul`. -/
@[simp]
theorem toBCKAlgebraOfIsBCIOfIsBCK_bckImp (X : Type*) [A : BCHAlgebra X]
    (hBCI : IsBCI X) (hBCK : IsBCK X) (x y : X) :
    @BCKAlgebra.bckImp X (toBCKAlgebraOfIsBCIOfIsBCK X hBCI hBCK) x y = bchMul y x := by rfl

end BCKBridge

end BCHAlgebra

namespace BCKAlgebra

/-- Every implicational `BCKAlgebra` `(X, →, 1)` induces a `BCHAlgebra` `(X, *, 0)` via
`0 := 1` and `x * y := y → x`. -/
@[instance_reducible]
def toBCHAlgebra (X : Type*) [A : BCKAlgebra X] : BCHAlgebra X where
  toZero := ⟨@One.one X A.toOne⟩
  bchMul x y := bckImp y x
  bchMul_self x := bckImp_self x
  bchMul_antisymm hxy hyx := bckImp_antisymm hyx hxy
  bchMul_left_comm x y z := bckImp_left_comm z y x

/-- Zero in `BCKAlgebra.toBCHAlgebra` agrees with `1 : X`. -/
@[simp]
theorem toBCHAlgebra_zero (X : Type*) [BCKAlgebra X] :
    @Zero.zero X (toBCHAlgebra X).toZero = 1 := by rfl

/-- Multiplication in `BCKAlgebra.toBCHAlgebra` reverses the arguments of `bckImp`. -/
@[simp]
theorem toBCHAlgebra_bchMul (X : Type*) [BCKAlgebra X] (x y : X) :
    @BCHAlgebra.bchMul X (toBCHAlgebra X) x y = bckImp y x := by rfl

/-- The BCH-algebra induced by any `BCKAlgebra` satisfies `BCHAlgebra.IsBCK`. -/
theorem isBCK_toBCHAlgebra (X : Type*) [BCKAlgebra X] :
    @BCHAlgebra.IsBCK X (toBCHAlgebra X) :=
  fun x ↦ bckImp_one x

/-- The BCH-algebra induced by any `BCKAlgebra` satisfies `BCHAlgebra.IsBCI`. -/
theorem isBCI_toBCHAlgebra (X : Type*) [BCKAlgebra X] :
    @BCHAlgebra.IsBCI X (toBCHAlgebra X) := by
  intro x y z
  exact bckImp_trans y z x

end BCKAlgebra

namespace BCHAlgebra

/-- Bundled equivalence between `BCKAlgebra` structures on `X` and `BCHAlgebra` structures on
`X` satisfying both `IsBCI` and `IsBCK`. -/
def equivBCKAlgebra (X : Type*) :
    BCKAlgebra X ≃ { A : BCHAlgebra X // @IsBCI X A ∧ @IsBCK X A } where
  toFun A := ⟨@BCKAlgebra.toBCHAlgebra X A,
    ⟨@BCKAlgebra.isBCI_toBCHAlgebra X A, @BCKAlgebra.isBCK_toBCHAlgebra X A⟩⟩
  invFun A := @toBCKAlgebraOfIsBCIOfIsBCK X A.val A.property.1 A.property.2
  left_inv _ := BCKAlgebra.ext rfl (fun _ _ ↦ rfl)
  right_inv _ := Subtype.ext (BCHAlgebra.ext rfl (fun _ _ ↦ rfl))

/-- Forward evaluation of `BCHAlgebra.equivBCKAlgebra`. -/
@[simp]
theorem equivBCKAlgebra_apply (X : Type*) (A : BCKAlgebra X) :
    (equivBCKAlgebra X A).val = @BCKAlgebra.toBCHAlgebra X A := by rfl

/-- Inverse evaluation of `BCHAlgebra.equivBCKAlgebra`. -/
@[simp]
theorem equivBCKAlgebra_symm_apply (X : Type*)
    (A : { A : BCHAlgebra X // @IsBCI X A ∧ @IsBCK X A }) :
    (equivBCKAlgebra X).symm A =
        @toBCKAlgebraOfIsBCIOfIsBCK X A.val A.property.1 A.property.2 := by rfl

/-! ### Proper Four-Element BCH-Algebra Witness -/

section ProperWitness

/-- An explicit four-element proper BCH-algebra (`{zero, a, b, c}`) satisfying `BCHAlgebra.IsBCK`
(`0 * x = 0`) while violating `BCHAlgebra.IsBCI`, separating BCH-algebras from BCI-algebras and
BCK-algebras. -/
inductive FourElemProperBCH : Type
  /-- Zero element `0`. -/ | zero : FourElemProperBCH
  /-- First nonzero element `a`. -/ | a : FourElemProperBCH
  /-- Second nonzero element `b`. -/ | b : FourElemProperBCH
  /-- Third nonzero element `c`. -/ | c : FourElemProperBCH
  deriving DecidableEq, Repr

namespace FourElemProperBCH

/-- Finite enumeration of `FourElemProperBCH`. -/
instance instFintype : Fintype FourElemProperBCH where
  elems := {.zero, .a, .b, .c}
  complete x := by cases x <;> simp

/-- `FourElemProperBCH` is nontrivial (`0 ≠ a`). -/
instance instNontrivial : Nontrivial FourElemProperBCH := ⟨⟨.zero, .a, by decide⟩⟩

/-- Canonical zero element `.zero`. -/
instance instZero : Zero FourElemProperBCH := ⟨.zero⟩

/-- Definitional value of `0 : FourElemProperBCH`. -/
@[simp]
theorem zero_eq : (0 : FourElemProperBCH) = .zero := rfl

/-- Cayley table of the four-element proper BCH-algebra. -/
@[expose]
def mulTable : FourElemProperBCH → FourElemProperBCH → FourElemProperBCH
  | .zero, _ => .zero
  | .a, .zero => .a
  | .a, _ => .zero
  | .b, .zero => .b
  | .b, .a => .a
  | .b, .b => .zero
  | .b, .c => .a
  | .c, .zero => .c
  | .c, .a => .c
  | .c, .b => .zero
  | .c, .c => .zero

/-- Canonical BCH-algebra structure on `FourElemProperBCH`. -/
instance instBCHAlgebra : BCHAlgebra FourElemProperBCH where
  bchMul := mulTable
  bchMul_self x := by cases x <;> rfl
  bchMul_antisymm {x y} := by cases x <;> cases y <;> decide
  bchMul_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- Evaluation of `BCHAlgebra.bchMul` on `FourElemProperBCH`. -/
@[simp]
theorem bchMul_eq (x y : FourElemProperBCH) :
    BCHAlgebra.bchMul x y = mulTable x y := rfl

/-- `FourElemProperBCH` satisfies `0 * x = 0` (`BCHAlgebra.IsBCK`). -/
theorem isBCK : BCHAlgebra.IsBCK FourElemProperBCH := by
  intro x
  cases x <;> rfl

/-- Explicit failure of the BCI identity at `(c, a, b)`:
`((c * a) * (c * b)) * (b * a) = c ≠ 0`. -/
theorem not_isBCI : ¬ BCHAlgebra.IsBCI FourElemProperBCH := by
  intro h
  have hc := h .c .a .b
  simp only [bchMul_eq, mulTable, zero_eq] at hc
  cases hc

end FourElemProperBCH

end ProperWitness

end BCHAlgebra

/-! ### First-Order Language `FirstOrder.Language.bch` and Quasivariety Semantics -/

namespace FirstOrder

/-- Function symbols of the type-`(2, 0)` language of BCH-algebras: binary operation `mul` and
constant `zero`. -/
inductive BchFunc : ℕ → Type
  /-- Binary operation symbol of arity `2`. -/ | mul : BchFunc 2
  /-- Constant symbol `0` of arity `0`. -/ | zero : BchFunc 0
  deriving DecidableEq

/-- The algebraic first-order language `FirstOrder.Language.bch` of signature `(2, 0)` with one
binary operation and one constant, and no relation symbols. -/
@[expose]
def Language.bch : Language.{0, 0} :=
  { Functions := BchFunc
    Relations := fun _ ↦ Empty }
  deriving Language.IsAlgebraic

namespace Language

/-- The constant function symbol `0` in `Language.bch.Functions 0`. -/
abbrev bchZeroFunc : Language.bch.Functions 0 := BchFunc.zero

/-- The binary function symbol `*` in `Language.bch.Functions 2`. -/
abbrev bchMulFunc : Language.bch.Functions 2 := BchFunc.mul

/-- The constant term `0` in `Language.bch.Term α`. -/
@[expose]
def bchTermZero {α : Type*} : Language.bch.Term α :=
  Constants.term bchZeroFunc

/-- Definitional equality for `bchTermZero`. -/
theorem bchTermZero_def {α : Type*} :
    (bchTermZero : Language.bch.Term α) = Constants.term bchZeroFunc := rfl

/-- Binary term application `t₁ * t₂` in `Language.bch.Term α`. -/
@[expose]
def bchTermMul {α : Type*} (t₁ t₂ : Language.bch.Term α) : Language.bch.Term α :=
  bchMulFunc.apply₂ t₁ t₂

/-- Definitional equality for `bchTermMul`. -/
theorem bchTermMul_def {α : Type*} (t₁ t₂ : Language.bch.Term α) :
    bchTermMul t₁ t₂ = bchMulFunc.apply₂ t₁ t₂ := rfl

/-- Realization of `bchTermZero` in any `Language.bch.Structure M`. -/
@[simp]
theorem realize_bchTermZero {α : Type*} {M : Type*} [Language.bch.Structure M] (v : α → M) :
    (bchTermZero : Language.bch.Term α).realize v =
      Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 := by
  simp only [bchTermZero, Constants.term, Term.realize_func]
  congr 1
  exact Subsingleton.elim _ _

/-- Realization of `bchTermMul t₁ t₂` in any `Language.bch.Structure M`. -/
@[simp]
theorem realize_bchTermMul {α : Type*} {M : Type*} [Language.bch.Structure M]
    (v : α → M) (t₁ t₂ : Language.bch.Term α) :
    (bchTermMul t₁ t₂).realize v =
      Structure.funMap (L := Language.bch) bchMulFunc ![t₁.realize v, t₂.realize v] := by
  simp only [bchTermMul, Functions.apply₂, Term.realize_func]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Left-hand side of standard BCH axiom `(B1)`: `x₀ * x₀`. -/
@[expose]
def bchB1LHS : Language.bch.Term (Fin 1) :=
  bchTermMul (Term.var 0) (Term.var 0)

/-- Right-hand side of standard BCH axiom `(B1)`: `0`. -/
@[expose]
def bchB1RHS : Language.bch.Term (Fin 1) :=
  bchTermZero

/-- Finitary equation `(B1)`: `x₀ * x₀ ≈ 0`. -/
@[expose]
def bchB1Eq : Language.bch.FinEquation :=
  ⟨1, bchB1LHS, bchB1RHS⟩

/-- Left-hand side of standard BCH axiom `(B3)`: `(x₀ * x₁) * x₂`. -/
@[expose]
def bchB3LHS : Language.bch.Term (Fin 3) :=
  bchTermMul (bchTermMul (Term.var 0) (Term.var 1)) (Term.var 2)

/-- Right-hand side of standard BCH axiom `(B3)`: `(x₀ * x₂) * x₁`. -/
@[expose]
def bchB3RHS : Language.bch.Term (Fin 3) :=
  bchTermMul (bchTermMul (Term.var 0) (Term.var 2)) (Term.var 1)

/-- Finitary equation `(B3)`: `(x₀ * x₁) * x₂ ≈ (x₀ * x₂) * x₁`. -/
@[expose]
def bchB3Eq : Language.bch.FinEquation :=
  ⟨3, bchB3LHS, bchB3RHS⟩

/-- Standard antisymmetry quasi-identity `(B2)`: `x₀ * x₁ ≈ 0 ∧ x₁ * x₀ ≈ 0 → x₀ ≈ x₁`. -/
@[expose]
def bchB2Quasi : Language.bch.QuasiIdentity :=
  ⟨2,
    [(bchTermMul (Term.var 0) (Term.var 1), bchTermZero),
     (bchTermMul (Term.var 1) (Term.var 0), bchTermZero)],
    Term.var 0, Term.var 1⟩

/-- Characterization of `bchB2Quasi.Holds M` in terms of `bchMulFunc` and `bchZeroFunc`. -/
theorem bchB2Quasi_holds_iff (M : Type*) [Language.bch.Structure M] :
    bchB2Quasi.Holds M ↔
      ∀ x y : M,
        Structure.funMap (L := Language.bch) bchMulFunc ![x, y] =
          Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 →
        Structure.funMap (L := Language.bch) bchMulFunc ![y, x] =
          Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 →
        x = y := by
  rw [QuasiIdentity.holds_iff]
  dsimp only [bchB2Quasi]
  constructor
  · intro h x y hxy hyx
    refine h ![x, y] fun p hp ↦ ?_
    rcases List.mem_cons.mp hp with rfl | hp2
    · simpa using hxy
    · rcases List.mem_singleton.mp hp2 with rfl
      simpa using hyx
  · intro h v hv
    have h01 : Structure.funMap (L := Language.bch) bchMulFunc ![v 0, v 1] =
        Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 := by
      simpa using hv (bchTermMul (Term.var 0) (Term.var 1), bchTermZero) List.mem_cons_self
    have h10 : Structure.funMap (L := Language.bch) bchMulFunc ![v 1, v 0] =
        Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 := by
      simpa using hv (bchTermMul (Term.var 1) (Term.var 0), bchTermZero)
        (List.mem_cons_of_mem _ List.mem_cons_self)
    exact h (v 0) (v 1) h01 h10

/-- Enumeration of the three standard BCH axioms `(B1)`, `(B2)`, `(B3)` as quasi-identities. -/
inductive BchStandardAxiom : Type
  /-- Self-annihilation `x * x = 0` (`B1`). -/ | b1
  /-- Antisymmetry `x * y = 0 ∧ y * x = 0 → x = y` (`B2`). -/ | b2
  /-- Right commutativity `(x * y) * z = (x * z) * y` (`B3`). -/ | b3
  deriving DecidableEq

/-- Quasi-identity associated to each `BchStandardAxiom`. -/
@[expose]
def BchStandardAxiom.toQuasiIdentity : BchStandardAxiom → Language.bch.QuasiIdentity
  | .b1 => QuasiIdentity.ofEquation 1 bchB1LHS bchB1RHS
  | .b2 => bchB2Quasi
  | .b3 => QuasiIdentity.ofEquation 3 bchB3LHS bchB3RHS

/-- The quasivariety `bchQuasivariety` of all BCH-algebras over `Language.bch`, axiomatized by
`{B1, B2, B3}`. -/
@[expose]
def bchQuasivariety : Language.bch.Quasivariety :=
  ⟨Set.range BchStandardAxiom.toQuasiIdentity⟩

/-- Definitional equality for `bchQuasivariety`. -/
theorem bchQuasivariety_def :
    bchQuasivariety = ⟨Set.range BchStandardAxiom.toQuasiIdentity⟩ := rfl

end Language

end FirstOrder

namespace BCHAlgebra

open FirstOrder FirstOrder.Language

/-- Canonical `Language.bch.Structure` induced by a `BCHAlgebra X`. -/
@[instance_reducible, expose]
def toBchStructure (X : Type w) [A : BCHAlgebra X] : Language.bch.Structure X where
  funMap
    | .mul, args => bchMul (args 0) (args 1)
    | .zero, _ => 0
  RelMap r _ := Empty.elim r

/-- Evaluation of the constant symbol `0` in `BCHAlgebra.toBchStructure X`. -/
@[simp]
theorem toBchStructure_zero (X : Type w) [BCHAlgebra X] (args : Fin 0 → X) :
    @Structure.funMap Language.bch X (toBchStructure X) 0 bchZeroFunc args = 0 := rfl

/-- Evaluation of the binary operation `*` in `BCHAlgebra.toBchStructure X`. -/
@[simp]
theorem toBchStructure_mul (X : Type w) [BCHAlgebra X] (args : Fin 2 → X) :
    @Structure.funMap Language.bch X (toBchStructure X) 2 bchMulFunc args =
      bchMul (args 0) (args 1) := rfl

/-- Every `BCHAlgebra X` models `Language.bchQuasivariety` via `toBchStructure X`. -/
theorem models_bchQuasivariety (X : Type w) [BCHAlgebra X] :
    @Quasivariety.Models Language.bch bchQuasivariety X (toBchStructure X) := by
  let _ : Language.bch.Structure X := toBchStructure X
  intro q hq
  rcases hq with ⟨ax, rfl⟩
  cases ax
  · rw [BchStandardAxiom.toQuasiIdentity, QuasiIdentity.ofEquation_holds_iff,
      satisfiesEquation_iff]
    intro v
    simp [bchB1LHS, bchB1RHS]
  · rw [BchStandardAxiom.toQuasiIdentity, bchB2Quasi_holds_iff]
    intro x y hxy hyx
    exact bchMul_antisymm hxy hyx
  · rw [BchStandardAxiom.toQuasiIdentity, QuasiIdentity.ofEquation_holds_iff,
      satisfiesEquation_iff]
    intro v
    simpa [bchB3LHS, bchB3RHS] using bchMul_left_comm (v 0) (v 1) (v 2)

/-- Extract a `BCHAlgebra M` from any `Language.bch.Structure M` modeling `bchQuasivariety`. -/
@[instance_reducible]
def ofBchQuasivariety (M : Type w) [S : Language.bch.Structure M]
    (hM : bchQuasivariety.Models M) : BCHAlgebra M :=
  { toZero := ⟨Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0⟩
    bchMul := fun x y ↦ Structure.funMap (L := Language.bch) bchMulFunc ![x, y]
    bchMul_self := fun x ↦ by
      change Structure.funMap (L := Language.bch) bchMulFunc ![x, x] =
        Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0
      have h := hM BchStandardAxiom.b1.toQuasiIdentity ⟨.b1, rfl⟩
      rw [BchStandardAxiom.toQuasiIdentity, QuasiIdentity.ofEquation_holds_iff,
        satisfiesEquation_iff] at h
      simpa [bchB1LHS, bchB1RHS] using h (fun _ ↦ x)
    bchMul_antisymm := fun {x y} hxy hyx ↦ by
      have h := hM BchStandardAxiom.b2.toQuasiIdentity ⟨.b2, rfl⟩
      rw [BchStandardAxiom.toQuasiIdentity, bchB2Quasi_holds_iff] at h
      exact h x y hxy hyx
    bchMul_left_comm := fun x y z ↦ by
      have h := hM BchStandardAxiom.b3.toQuasiIdentity ⟨.b3, rfl⟩
      rw [BchStandardAxiom.toQuasiIdentity, QuasiIdentity.ofEquation_holds_iff,
        satisfiesEquation_iff] at h
      simpa [bchB3LHS, bchB3RHS] using h ![x, y, z] }

/-- Definitional zero in `ofBchQuasivariety M hM`. -/
@[simp]
theorem ofBchQuasivariety_zero (M : Type w) [Language.bch.Structure M]
    (hM : bchQuasivariety.Models M) :
    @Zero.zero M (ofBchQuasivariety M hM).toZero =
      Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 := by rfl

/-- Definitional binary operation in `ofBchQuasivariety M hM`. -/
@[simp]
theorem ofBchQuasivariety_bchMul (M : Type w) [Language.bch.Structure M]
    (hM : bchQuasivariety.Models M) (x y : M) :
    @bchMul M (ofBchQuasivariety M hM) x y =
      Structure.funMap (L := Language.bch) bchMulFunc ![x, y] := by rfl

/-- Bijection between `BCHAlgebra` structures on `X` and `Language.bch.Structure` instances on
`X` modeling `Language.bchQuasivariety`. -/
def equivBchQuasivariety (X : Type w) :
    BCHAlgebra X ≃
      { S : Language.bch.Structure X // @Quasivariety.Models Language.bch bchQuasivariety X S }
    where
  toFun A := ⟨@toBchStructure X A, @models_bchQuasivariety X A⟩
  invFun S := @ofBchQuasivariety X S.val S.property
  left_inv _ := BCHAlgebra.ext rfl (fun _ _ ↦ rfl)
  right_inv S := Subtype.ext <| by
    let _ : Language.bch.Structure X := S.val
    apply Language.Structure.ext
    · funext _ f x
      cases f with
      | mul =>
        change Structure.funMap (L := Language.bch) bchMulFunc ![x 0, x 1] =
          Structure.funMap (L := Language.bch) bchMulFunc x
        congr 1
        funext i
        fin_cases i <;> rfl
      | zero =>
        change Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 =
          Structure.funMap (L := Language.bch) bchZeroFunc x
        congr 1
        exact Subsingleton.elim _ _
    · funext _ r
      exact Empty.elim r

/-- Forward action of `BCHAlgebra.equivBchQuasivariety`. -/
@[simp]
theorem equivBchQuasivariety_apply (X : Type w) (A : BCHAlgebra X) :
    (equivBchQuasivariety X A).val = @toBchStructure X A := by rfl

/-- Inverse action of `BCHAlgebra.equivBchQuasivariety`. -/
@[simp]
theorem equivBchQuasivariety_symm_apply (X : Type w)
    (S :
      { S : Language.bch.Structure X // @Quasivariety.Models Language.bch bchQuasivariety X S }) :
    (equivBchQuasivariety X).symm S = @ofBchQuasivariety X S.val S.property := by rfl

end BCHAlgebra

end
