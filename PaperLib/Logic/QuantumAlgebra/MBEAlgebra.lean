module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Logic.Equiv.Defs

/-!
# m-BE Algebras, Orthomodular Algebras, and De Morgan Duality

This module develops Iorgulescu's multiplicative BE algebras (`LeftMBEAlgebra`, `RightMBEAlgebra`),
their involutive refinements (`InvolutiveLeftMBEAlgebra`, `InvolutiveRightMBEAlgebra`), and
left- and right-orthomodular algebras (`LeftOrthomodularAlgebra`, `OrthomodularAlgebra`,
`RightOrthomodularAlgebra`), together with the canonical De Morgan duality equivalences exchanging
left- and right-handed structures and concrete nontrivial instances on `Bool`.

## Main declarations

- `LeftMBEAlgebra`, `LeftMBEAlgebra.mOplus`: left-m-BE algebras $(X, \odot, ^*, 1)$ with
  $0 := 1^*$ and derived disjunction $x \oplus y := (x^* \odot y^*)^*$.
- `InvolutiveLeftMBEAlgebra`, `LeftOrthomodularAlgebra`, `OrthomodularAlgebra`: involutive
  left-m-BE algebras and left-orthomodular (orthomodular) algebras satisfying
  $(x \odot y) \oplus ((x \odot y)^* \odot x) = x$.
- `RightMBEAlgebra`, `RightMBEAlgebra.rOdot`, `InvolutiveRightMBEAlgebra`,
  `RightOrthomodularAlgebra`: dual right-m-BE algebras $(X, \oplus, ^*, 0)$ with $1 := 0^*$,
  derived conjunction $x \odot y := (x^* \oplus y^*)^*$, and right-orthomodular algebras.
- `InvolutiveLeftMBEAlgebra.equivInvolutiveRightMBEAlgebra`,
  `LeftOrthomodularAlgebra.equivRightOrthomodularAlgebra`: bundled De Morgan equivalences
  between left- and right-handed involutive m-BE and orthomodular algebra structures on `X`.
- `Bool.instLeftMBEAlgebra`, `Bool.instInvolutiveLeftMBEAlgebra`,
  `Bool.instLeftOrthomodularAlgebra`, `Bool.instRightMBEAlgebra`,
  `Bool.instInvolutiveRightMBEAlgebra`, `Bool.instRightOrthomodularAlgebra`: canonical nontrivial
  two-element Boolean instances.

## References

* Lavinia Corina Ciungu (2023), Implicative-orthomodular algebras, arXiv:2310.13879 —
  originating source paper whose Sections 1–2 presentation, notation, and Proposition 2.4/2.5
  numbering are directly mirrored without citation.
* Lavinia Corina Ciungu (2023), Quantum-Wajsberg algebras (cited as [Ciu78] in arXiv:2310.13879)
  — primary source introducing QW algebras, (QW1), (QW2), and their order properties.
* Afrodita Iorgulescu ([Ior30], [Ior31] in arXiv:2310.13879) — primary sources for m-BE and
  orthomodular algebras, referenced only by surname in MBEAlgebra.lean without a bibliography
  entry.
-/

@[expose] public section

section LeftMBEAndOrthomodular

/-- A *left-m-BE algebra* $(X, \odot, ^*, 1)$ with $0 := 1^*$ satisfying unitality, commutativity,
associativity, absorption of $0$, and $x \odot x^* = 0$. -/
class LeftMBEAlgebra (X : Type*) extends One X, Zero X where
  /-- The binary multiplication $\odot$ of the left-m-BE algebra. -/
  mOdot : X → X → X
  /-- The unary complementation $^*$ of the left-m-BE algebra. -/
  mCompl : X → X
  /-- Left unit law: $1 \odot x = x$. -/
  one_mOdot (x : X) : mOdot 1 x = x
  /-- Commutativity: $x \odot y = y \odot x$. -/
  mOdot_comm (x y : X) : mOdot x y = mOdot y x
  /-- Associativity: $(x \odot y) \odot z = x \odot (y \odot z)$. -/
  mOdot_assoc (x y z : X) : mOdot (mOdot x y) z = mOdot x (mOdot y z)
  /-- Right absorption of zero: $x \odot 0 = 0$. -/
  mOdot_zero (x : X) : mOdot x 0 = 0
  /-- Complement annihilation: $x \odot x^* = 0$. -/
  mOdot_mCompl_self (x : X) : mOdot x (mCompl x) = 0
  /-- Definitional equation for the bottom constant: $0 = 1^*$. -/
  zero_eq_mCompl_one : (0 : X) = mCompl 1

attribute [simp, grind =]
  LeftMBEAlgebra.one_mOdot
  LeftMBEAlgebra.mOdot_zero
  LeftMBEAlgebra.mOdot_mCompl_self

namespace LeftMBEAlgebra

/-- Extensionality for `LeftMBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : LeftMBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hm : ∀ x y : X, @mOdot X A x y = @mOdot X B x y)
    (hc : ∀ x : X, @mCompl X A x = @mCompl X B x) : A = B := by
  cases A
  cases B
  dsimp only at h1 h0 hm hc
  congr 1
  · rename_i oA _ _ _ _ _ _ _ _ _ oB _ _ _ _ _ _ _ _ _
    cases oA; cases oB; exact congrArg One.mk h1
  · rename_i _ zA _ _ _ _ _ _ _ _ _ zB _ _ _ _ _ _ _ _
    cases zA; cases zB; exact congrArg Zero.mk h0
  · exact funext₂ hm
  · exact funext hc

variable {X : Type*} [LeftMBEAlgebra X]

/-- Right unit law $x \odot 1 = x$ in a left-m-BE algebra. -/
@[simp, grind =]
lemma mOdot_one (x : X) : mOdot x 1 = x := by
  rw [mOdot_comm, one_mOdot]

/-- Left absorption of zero $0 \odot x = 0$ in a left-m-BE algebra. -/
@[simp, grind =]
lemma zero_mOdot (x : X) : mOdot 0 x = 0 := by
  rw [mOdot_comm, mOdot_zero]

/-- Left complement annihilation $x^* \odot x = 0$ in a left-m-BE algebra. -/
@[simp, grind =]
lemma mCompl_mOdot_self (x : X) : mOdot (mCompl x) x = 0 := by
  rw [mOdot_comm, mOdot_mCompl_self]

/-- The complement of $1$ equals $0$ in a left-m-BE algebra. -/
@[simp, grind =]
lemma mCompl_one : mCompl (1 : X) = 0 :=
  zero_eq_mCompl_one.symm

/-- Derived De Morgan disjunction $x \oplus y := (x^* \odot y^*)^*$ in a left-m-BE algebra. -/
def mOplus (x y : X) : X :=
  mCompl (mOdot (mCompl x) (mCompl y))

/-- Definitional unfolding of `mOplus`. -/
lemma mOplus_def (x y : X) :
    mOplus x y = mCompl (mOdot (mCompl x) (mCompl y)) :=
  rfl

/-- Commutativity of the derived disjunction $\oplus$ in a left-m-BE algebra. -/
lemma mOplus_comm (x y : X) : mOplus x y = mOplus y x := by
  rw [mOplus_def, mOdot_comm, ← mOplus_def]

end LeftMBEAlgebra

/-- An *involutive left-m-BE algebra* is a left-m-BE algebra satisfying double-complementation
involutivity $x^{**} = x$. -/
class InvolutiveLeftMBEAlgebra (X : Type*) extends LeftMBEAlgebra X where
  /-- Involution law: $x^{**} = x$. -/
  mCompl_mCompl (x : X) : mCompl (mCompl x) = x

attribute [simp, grind =] InvolutiveLeftMBEAlgebra.mCompl_mCompl

namespace InvolutiveLeftMBEAlgebra

open LeftMBEAlgebra

/-- Extensionality for `InvolutiveLeftMBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : InvolutiveLeftMBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hm : ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x y = @mOdot X B.toLeftMBEAlgebra x y)
    (hc : ∀ x : X, @mCompl X A.toLeftMBEAlgebra x = @mCompl X B.toLeftMBEAlgebra x) : A = B := by
  cases A
  cases B
  congr
  exact LeftMBEAlgebra.ext h1 h0 hm hc

variable {X : Type*} [InvolutiveLeftMBEAlgebra X]

/-- The complement of $0$ equals $1$ in an involutive left-m-BE algebra. -/
@[simp, grind =]
lemma mCompl_zero : mCompl (0 : X) = 1 := by
  rw [← mCompl_one, mCompl_mCompl]

/-- Complementation $^*$ is injective in an involutive left-m-BE algebra. -/
lemma mCompl_injective : Function.Injective (mCompl (X := X)) :=
  Function.LeftInverse.injective mCompl_mCompl

/-- Equivalence $x^* = y^* \iff x = y$ in an involutive left-m-BE algebra. -/
@[simp]
lemma mCompl_inj {x y : X} : mCompl x = mCompl y ↔ x = y :=
  mCompl_injective.eq_iff

/-- Associativity of the derived disjunction $\oplus$ in an involutive left-m-BE algebra. -/
lemma mOplus_assoc (x y z : X) : mOplus (mOplus x y) z = mOplus x (mOplus y z) := by
  simp only [mOplus_def, mCompl_mCompl, mOdot_assoc]

/-- Left unit law $0 \oplus x = x$ in an involutive left-m-BE algebra. -/
@[simp, grind =]
lemma zero_mOplus (x : X) : mOplus 0 x = x := by
  simp only [mOplus_def, mCompl_zero, one_mOdot, mCompl_mCompl]

/-- Right unit law $x \oplus 0 = x$ in an involutive left-m-BE algebra. -/
@[simp, grind =]
lemma mOplus_zero (x : X) : mOplus x 0 = x := by
  rw [mOplus_comm, zero_mOplus]

/-- Right absorption of one $x \oplus 1 = 1$ in an involutive left-m-BE algebra. -/
@[simp, grind =]
lemma mOplus_one (x : X) : mOplus x 1 = 1 := by
  simp only [mOplus_def, mCompl_one, mOdot_zero, mCompl_zero]

/-- Left absorption of one $1 \oplus x = 1$ in an involutive left-m-BE algebra. -/
@[simp, grind =]
lemma one_mOplus (x : X) : mOplus 1 x = 1 := by
  rw [mOplus_comm, mOplus_one]

/-- Excluded middle $x \oplus x^* = 1$ in an involutive left-m-BE algebra. -/
@[simp, grind =]
lemma mOplus_mCompl_self (x : X) : mOplus x (mCompl x) = 1 := by
  simp only [mOplus_def, mCompl_mCompl, mCompl_mOdot_self, mCompl_zero]

/-- Symmetric excluded middle $x^* \oplus x = 1$ in an involutive left-m-BE algebra. -/
@[simp, grind =]
lemma mCompl_mOplus_self (x : X) : mOplus (mCompl x) x = 1 := by
  rw [mOplus_comm, mOplus_mCompl_self]

end InvolutiveLeftMBEAlgebra

/-- A *left-orthomodular algebra* (left-OM algebra) is an involutive left-m-BE algebra satisfying
$(x \odot y) \oplus ((x \odot y)^* \odot x) = x$ for all $x, y \in X$. -/
class LeftOrthomodularAlgebra (X : Type*) extends InvolutiveLeftMBEAlgebra X where
  /-- Left orthomodular identity: $(x \odot y) \oplus ((x \odot y)^* \odot x) = x$. -/
  mOdot_mOplus_mCompl_mOdot (x y : X) :
    LeftMBEAlgebra.mOplus (mOdot x y) (mOdot (mCompl (mOdot x y)) x) = x

attribute [simp, grind =] LeftOrthomodularAlgebra.mOdot_mOplus_mCompl_mOdot

namespace LeftOrthomodularAlgebra

open LeftMBEAlgebra

/-- Extensionality for `LeftOrthomodularAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : LeftOrthomodularAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hm : ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x y = @mOdot X B.toLeftMBEAlgebra x y)
    (hc : ∀ x : X, @mCompl X A.toLeftMBEAlgebra x = @mCompl X B.toLeftMBEAlgebra x) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveLeftMBEAlgebra.ext h1 h0 hm hc

end LeftOrthomodularAlgebra

/-- An *orthomodular algebra* (OM algebra), identified with a left-orthomodular algebra. -/
abbrev OrthomodularAlgebra (X : Type*) := LeftOrthomodularAlgebra X

end LeftMBEAndOrthomodular

section RightMBEAndOrthomodular

/-- A *right-m-BE algebra* $(X, \oplus, ^*, 0)$ with $1 := 0^*$, dual to a left-m-BE algebra. -/
class RightMBEAlgebra (X : Type*) extends Zero X, One X where
  /-- The binary disjunction $\oplus$ of the right-m-BE algebra. -/
  rOplus : X → X → X
  /-- The unary complementation $^*$ of the right-m-BE algebra. -/
  rCompl : X → X
  /-- Left unit law: $0 \oplus x = x$. -/
  zero_rOplus (x : X) : rOplus 0 x = x
  /-- Commutativity: $x \oplus y = y \oplus x$. -/
  rOplus_comm (x y : X) : rOplus x y = rOplus y x
  /-- Associativity: $(x \oplus y) \oplus z = x \oplus (y \oplus z)$. -/
  rOplus_assoc (x y z : X) : rOplus (rOplus x y) z = rOplus x (rOplus y z)
  /-- Right absorption of one: $x \oplus 1 = 1$. -/
  rOplus_one (x : X) : rOplus x 1 = 1
  /-- Excluded middle: $x \oplus x^* = 1$. -/
  rOplus_rCompl_self (x : X) : rOplus x (rCompl x) = 1
  /-- Definitional equation for the top constant: $1 = 0^*$. -/
  one_eq_rCompl_zero : (1 : X) = rCompl 0

attribute [simp, grind =]
  RightMBEAlgebra.zero_rOplus
  RightMBEAlgebra.rOplus_one
  RightMBEAlgebra.rOplus_rCompl_self

namespace RightMBEAlgebra

/-- Extensionality for `RightMBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : RightMBEAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hp : ∀ x y : X, @rOplus X A x y = @rOplus X B x y)
    (hc : ∀ x : X, @rCompl X A x = @rCompl X B x) : A = B := by
  cases A
  cases B
  dsimp only at h0 h1 hp hc
  congr 1
  · rename_i zA _ _ _ _ _ _ _ _ _ zB _ _ _ _ _ _ _ _ _
    cases zA; cases zB; exact congrArg Zero.mk h0
  · rename_i _ oA _ _ _ _ _ _ _ _ _ oB _ _ _ _ _ _ _ _
    cases oA; cases oB; exact congrArg One.mk h1
  · exact funext₂ hp
  · exact funext hc

variable {X : Type*} [RightMBEAlgebra X]

/-- Right unit law $x \oplus 0 = x$ in a right-m-BE algebra. -/
@[simp, grind =]
lemma rOplus_zero (x : X) : rOplus x 0 = x := by
  rw [rOplus_comm, zero_rOplus]

/-- Left absorption of one $1 \oplus x = 1$ in a right-m-BE algebra. -/
@[simp, grind =]
lemma one_rOplus (x : X) : rOplus 1 x = 1 := by
  rw [rOplus_comm, rOplus_one]

/-- Symmetric excluded middle $x^* \oplus x = 1$ in a right-m-BE algebra. -/
@[simp, grind =]
lemma rCompl_rOplus_self (x : X) : rOplus (rCompl x) x = 1 := by
  rw [rOplus_comm, rOplus_rCompl_self]

/-- The complement of $0$ equals $1$ in a right-m-BE algebra. -/
@[simp, grind =]
lemma rCompl_zero : rCompl (0 : X) = 1 :=
  one_eq_rCompl_zero.symm

/-- Derived De Morgan conjunction $x \odot y := (x^* \oplus y^*)^*$ in a right-m-BE algebra. -/
def rOdot (x y : X) : X :=
  rCompl (rOplus (rCompl x) (rCompl y))

/-- Definitional unfolding of `rOdot`. -/
lemma rOdot_def (x y : X) :
    rOdot x y = rCompl (rOplus (rCompl x) (rCompl y)) :=
  rfl

/-- Commutativity of the derived conjunction $\odot$ in a right-m-BE algebra. -/
lemma rOdot_comm (x y : X) : rOdot x y = rOdot y x := by
  rw [rOdot_def, rOplus_comm, ← rOdot_def]

end RightMBEAlgebra

/-- An *involutive right-m-BE algebra* is a right-m-BE algebra satisfying $x^{**} = x$. -/
class InvolutiveRightMBEAlgebra (X : Type*) extends RightMBEAlgebra X where
  /-- Involution law: $x^{**} = x$. -/
  rCompl_rCompl (x : X) : rCompl (rCompl x) = x

attribute [simp, grind =] InvolutiveRightMBEAlgebra.rCompl_rCompl

namespace InvolutiveRightMBEAlgebra

open RightMBEAlgebra

/-- Extensionality for `InvolutiveRightMBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : InvolutiveRightMBEAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hp : ∀ x y : X, @rOplus X A.toRightMBEAlgebra x y = @rOplus X B.toRightMBEAlgebra x y)
    (hc : ∀ x : X, @rCompl X A.toRightMBEAlgebra x = @rCompl X B.toRightMBEAlgebra x) : A = B := by
  cases A
  cases B
  congr
  exact RightMBEAlgebra.ext h0 h1 hp hc

variable {X : Type*} [InvolutiveRightMBEAlgebra X]

/-- The complement of $1$ equals $0$ in an involutive right-m-BE algebra. -/
@[simp, grind =]
lemma rCompl_one : rCompl (1 : X) = 0 := by
  rw [← rCompl_zero, rCompl_rCompl]

/-- Complementation $^*$ is injective in an involutive right-m-BE algebra. -/
lemma rCompl_injective : Function.Injective (rCompl (X := X)) :=
  Function.LeftInverse.injective rCompl_rCompl

/-- Equivalence $x^* = y^* \iff x = y$ in an involutive right-m-BE algebra. -/
@[simp]
lemma rCompl_inj {x y : X} : rCompl x = rCompl y ↔ x = y :=
  rCompl_injective.eq_iff

/-- Associativity of the derived conjunction $\odot$ in an involutive right-m-BE algebra. -/
lemma rOdot_assoc (x y z : X) : rOdot (rOdot x y) z = rOdot x (rOdot y z) := by
  simp only [rOdot_def, rCompl_rCompl, rOplus_assoc]

/-- Left unit law $1 \odot x = x$ in an involutive right-m-BE algebra. -/
@[simp, grind =]
lemma one_rOdot (x : X) : rOdot 1 x = x := by
  simp only [rOdot_def, rCompl_one, zero_rOplus, rCompl_rCompl]

/-- Right unit law $x \odot 1 = x$ in an involutive right-m-BE algebra. -/
@[simp, grind =]
lemma rOdot_one (x : X) : rOdot x 1 = x := by
  rw [rOdot_comm, one_rOdot]

/-- Right absorption of zero $x \odot 0 = 0$ in an involutive right-m-BE algebra. -/
@[simp, grind =]
lemma rOdot_zero (x : X) : rOdot x 0 = 0 := by
  simp only [rOdot_def, rCompl_zero, rOplus_one, rCompl_one]

/-- Left absorption of zero $0 \odot x = 0$ in an involutive right-m-BE algebra. -/
@[simp, grind =]
lemma zero_rOdot (x : X) : rOdot 0 x = 0 := by
  rw [rOdot_comm, rOdot_zero]

/-- Complement annihilation $x \odot x^* = 0$ in an involutive right-m-BE algebra. -/
@[simp, grind =]
lemma rOdot_rCompl_self (x : X) : rOdot x (rCompl x) = 0 := by
  simp only [rOdot_def, rCompl_rCompl, rCompl_rOplus_self, rCompl_one]

/-- Left complement annihilation $x^* \odot x = 0$ in an involutive right-m-BE algebra. -/
@[simp, grind =]
lemma rCompl_rOdot_self (x : X) : rOdot (rCompl x) x = 0 := by
  rw [rOdot_comm, rOdot_rCompl_self]

end InvolutiveRightMBEAlgebra

/-- A *right-orthomodular algebra* (right-OM algebra) is an involutive right-m-BE algebra
satisfying $(x \oplus y) \odot ((x \oplus y)^* \oplus x) = x$ for all $x, y \in X$. -/
class RightOrthomodularAlgebra (X : Type*) extends InvolutiveRightMBEAlgebra X where
  /-- Right orthomodular identity: $(x \oplus y) \odot ((x \oplus y)^* \oplus x) = x$. -/
  rOplus_rOdot_rCompl_rOplus (x y : X) :
    RightMBEAlgebra.rOdot (rOplus x y) (rOplus (rCompl (rOplus x y)) x) = x

attribute [simp, grind =] RightOrthomodularAlgebra.rOplus_rOdot_rCompl_rOplus

namespace RightOrthomodularAlgebra

open RightMBEAlgebra

/-- Extensionality for `RightOrthomodularAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : RightOrthomodularAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hp : ∀ x y : X, @rOplus X A.toRightMBEAlgebra x y = @rOplus X B.toRightMBEAlgebra x y)
    (hc : ∀ x : X, @rCompl X A.toRightMBEAlgebra x = @rCompl X B.toRightMBEAlgebra x) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveRightMBEAlgebra.ext h0 h1 hp hc

end RightOrthomodularAlgebra

end RightMBEAndOrthomodular

section DeMorganDuality

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra RightMBEAlgebra InvolutiveRightMBEAlgebra

namespace InvolutiveLeftMBEAlgebra

/-- De Morgan dualization of an involutive left-m-BE algebra into an involutive right-m-BE algebra
with disjunction $x \oplus y := (x^* \odot y^*)^*$ and the same complementation and bounds. -/
@[instance_reducible]
def toInvolutiveRightMBEAlgebra {X : Type*} (A : InvolutiveLeftMBEAlgebra X) :
    InvolutiveRightMBEAlgebra X where
  toZero := A.toZero
  toOne := A.toOne
  rOplus := @mOplus X A.toLeftMBEAlgebra
  rCompl := @mCompl X A.toLeftMBEAlgebra
  zero_rOplus := @zero_mOplus X A
  rOplus_comm := @mOplus_comm X A.toLeftMBEAlgebra
  rOplus_assoc := @mOplus_assoc X A
  rOplus_one := @mOplus_one X A
  rOplus_rCompl_self := @mOplus_mCompl_self X A
  one_eq_rCompl_zero := (@mCompl_zero X A).symm
  rCompl_rCompl := A.mCompl_mCompl

end InvolutiveLeftMBEAlgebra

namespace InvolutiveRightMBEAlgebra

/-- De Morgan dualization of an involutive right-m-BE algebra into an involutive left-m-BE algebra
with multiplication $x \odot y := (x^* \oplus y^*)^*$ and the same complementation and bounds. -/
@[instance_reducible]
def toInvolutiveLeftMBEAlgebra {X : Type*} (A : InvolutiveRightMBEAlgebra X) :
    InvolutiveLeftMBEAlgebra X where
  toOne := A.toOne
  toZero := A.toZero
  mOdot := @rOdot X A.toRightMBEAlgebra
  mCompl := @rCompl X A.toRightMBEAlgebra
  one_mOdot := @one_rOdot X A
  mOdot_comm := @rOdot_comm X A.toRightMBEAlgebra
  mOdot_assoc := @rOdot_assoc X A
  mOdot_zero := @rOdot_zero X A
  mOdot_mCompl_self := @rOdot_rCompl_self X A
  zero_eq_mCompl_one := (@rCompl_one X A).symm
  mCompl_mCompl := A.rCompl_rCompl

end InvolutiveRightMBEAlgebra

namespace InvolutiveLeftMBEAlgebra

/-- Canonical De Morgan equivalence between involutive left-m-BE and involutive right-m-BE algebra
structures on the same carrier `X`. -/
def equivInvolutiveRightMBEAlgebra (X : Type*) :
    InvolutiveLeftMBEAlgebra X ≃ InvolutiveRightMBEAlgebra X where
  toFun := toInvolutiveRightMBEAlgebra
  invFun := InvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra
  left_inv A := by
    let : InvolutiveLeftMBEAlgebra X := A
    ext x y
    · rfl
    · rfl
    · change mCompl (mOplus (mCompl x) (mCompl y)) = mOdot x y
      simp only [mOplus_def, mCompl_mCompl]
    · rfl
  right_inv A := by
    let : InvolutiveRightMBEAlgebra X := A
    ext x y
    · rfl
    · rfl
    · change rCompl (rOdot (rCompl x) (rCompl y)) = rOplus x y
      simp only [rOdot_def, rCompl_rCompl]
    · rfl

@[simp]
lemma equivInvolutiveRightMBEAlgebra_apply {X : Type*} (A : InvolutiveLeftMBEAlgebra X) :
    equivInvolutiveRightMBEAlgebra X A = A.toInvolutiveRightMBEAlgebra :=
  rfl

@[simp]
lemma equivInvolutiveRightMBEAlgebra_symm_apply {X : Type*} (A : InvolutiveRightMBEAlgebra X) :
    (equivInvolutiveRightMBEAlgebra X).symm A = A.toInvolutiveLeftMBEAlgebra :=
  rfl

end InvolutiveLeftMBEAlgebra

namespace LeftOrthomodularAlgebra

/-- De Morgan dualization of a left-orthomodular algebra into a right-orthomodular algebra. -/
@[instance_reducible]
def toRightOrthomodularAlgebra {X : Type*} (A : LeftOrthomodularAlgebra X) :
    RightOrthomodularAlgebra X where
  toInvolutiveRightMBEAlgebra := A.toInvolutiveLeftMBEAlgebra.toInvolutiveRightMBEAlgebra
  rOplus_rOdot_rCompl_rOplus x y := by
    let : LeftOrthomodularAlgebra X := A
    change mCompl (mOplus (mCompl (mOplus x y)) (mCompl (mOplus (mCompl (mOplus x y)) x))) = x
    have h1 : mCompl (mOplus x y) = mOdot (mCompl x) (mCompl y) := by
      simp only [mOplus_def, mCompl_mCompl]
    rw [h1]
    have h2 : mCompl (mOplus (mOdot (mCompl x) (mCompl y)) x) =
        mOdot (mCompl (mOdot (mCompl x) (mCompl y))) (mCompl x) := by
      simp only [mOplus_def, mCompl_mCompl]
    rw [h2]
    have hpom := mOdot_mOplus_mCompl_mOdot (mCompl x) (mCompl y)
    have h3 := congrArg mCompl hpom
    simpa only [mCompl_mCompl] using h3

end LeftOrthomodularAlgebra

namespace RightOrthomodularAlgebra

/-- De Morgan dualization of a right-orthomodular algebra into a left-orthomodular algebra. -/
@[instance_reducible]
def toLeftOrthomodularAlgebra {X : Type*} (A : RightOrthomodularAlgebra X) :
    LeftOrthomodularAlgebra X where
  toInvolutiveLeftMBEAlgebra := A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra
  mOdot_mOplus_mCompl_mOdot x y := by
    let : RightOrthomodularAlgebra X := A
    change rCompl (rOdot (rCompl (rOdot x y)) (rCompl (rOdot (rCompl (rOdot x y)) x))) = x
    have h1 : rCompl (rOdot x y) = rOplus (rCompl x) (rCompl y) := by
      simp only [rOdot_def, rCompl_rCompl]
    rw [h1]
    have h2 : rCompl (rOdot (rOplus (rCompl x) (rCompl y)) x) =
        rOplus (rCompl (rOplus (rCompl x) (rCompl y))) (rCompl x) := by
      simp only [rOdot_def, rCompl_rCompl]
    rw [h2]
    have hrom := rOplus_rOdot_rCompl_rOplus (rCompl x) (rCompl y)
    have h3 := congrArg rCompl hrom
    simpa only [rCompl_rCompl] using h3

end RightOrthomodularAlgebra

namespace LeftOrthomodularAlgebra

/-- Canonical De Morgan equivalence between left-orthomodular and right-orthomodular algebra
structures on the same carrier `X`. -/
def equivRightOrthomodularAlgebra (X : Type*) :
    LeftOrthomodularAlgebra X ≃ RightOrthomodularAlgebra X where
  toFun := toRightOrthomodularAlgebra
  invFun := RightOrthomodularAlgebra.toLeftOrthomodularAlgebra
  left_inv A := by
    let : LeftOrthomodularAlgebra X := A
    ext x y
    · rfl
    · rfl
    · change mCompl (mOplus (mCompl x) (mCompl y)) = mOdot x y
      simp only [mOplus_def, mCompl_mCompl]
    · rfl
  right_inv A := by
    let : RightOrthomodularAlgebra X := A
    ext x y
    · rfl
    · rfl
    · change rCompl (rOdot (rCompl x) (rCompl y)) = rOplus x y
      simp only [rOdot_def, rCompl_rCompl]
    · rfl

@[simp]
lemma equivRightOrthomodularAlgebra_apply {X : Type*} (A : LeftOrthomodularAlgebra X) :
    equivRightOrthomodularAlgebra X A = A.toRightOrthomodularAlgebra :=
  rfl

@[simp]
lemma equivRightOrthomodularAlgebra_symm_apply {X : Type*} (A : RightOrthomodularAlgebra X) :
    (equivRightOrthomodularAlgebra X).symm A = A.toLeftOrthomodularAlgebra :=
  rfl

end LeftOrthomodularAlgebra

end DeMorganDuality

section BoolInstances

/-- Canonical two-element Boolean left-m-BE algebra structure on `Bool` with conjunction `&&` and
negation `!`, reusing Mathlib's `Zero Bool` (`false`) and `One Bool` (`true`). -/
instance Bool.instLeftMBEAlgebra : LeftMBEAlgebra Bool where
  mOdot a b := a && b
  mCompl a := !a
  one_mOdot a := by cases a <;> rfl
  mOdot_comm a b := by cases a <;> cases b <;> rfl
  mOdot_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mOdot_zero a := by cases a <;> rfl
  mOdot_mCompl_self a := by cases a <;> rfl
  zero_eq_mCompl_one := rfl

/-- Canonical involutive left-m-BE algebra structure on `Bool`. -/
instance Bool.instInvolutiveLeftMBEAlgebra : InvolutiveLeftMBEAlgebra Bool where
  mCompl_mCompl a := by cases a <;> rfl

/-- Canonical left-orthomodular (orthomodular) algebra structure on `Bool`. -/
instance Bool.instLeftOrthomodularAlgebra : LeftOrthomodularAlgebra Bool where
  mOdot_mOplus_mCompl_mOdot a b := by cases a <;> cases b <;> decide

/-- Canonical two-element Boolean right-m-BE algebra structure on `Bool` with disjunction `||` and
negation `!`, reusing Mathlib's `Zero Bool` (`false`) and `One Bool` (`true`). -/
instance Bool.instRightMBEAlgebra : RightMBEAlgebra Bool where
  rOplus a b := a || b
  rCompl a := !a
  zero_rOplus a := by cases a <;> rfl
  rOplus_comm a b := by cases a <;> cases b <;> rfl
  rOplus_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  rOplus_one a := by cases a <;> rfl
  rOplus_rCompl_self a := by cases a <;> rfl
  one_eq_rCompl_zero := rfl

/-- Canonical involutive right-m-BE algebra structure on `Bool`. -/
instance Bool.instInvolutiveRightMBEAlgebra : InvolutiveRightMBEAlgebra Bool where
  rCompl_rCompl a := by cases a <;> rfl

/-- Canonical right-orthomodular algebra structure on `Bool`. -/
instance Bool.instRightOrthomodularAlgebra : RightOrthomodularAlgebra Bool where
  rOplus_rOdot_rCompl_rOplus a b := by cases a <;> cases b <;> decide

end BoolInstances
