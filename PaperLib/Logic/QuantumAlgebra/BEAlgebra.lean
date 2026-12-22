module

public import PaperLib.Logic.QuantumAlgebra.MBEAlgebra
public import Mathlib.Data.Fintype.Basic

/-!
# BE Algebras and Involutive BE Algebras

This module formalizes BE algebras, bounded BE algebras, and involutive BE algebras together with
their derived lattice-like operations $\Cup$, $\Cap$, $\odot$, $\oplus$, the relation $\le_Q$,
definitional equivalence with involutive left-m-BE algebras, and their fundamental arithmetic
identities.

## Main declarations

- `BEAlgebra`, `BEAlgebra.cup`: BE algebras $(X, \to, 1)$ with preorder $x \le y \iff x \to y = 1$
  and derived join $x \Cup y := (x \to y) \to y$.
- `BoundedBEAlgebra`, `BoundedBEAlgebra.bCompl`: bounded BE algebras with bottom element $0$ and
  complementation $x^* := x \to 0$.
- `InvolutiveBEAlgebra`, `InvolutiveBEAlgebra.cap`, `InvolutiveBEAlgebra.odot`,
  `InvolutiveBEAlgebra.oplus`, `InvolutiveBEAlgebra.leQ`, `InvolutiveBEAlgebra.odotPow`:
  involutive BE algebras ($x^{**} = x$) and their derived operations and relation.
- `InvolutiveBEAlgebra.equivInvolutiveLeftMBEAlgebra`: definitional equivalence ($\Phi$ and $\Psi$)
  between involutive BE algebras and involutive left-m-BE algebras.
- `BEAlgebra.imp_imp_self`, `BEAlgebra.le_cup`, `BoundedBEAlgebra.imp_bCompl_comm`,
  `BoundedBEAlgebra.le_bCompl_bCompl`, `InvolutiveBEAlgebra.bCompl_imp_comm`,
  `InvolutiveBEAlgebra.bCompl_imp_bCompl`, `InvolutiveBEAlgebra.bCompl_imp_imp`,
  `InvolutiveBEAlgebra.imp_imp_eq_bCompl_imp_bCompl_imp`,
  `InvolutiveBEAlgebra.bCompl_imp_self_eq`: basic identities for BE, bounded BE, and involutive
  BE algebras.
- `InvolutiveBEAlgebra.leQ_imp_cap_comm_and_cup`, `InvolutiveBEAlgebra.leQ_refl`,
  `InvolutiveBEAlgebra.leQ_antisymm`, `InvolutiveBEAlgebra.cap_eq_bCompl_cup_bCompl`,
  `InvolutiveBEAlgebra.cup_eq_bCompl_cap_bCompl`, `InvolutiveBEAlgebra.le_of_leQ`,
  `InvolutiveBEAlgebra.zero_leQ`, `InvolutiveBEAlgebra.leQ_one`,
  `InvolutiveBEAlgebra.zero_cap`, `InvolutiveBEAlgebra.cap_zero`,
  `InvolutiveBEAlgebra.one_cap`, `InvolutiveBEAlgebra.cap_one`,
  `InvolutiveBEAlgebra.cap_imp`, `InvolutiveBEAlgebra.imp_cup`,
  `InvolutiveBEAlgebra.cap_le_left`, `InvolutiveBEAlgebra.cap_le_right`,
  `InvolutiveBEAlgebra.le_cup_left`, `InvolutiveBEAlgebra.le_cup_right`,
  `InvolutiveBEAlgebra.cap_cap_right`, `InvolutiveBEAlgebra.cap_cap_left`: order and lattice-like
  identities in involutive BE algebras.
- `InvolutiveBEAlgebra.eq_of_leQ_of_imp_eq`, `InvolutiveBEAlgebra.imp_imp_imp_bCompl`,
  `InvolutiveBEAlgebra.imp_odot_cup`, `InvolutiveBEAlgebra.cap_imp_left`,
  `InvolutiveBEAlgebra.imp_odot_eq_of_leQ`, `InvolutiveBEAlgebra.imp_odot_bCompl`,
  `InvolutiveBEAlgebra.cup_cap_self`, `InvolutiveBEAlgebra.cap_cup_self`: further identities and
  absorption laws in involutive BE algebras.
- `Bool.instInvolutiveBEAlgebra`, `NonQWInvolutiveBE`: nontrivial finite models.

## References

* H. S. Kim & Y. H. Kim (2007), On BE-algebras, Sci. Math. Jpn. 66(1), 113-116 — foundational
  definition of BE-algebras and transitivity (JSONL bibliographic fields are blank and module
  lacks ## References)
* S. S. Ahn & K. S. So (2008), On ideals and upper sets in BE-algebras, Sci. Math. Jpn. 68(2),
  279-285 — BE-ideals and self-distributivity implying transitivity (JSONL bibliographic fields
  are blank and module lacks ## References)
* M. S. Kang & Y. B. Jun (c. 2012-2013), characterization of BE-ideals (`isIdeal_iff`) — cited
  as \cite{Kang} in 1311.3173 Preliminaries, unrecorded in BEIdeal.lean and JSONL.
* Standard references for involutive BE-algebras and involutive left-m-BE algebras (e.g.,
  Chajda, Langer, Botur, or Kim & Kim) for BEAlgebra.lean (JSONL bibliographic fields are blank)
-/

public section

section BEAlgebraDefs

/-- A *BE algebra* $(X, \to, 1)$ with preorder $x \le y \iff x \to y = 1$, satisfying
$x \to x = 1$, $x \to 1 = 1$, $1 \to x = x$, and exchange $x \to (y \to z) = y \to (x \to z)$. -/
class BEAlgebra (X : Type*) extends One X, LE X where
  /-- Implication operation $\to$ of the BE algebra. -/
  imp : X → X → X
  /-- Reflexivity of implication: $x \to x = 1$. -/
  imp_self (x : X) : imp x x = 1
  /-- Right absorption of top: $x \to 1 = 1$. -/
  imp_one (x : X) : imp x 1 = 1
  /-- Left unit law: $1 \to x = x$. -/
  one_imp (x : X) : imp 1 x = x
  /-- Exchange law: $x \to (y \to z) = y \to (x \to z)$. -/
  imp_left_comm (x y z : X) : imp x (imp y z) = imp y (imp x z)
  /-- Order characterization: $x \le y \iff x \to y = 1$. -/
  le_iff_imp_eq_one (x y : X) : x ≤ y ↔ imp x y = 1

attribute [simp, grind =]
  BEAlgebra.imp_self
  BEAlgebra.imp_one
  BEAlgebra.one_imp

namespace BEAlgebra

/-- Extensionality for `BEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : BEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @imp X A x y = @imp X B x y) : A = B := by
  cases A
  cases B
  dsimp only at h1 himp
  rename_i oA leA impA isA ioA oiA ilcA lhA oB leB impB isB ioB oiB ilcB lhB
  have ho : oA = oB := by cases oA; cases oB; exact congrArg One.mk h1
  subst ho
  have himpf : impA = impB := funext₂ himp
  subst himpf
  have hle : leA = leB := by
    cases leA; cases leB
    congr 1
    funext x y
    exact propext ((lhA x y).trans (lhB x y).symm)
  subst hle
  rfl

variable {X : Type*} [BEAlgebra X]

/-- Reflexivity of the BE order: $x \le x$. -/
@[simp]
lemma le_refl (x : X) : x ≤ x :=
  (le_iff_imp_eq_one x x).2 (imp_self x)

/-- Top element law for the BE order: $x \le 1$. -/
@[simp]
lemma le_one (x : X) : x ≤ 1 :=
  (le_iff_imp_eq_one x 1).2 (imp_one x)

/-- If $1 \le x$ then $x = 1$. -/
lemma eq_one_of_one_le {x : X} (hx : (1 : X) ≤ x) : x = 1 := by
  rw [← one_imp x]
  exact (le_iff_imp_eq_one 1 x).1 hx

/-- Characterization $1 \le x \iff x = 1$. -/
@[simp]
lemma one_le_iff {x : X} : (1 : X) ≤ x ↔ x = 1 :=
  ⟨eq_one_of_one_le, fun h ↦ h ▸ BEAlgebra.le_refl (1 : X)⟩

/-- Lemma 2.1(1): $x \to (y \to x) = 1$. -/
@[simp, grind =]
lemma imp_imp_self (x y : X) : imp x (imp y x) = 1 := by
  rw [imp_left_comm, imp_self, imp_one]

/-- Derived join operation $x \Cup y := (x \to y) \to y$ in a BE algebra. -/
def cup (x y : X) : X :=
  imp (imp x y) y

/-- Definitional unfolding of `cup`. -/
lemma cup_def (x y : X) : cup x y = imp (imp x y) y := by
  rfl

/-- Lemma 2.1(2): $x \le (x \to y) \to y$, i.e., $x \le x \Cup y$. -/
lemma le_cup (x y : X) : x ≤ cup x y := by
  rw [le_iff_imp_eq_one, cup_def, imp_left_comm, imp_self]

/-- Idempotence of $\Cup$: $x \Cup x = x$. -/
@[simp, grind =]
lemma cup_self (x : X) : cup x x = x := by
  rw [cup_def, imp_self, one_imp]

/-- Right absorption of $1$ by $\Cup$: $x \Cup 1 = 1$. -/
@[simp, grind =]
lemma cup_one (x : X) : cup x 1 = 1 := by
  rw [cup_def, imp_one]

/-- Left absorption of $1$ by $\Cup$: $1 \Cup x = 1$. -/
@[simp, grind =]
lemma one_cup (x : X) : cup 1 x = 1 := by
  rw [cup_def, one_imp, imp_self]

/-- If $x \le y$, then $x \Cup y = y$. -/
lemma cup_eq_right_of_le {x y : X} (h : x ≤ y) : cup x y = y := by
  rw [cup_def, (le_iff_imp_eq_one x y).1 h, one_imp]

end BEAlgebra

/-- A *bounded BE algebra* $(X, \to, 0, 1)$ is a BE algebra with a least element $0 \le x$. -/
class BoundedBEAlgebra (X : Type*) extends BEAlgebra X, Zero X where
  /-- Bottom element axiom: $0 \le x$ for all $x \in X$. -/
  zero_le (x : X) : (0 : X) ≤ x

attribute [simp] BoundedBEAlgebra.zero_le

namespace BoundedBEAlgebra

open BEAlgebra

/-- Extensionality for `BoundedBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : BoundedBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  rename_i baseA zA _ baseB zB _
  have hbase : baseA = baseB := BEAlgebra.ext h1 himp
  subst hbase
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  subst hz
  rfl

variable {X : Type*} [BoundedBEAlgebra X]

/-- $0 \to x = 1$ in a bounded BE algebra. -/
@[simp, grind =]
lemma zero_imp (x : X) : imp (0 : X) x = 1 :=
  (le_iff_imp_eq_one 0 x).1 (zero_le x)

/-- Complementation $x^* := x \to 0$ in a bounded BE algebra. -/
def bCompl (x : X) : X :=
  imp x 0

/-- Definitional unfolding of `bCompl`. -/
lemma bCompl_def (x : X) : bCompl x = imp x 0 := by
  rfl

/-- $0^* = 1$ in a bounded BE algebra. -/
@[simp, grind =]
lemma bCompl_zero : bCompl (0 : X) = 1 :=
  zero_imp 0

/-- $1^* = 0$ in a bounded BE algebra. -/
@[simp, grind =]
lemma bCompl_one : bCompl (1 : X) = 0 :=
  one_imp 0

/-- $0 \Cup x = x$ in a bounded BE algebra. -/
@[simp, grind =]
lemma zero_cup (x : X) : cup (0 : X) x = x := by
  rw [cup_def, zero_imp, one_imp]

/-- $x \Cup 0 = x^{**}$ in a bounded BE algebra. -/
lemma cup_zero (x : X) : cup x (0 : X) = bCompl (bCompl x) := by
  rfl

/-- Lemma 2.1(3): $x \to y^* = y \to x^*$. -/
lemma imp_bCompl_comm (x y : X) : imp x (bCompl y) = imp y (bCompl x) :=
  imp_left_comm x y 0

/-- Lemma 2.1(4): $x \le x^{**}$. -/
lemma le_bCompl_bCompl (x : X) : x ≤ bCompl (bCompl x) :=
  le_cup x 0

end BoundedBEAlgebra

/-- An *involutive BE algebra* is a bounded BE algebra satisfying $x^{**} = x$ for all $x$. -/
class InvolutiveBEAlgebra (X : Type*) extends BoundedBEAlgebra X where
  /-- Involution law: $x^{**} = x$. -/
  bCompl_bCompl (x : X) : BoundedBEAlgebra.bCompl (BoundedBEAlgebra.bCompl x) = x

attribute [simp, grind =] InvolutiveBEAlgebra.bCompl_bCompl

namespace InvolutiveBEAlgebra

open BEAlgebra BoundedBEAlgebra

/-- Extensionality for `InvolutiveBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : InvolutiveBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact BoundedBEAlgebra.ext h1 h0 himp

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Complementation $^*$ is injective in an involutive BE algebra. -/
lemma bCompl_injective : Function.Injective (bCompl (X := X)) :=
  Function.LeftInverse.injective bCompl_bCompl

/-- Equivalence $x^* = y^* \iff x = y$ in an involutive BE algebra. -/
@[simp]
lemma bCompl_inj {x y : X} : bCompl x = bCompl y ↔ x = y :=
  bCompl_injective.eq_iff

/-- Right unit law $x \Cup 0 = x$ in an involutive BE algebra. -/
@[simp, grind =]
lemma cup_zero (x : X) : cup x (0 : X) = x := by
  rw [BoundedBEAlgebra.cup_zero, bCompl_bCompl]

/-- Lemma 2.1(5): $x^* \to y = y^* \to x$. -/
lemma bCompl_imp_comm (x y : X) : imp (bCompl x) y = imp (bCompl y) x := by
  conv_lhs => rw [← bCompl_bCompl y]
  rw [imp_bCompl_comm, bCompl_bCompl]

/-- Lemma 2.1(6): $x^* \to y^* = y \to x$. -/
lemma bCompl_imp_bCompl (x y : X) : imp (bCompl x) (bCompl y) = imp y x := by
  rw [imp_bCompl_comm, bCompl_bCompl]

/-- Lemma 2.1(7): $(x \to y)^* \to z = x \to (y^* \to z)$. -/
lemma bCompl_imp_imp (x y z : X) :
    imp (bCompl (imp x y)) z = imp x (imp (bCompl y) z) := by
  rw [bCompl_imp_comm (imp x y) z, imp_left_comm (bCompl z) x y, bCompl_imp_comm z y]

/-- Lemma 2.1(8): $x \to (y \to z) = (x \to y^*)^* \to z$. -/
lemma imp_imp_eq_bCompl_imp_bCompl_imp (x y z : X) :
    imp x (imp y z) = imp (bCompl (imp x (bCompl y))) z := by
  rw [bCompl_imp_imp, bCompl_bCompl]

/-- Lemma 2.1(9): $(x^* \to y)^* \to (x^* \to y) = (x^* \to x)^* \to (y^* \to y)$. -/
lemma bCompl_imp_self_eq (x y : X) :
    imp (bCompl (imp (bCompl x) y)) (imp (bCompl x) y) =
      imp (bCompl (imp (bCompl x) x)) (imp (bCompl y) y) := by
  calc
    imp (bCompl (imp (bCompl x) y)) (imp (bCompl x) y)
      = imp (bCompl x) (imp (bCompl y) (imp (bCompl x) y)) := by rw [bCompl_imp_imp]
    _ = imp (bCompl x) (imp (bCompl x) (imp (bCompl y) y)) := by rw [imp_left_comm (bCompl y)]
    _ = imp (bCompl (imp (bCompl x) x)) (imp (bCompl y) y) := by rw [← bCompl_imp_imp]

/-- Derived meet $x \Cap y := ((x^* \to y^*) \to y^*)^*$ in an involutive BE algebra. -/
def cap (x y : X) : X :=
  bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl y))

/-- Definitional unfolding of `cap`. -/
lemma cap_def (x y : X) : cap x y = bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl y)) := by
  rfl

/-- Alternative form $x \Cap y = ((y \to x) \to y^*)^*$. -/
lemma cap_eq_bCompl_imp_imp (x y : X) : cap x y = bCompl (imp (imp y x) (bCompl y)) := by
  rw [cap_def, bCompl_imp_bCompl]

/-- Derived multiplication $x \odot y := (x \to y^*)^*$ in an involutive BE algebra. -/
def odot (x y : X) : X :=
  bCompl (imp x (bCompl y))

/-- Definitional unfolding of `odot`. -/
lemma odot_def (x y : X) : odot x y = bCompl (imp x (bCompl y)) := by
  rfl

/-- Derived disjunction $x \oplus y := x^* \to y$ in an involutive BE algebra. -/
def oplus (x y : X) : X :=
  imp (bCompl x) y

/-- Definitional unfolding of `oplus`. -/
lemma oplus_def (x y : X) : oplus x y = imp (bCompl x) y := by
  rfl

/-- The quantum order relation $x \le_Q y \iff x = x \Cap y$ in an involutive BE algebra. -/
def leQ (x y : X) : Prop :=
  x = cap x y

/-- Definitional unfolding of `leQ`. -/
lemma leQ_iff (x y : X) : leQ x y ↔ x = cap x y :=
  Iff.rfl

/-- Decidability of `leQ` when equality on `X` is decidable. -/
instance instDecidableLeQ [DecidableEq X] (x y : X) : Decidable (leQ x y) :=
  inferInstanceAs (Decidable (x = cap x y))

/-- Iterated product $x^n$ with respect to $\odot$: $x^0 = 1$ and $x^{n+1} = x^n \odot x$. -/
def odotPow (x : X) : ℕ → X
  | 0 => 1
  | n + 1 => odot (odotPow x n) x

/-- Base case $x^0 = 1$ for `odotPow`. -/
@[simp, grind =]
lemma odotPow_zero (x : X) : odotPow x 0 = 1 := by
  rfl

/-- Step equation $x^{n+1} = x^n \odot x$ for `odotPow`. -/
@[simp, grind =]
lemma odotPow_succ (x : X) (n : ℕ) : odotPow x (n + 1) = odot (odotPow x n) x := by
  rfl

/-- Expressing implication via $\odot$: $x \to y = (x \odot y^*)^*$. -/
lemma imp_eq_bCompl_odot_bCompl (x y : X) : imp x y = bCompl (odot x (bCompl y)) := by
  rw [odot_def, bCompl_bCompl, bCompl_bCompl]

/-- Commutativity of $\odot$: $x \odot y = y \odot x$. -/
lemma odot_comm (x y : X) : odot x y = odot y x := by
  rw [odot_def, imp_bCompl_comm, ← odot_def]

/-- Associativity of $\odot$: $(x \odot y) \odot z = x \odot (y \odot z)$. -/
lemma odot_assoc (x y z : X) : odot (odot x y) z = odot x (odot y z) := by
  rw [odot_def, odot_def, odot_def, odot_def, bCompl_bCompl, bCompl_imp_imp, bCompl_bCompl]

/-- Left unit law $1 \odot x = x$. -/
@[simp, grind =]
lemma one_odot (x : X) : odot 1 x = x := by
  rw [odot_def, one_imp, bCompl_bCompl]

/-- Right unit law $x \odot 1 = x$. -/
@[simp, grind =]
lemma odot_one (x : X) : odot x 1 = x := by
  rw [odot_comm, one_odot]

/-- Right absorption of zero $x \odot 0 = 0$. -/
@[simp, grind =]
lemma odot_zero (x : X) : odot x 0 = 0 := by
  rw [odot_def, bCompl_zero, imp_one, bCompl_one]

/-- Left absorption of zero $0 \odot x = 0$. -/
@[simp, grind =]
lemma zero_odot (x : X) : odot 0 x = 0 := by
  rw [odot_comm, odot_zero]

/-- Complement annihilation $x \odot x^* = 0$. -/
@[simp, grind =]
lemma odot_bCompl_self (x : X) : odot x (bCompl x) = 0 := by
  rw [odot_def, bCompl_bCompl, BEAlgebra.imp_self, bCompl_one]

/-- Left complement annihilation $x^* \odot x = 0$. -/
@[simp, grind =]
lemma bCompl_odot_self (x : X) : odot (bCompl x) x = 0 := by
  rw [odot_comm, odot_bCompl_self]

/-- First power $x^1 = x$ for `odotPow`. -/
lemma odotPow_one (x : X) : odotPow x 1 = x := by
  rw [odotPow_succ, odotPow_zero, one_odot]

/-- Addition law $x^{m + n} = x^m \odot x^n$ for `odotPow`. -/
lemma odotPow_add (x : X) (m n : ℕ) : odotPow x (m + n) = odot (odotPow x m) (odotPow x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, odotPow_succ, ih, odotPow_succ, odot_assoc]

/-- Commutativity of $x^n$ with $x$: $x \odot x^n = x^{n+1}$. -/
lemma odot_odotPow_self (x : X) (n : ℕ) : odot x (odotPow x n) = odotPow x (n + 1) := by
  rw [odotPow_succ, odot_comm]

/-- Power of $1$: $1^n = 1$. -/
@[simp, grind =]
lemma one_odotPow (n : ℕ) : odotPow (1 : X) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [odotPow_succ, ih, odot_one]

/-- De Morgan law $x \oplus y = (x^* \odot y^*)^*$. -/
lemma oplus_eq_bCompl_odot (x y : X) : oplus x y = bCompl (odot (bCompl x) (bCompl y)) := by
  rw [oplus_def, odot_def, bCompl_bCompl, bCompl_bCompl]

/-- Commutativity of $\oplus$: $x \oplus y = y \oplus x$. -/
lemma oplus_comm (x y : X) : oplus x y = oplus y x :=
  bCompl_imp_comm x y

/-- Associativity of $\oplus$: $(x \oplus y) \oplus z = x \oplus (y \oplus z)$. -/
lemma oplus_assoc (x y z : X) : oplus (oplus x y) z = oplus x (oplus y z) := by
  simp only [oplus_eq_bCompl_odot, bCompl_bCompl, odot_assoc]

/-- Left unit law $0 \oplus x = x$. -/
@[simp, grind =]
lemma zero_oplus (x : X) : oplus 0 x = x := by
  rw [oplus_def, bCompl_zero, one_imp]

/-- Right unit law $x \oplus 0 = x$. -/
@[simp, grind =]
lemma oplus_zero (x : X) : oplus x 0 = x := by
  rw [oplus_comm, zero_oplus]

/-- Right absorption of one $x \oplus 1 = 1$. -/
@[simp, grind =]
lemma oplus_one (x : X) : oplus x 1 = 1 := by
  rw [oplus_def, imp_one]

/-- Left absorption of one $1 \oplus x = 1$. -/
@[simp, grind =]
lemma one_oplus (x : X) : oplus 1 x = 1 := by
  rw [oplus_comm, oplus_one]

/-- Excluded middle $x \oplus x^* = 1$. -/
@[simp, grind =]
lemma oplus_bCompl_self (x : X) : oplus x (bCompl x) = 1 := by
  rw [oplus_def, BEAlgebra.imp_self]

/-- Proposition 2.2(3a): $x \Cap y = (x^* \Cup y^*)^*$. -/
lemma cap_eq_bCompl_cup_bCompl (x y : X) : cap x y = bCompl (cup (bCompl x) (bCompl y)) := by
  rfl

/-- Proposition 2.2(3b): $x \Cup y = (x^* \Cap y^*)^*$. -/
lemma cup_eq_bCompl_cap_bCompl (x y : X) : cup x y = bCompl (cap (bCompl x) (bCompl y)) := by
  rw [cap_def, bCompl_bCompl, bCompl_bCompl, bCompl_bCompl, cup_def]

/-- Dual De Morgan identity $(x \Cap y)^* = x^* \Cup y^*$. -/
lemma bCompl_cap (x y : X) : bCompl (cap x y) = cup (bCompl x) (bCompl y) := by
  rw [cap_eq_bCompl_cup_bCompl, bCompl_bCompl]

/-- Dual De Morgan identity $(x \Cup y)^* = x^* \Cap y^*$. -/
lemma bCompl_cup (x y : X) : bCompl (cup x y) = cap (bCompl x) (bCompl y) := by
  rw [cup_eq_bCompl_cap_bCompl, bCompl_bCompl]

/-- Idempotence of $\Cap$: $x \Cap x = x$. -/
@[simp, grind =]
lemma cap_self (x : X) : cap x x = x := by
  rw [cap_eq_bCompl_cup_bCompl, cup_self, bCompl_bCompl]

/-- Proposition 2.2(2a): $\le_Q$ is reflexive. -/
@[simp]
lemma leQ_refl (x : X) : leQ x x :=
  (cap_self x).symm

/-- Proposition 2.2(6a): $0 \Cap x = 0$. -/
@[simp, grind =]
lemma zero_cap (x : X) : cap 0 x = 0 := by
  rw [cap_eq_bCompl_cup_bCompl, bCompl_zero, one_cup, bCompl_one]

/-- Proposition 2.2(6b): $x \Cap 0 = 0$. -/
@[simp, grind =]
lemma cap_zero (x : X) : cap x 0 = 0 := by
  rw [cap_eq_bCompl_cup_bCompl, bCompl_zero, cup_one, bCompl_one]

/-- Proposition 2.2(6c): $1 \Cap x = x$. -/
@[simp, grind =]
lemma one_cap (x : X) : cap 1 x = x := by
  rw [cap_eq_bCompl_cup_bCompl, bCompl_one, zero_cup, bCompl_bCompl]

/-- Proposition 2.2(6d): $x \Cap 1 = x$. -/
@[simp, grind =]
lemma cap_one (x : X) : cap x 1 = x := by
  rw [cap_eq_bCompl_cup_bCompl, bCompl_one, cup_zero, bCompl_bCompl]

/-- Proposition 2.2(5a): $0 \le_Q x$. -/
@[simp]
lemma zero_leQ (x : X) : leQ 0 x :=
  (zero_cap x).symm

/-- Proposition 2.2(5b): $x \le_Q 1$. -/
@[simp]
lemma leQ_one (x : X) : leQ x 1 :=
  (cap_one x).symm

/-- Proposition 2.2(7): $(x \Cap y) \to z = (y \to x) \to (y \to z)$. -/
lemma cap_imp (x y z : X) : imp (cap x y) z = imp (imp y x) (imp y z) := by
  rw [cap_eq_bCompl_imp_imp, bCompl_imp_imp, bCompl_bCompl]

/-- Proposition 2.2(8): $z \to (x \Cup y) = (x \to y) \to (z \to y)$. -/
lemma imp_cup (x y z : X) : imp z (cup x y) = imp (imp x y) (imp z y) := by
  rw [cup_def, imp_left_comm]

/-- Proposition 2.2(9a): $x \Cap y \le x$. -/
lemma cap_le_left (x y : X) : cap x y ≤ x := by
  rw [le_iff_imp_eq_one, cap_imp, BEAlgebra.imp_self]

/-- Proposition 2.2(9b): $x \Cap y \le y$. -/
lemma cap_le_right (x y : X) : cap x y ≤ y := by
  rw [le_iff_imp_eq_one, cap_imp, BEAlgebra.imp_self, imp_one]

/-- Proposition 2.2(9c): $x \le x \Cup y$. -/
lemma le_cup_left (x y : X) : x ≤ cup x y :=
  le_cup x y

/-- Proposition 2.2(9d): $y \le x \Cup y$. -/
lemma le_cup_right (x y : X) : y ≤ cup x y := by
  rw [le_iff_imp_eq_one, imp_cup, BEAlgebra.imp_self, imp_one]

/-- Proposition 2.2(4): $x \le_Q y$ implies $x \le y$. -/
lemma le_of_leQ {x y : X} (h : leQ x y) : x ≤ y := by
  rw [h]
  exact cap_le_right x y

/-- Proposition 2.2(1): $x \le_Q y$ implies $x = y \Cap x$ and $y = x \Cup y$. -/
lemma leQ_imp_cap_comm_and_cup {x y : X} (h : leQ x y) : x = cap y x ∧ y = cup x y := by
  have hxy : x ≤ y := le_of_leQ h
  have himp : imp x y = 1 := (le_iff_imp_eq_one x y).1 hxy
  refine ⟨?_, ?_⟩
  · rw [cap_eq_bCompl_imp_imp, himp, one_imp, bCompl_bCompl]
  · rw [cup_def, himp, one_imp]

/-- Proposition 2.2(2b): $\le_Q$ is antisymmetric. -/
lemma leQ_antisymm {x y : X} (hxy : leQ x y) (hyx : leQ y x) : x = y := by
  have h1 : x = cap y x := (leQ_imp_cap_comm_and_cup hxy).1
  rw [h1, ← hyx]

/-- Proposition 2.2(10a): $x \Cap (y \Cap x) = y \Cap x$. -/
lemma cap_cap_right (x y : X) : cap x (cap y x) = cap y x := by
  have h : cap y x ≤ x := cap_le_right y x
  rw [cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one (cap y x) x).1 h, one_imp, bCompl_bCompl]

/-- Proposition 2.2(10b): $x \Cap (x \Cap y) = x \Cap y$. -/
lemma cap_cap_left (x y : X) : cap x (cap x y) = cap x y := by
  have h : cap x y ≤ x := cap_le_left x y
  rw [cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one (cap x y) x).1 h, one_imp, bCompl_bCompl]

/-- Proposition 2.3(1) (cancellation law): $x, y \le_Q z$ and $z \to x = z \to y$ imply $x = y$. -/
lemma eq_of_leQ_of_imp_eq {x y z : X} (hx : leQ x z) (hy : leQ y z)
    (himp : imp z x = imp z y) : x = y := by
  rw [hx, hy, cap_eq_bCompl_imp_imp, cap_eq_bCompl_imp_imp, himp]

/-- Proposition 2.3(2): $(x \to (y \to z)) \to x^* = ((y \to z) \Cap x)^*$. -/
lemma imp_imp_imp_bCompl (x y z : X) :
    imp (imp x (imp y z)) (bCompl x) = bCompl (cap (imp y z) x) := by
  rw [bCompl_cap, cup_def, bCompl_imp_bCompl]

/-- Proposition 2.3(3): $x \to ((y \to x^*)^* \Cup z) = y \Cup (x \to z)$. -/
lemma imp_odot_cup (x y z : X) :
    imp x (cup (bCompl (imp y (bCompl x))) z) = cup y (imp x z) := by
  rw [imp_cup, ← imp_imp_eq_bCompl_imp_bCompl_imp, cup_def]

/-- Proposition 2.3(4): $((y \to x) \Cap z) \to x = y \Cup (z \to x)$. -/
lemma cap_imp_left (x y z : X) :
    imp (cap (imp y x) z) x = cup y (imp z x) := by
  rw [cap_imp, imp_left_comm z y x, cup_def]

/-- Proposition 2.3(5): $x \le_Q y$ implies $(y \to x) \odot y = x$. -/
lemma imp_odot_eq_of_leQ {x y : X} (h : leQ x y) : odot (imp y x) y = x := by
  rw [odot_def, ← cap_eq_bCompl_imp_imp, ← h]

/-- Proposition 2.3(6): $x \to (z \odot y^*) = ((z \to y) \odot x)^*$. -/
lemma imp_odot_bCompl (x y z : X) :
    imp x (odot z (bCompl y)) = bCompl (odot (imp z y) x) := by
  rw [imp_eq_bCompl_odot_bCompl, odot_comm (imp z y) x, imp_eq_bCompl_odot_bCompl]

/-- Proposition 2.3(7a): $(x \Cup y) \Cap y = y$. -/
@[simp, grind =]
lemma cup_cap_self (x y : X) : cap (cup x y) y = y := by
  rw [cap_eq_bCompl_imp_imp, imp_cup, BEAlgebra.imp_self, imp_one, one_imp, bCompl_bCompl]

/-- Proposition 2.3(7b): $(x \Cap y) \Cup y = y$. -/
@[simp, grind =]
lemma cap_cup_self (x y : X) : cup (cap x y) y = y := by
  rw [cup_def, cap_imp, BEAlgebra.imp_self, imp_one, one_imp]

end InvolutiveBEAlgebra

end BEAlgebraDefs

section DefinitionalEquivalence

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra
open LeftMBEAlgebra InvolutiveLeftMBEAlgebra

namespace InvolutiveBEAlgebra

/-- Transformation $\Phi$: associates to an involutive BE algebra an involutive left-m-BE algebra
with multiplication $x \odot y := (x \to y^*)^*$ and complementation $x^* := x \to 0$. -/
@[instance_reducible]
def toInvolutiveLeftMBEAlgebra {X : Type*} (A : InvolutiveBEAlgebra X) :
    InvolutiveLeftMBEAlgebra X where
  toOne := A.toOne
  toZero := A.toZero
  mOdot := @odot X A
  mCompl := @bCompl X A.toBoundedBEAlgebra
  one_mOdot := @one_odot X A
  mOdot_comm := @odot_comm X A
  mOdot_assoc := @odot_assoc X A
  mOdot_zero := @odot_zero X A
  mOdot_mCompl_self := @odot_bCompl_self X A
  zero_eq_mCompl_one := (@bCompl_one X A.toBoundedBEAlgebra).symm
  mCompl_mCompl := @bCompl_bCompl X A

@[simp]
lemma toInvolutiveLeftMBEAlgebra_one {X : Type*} (A : InvolutiveBEAlgebra X) :
    @One.one X A.toInvolutiveLeftMBEAlgebra.toOne = @One.one X A.toOne := by
  rfl

@[simp]
lemma toInvolutiveLeftMBEAlgebra_zero {X : Type*} (A : InvolutiveBEAlgebra X) :
    @Zero.zero X A.toInvolutiveLeftMBEAlgebra.toZero = @Zero.zero X A.toZero := by
  rfl

@[simp]
lemma toInvolutiveLeftMBEAlgebra_mOdot {X : Type*} (A : InvolutiveBEAlgebra X) (x y : X) :
    @mOdot X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x y = @odot X A x y := by
  rfl

@[simp]
lemma toInvolutiveLeftMBEAlgebra_mCompl {X : Type*} (A : InvolutiveBEAlgebra X) (x : X) :
    @mCompl X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x =
      @bCompl X A.toBoundedBEAlgebra x := by
  rfl

@[simp]
lemma toInvolutiveLeftMBEAlgebra_mOplus {X : Type*} (A : InvolutiveBEAlgebra X) (x y : X) :
    @mOplus X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x y = @oplus X A x y := by
  rw [@mOplus_def X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra,
    toInvolutiveLeftMBEAlgebra_mCompl, toInvolutiveLeftMBEAlgebra_mOdot,
    toInvolutiveLeftMBEAlgebra_mCompl, toInvolutiveLeftMBEAlgebra_mCompl,
    ← @oplus_eq_bCompl_odot X A]

end InvolutiveBEAlgebra

namespace InvolutiveLeftMBEAlgebra

/-- Transformation $\Psi$: associates to an involutive left-m-BE algebra an involutive BE algebra
with implication $x \to y := (x \odot y^*)^*$ and order $x \le y \iff (x \odot y^*)^* = 1$. -/
@[instance_reducible]
def toInvolutiveBEAlgebra {X : Type*} (A : InvolutiveLeftMBEAlgebra X) :
    InvolutiveBEAlgebra X where
  toOne := A.toOne
  toZero := A.toZero
  le x y := mCompl (mOdot x (mCompl y)) = 1
  imp x y := mCompl (mOdot x (mCompl y))
  imp_self x := by simp only [mOdot_mCompl_self, mCompl_zero]
  imp_one x := by simp only [mCompl_one, mOdot_zero, mCompl_zero]
  one_imp x := by simp only [one_mOdot, mCompl_mCompl]
  imp_left_comm x y z := by
    simp only [mCompl_mCompl]
    congr 1
    rw [← mOdot_assoc, mOdot_comm x y, mOdot_assoc]
  le_iff_imp_eq_one _ _ := Iff.rfl
  zero_le x := by simp only [zero_mOdot, mCompl_zero]
  bCompl_bCompl x := by
    change mCompl (mOdot (mCompl (mOdot x (mCompl 0))) (mCompl 0)) = x
    simp only [mCompl_zero, mOdot_one, mCompl_mCompl]

@[simp]
lemma toInvolutiveBEAlgebra_one {X : Type*} (A : InvolutiveLeftMBEAlgebra X) :
    @One.one X A.toInvolutiveBEAlgebra.toOne = @One.one X A.toOne := by
  rfl

@[simp]
lemma toInvolutiveBEAlgebra_zero {X : Type*} (A : InvolutiveLeftMBEAlgebra X) :
    @Zero.zero X A.toInvolutiveBEAlgebra.toZero = @Zero.zero X A.toZero := by
  rfl

@[simp]
lemma toInvolutiveBEAlgebra_imp {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @imp X A.toInvolutiveBEAlgebra.toBEAlgebra x y =
      @mCompl X A.toLeftMBEAlgebra (@mOdot X A.toLeftMBEAlgebra x
        (@mCompl X A.toLeftMBEAlgebra y)) := by
  rfl

@[simp]
lemma toInvolutiveBEAlgebra_bCompl {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x : X) :
    @bCompl X A.toInvolutiveBEAlgebra.toBoundedBEAlgebra x =
      @mCompl X A.toLeftMBEAlgebra x := by
  change mCompl (mOdot x (mCompl 0)) = mCompl x
  simp only [mCompl_zero, mOdot_one]

@[simp]
lemma toInvolutiveBEAlgebra_odot {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @odot X A.toInvolutiveBEAlgebra x y = @mOdot X A.toLeftMBEAlgebra x y := by
  rw [@odot_def X A.toInvolutiveBEAlgebra, toInvolutiveBEAlgebra_bCompl,
    toInvolutiveBEAlgebra_bCompl, toInvolutiveBEAlgebra_imp,
    mCompl_mCompl, mCompl_mCompl]

@[simp]
lemma toInvolutiveBEAlgebra_oplus {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @oplus X A.toInvolutiveBEAlgebra x y = @mOplus X A.toLeftMBEAlgebra x y := by
  rw [@oplus_eq_bCompl_odot X A.toInvolutiveBEAlgebra, toInvolutiveBEAlgebra_bCompl,
    toInvolutiveBEAlgebra_odot, toInvolutiveBEAlgebra_bCompl, toInvolutiveBEAlgebra_bCompl,
    ← @mOplus_def X A.toLeftMBEAlgebra]

/-- Round-trip $\Phi(\Psi(A)) = A$ for involutive left-m-BE algebras. -/
lemma toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra {X : Type*}
    (A : InvolutiveLeftMBEAlgebra X) :
    A.toInvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra = A := by
  refine InvolutiveLeftMBEAlgebra.ext rfl rfl (fun x y ↦ ?_) (fun x ↦ ?_)
  · rw [InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOdot, toInvolutiveBEAlgebra_odot]
  · rw [InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCompl, toInvolutiveBEAlgebra_bCompl]

end InvolutiveLeftMBEAlgebra

namespace InvolutiveBEAlgebra

/-- Round-trip $\Psi(\Phi(A)) = A$ for involutive BE algebras. -/
lemma toInvolutiveLeftMBEAlgebra_toInvolutiveBEAlgebra {X : Type*}
    (A : InvolutiveBEAlgebra X) :
    A.toInvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra = A := by
  refine InvolutiveBEAlgebra.ext rfl rfl (fun x y ↦ ?_)
  exact (@imp_eq_bCompl_odot_bCompl X A x y).symm

/-- Definitional equivalence between involutive BE algebras and involutive left-m-BE algebras
via the mutually inverse transformations $\Phi$ and $\Psi$. -/
def equivInvolutiveLeftMBEAlgebra (X : Type*) :
    InvolutiveBEAlgebra X ≃ InvolutiveLeftMBEAlgebra X where
  toFun := toInvolutiveLeftMBEAlgebra
  invFun := InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra
  left_inv := toInvolutiveLeftMBEAlgebra_toInvolutiveBEAlgebra
  right_inv := InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra

@[simp]
lemma equivInvolutiveLeftMBEAlgebra_apply {X : Type*} (A : InvolutiveBEAlgebra X) :
    equivInvolutiveLeftMBEAlgebra X A = A.toInvolutiveLeftMBEAlgebra := by
  rfl

@[simp]
lemma equivInvolutiveLeftMBEAlgebra_symm_apply {X : Type*} (A : InvolutiveLeftMBEAlgebra X) :
    (equivInvolutiveLeftMBEAlgebra X).symm A = A.toInvolutiveBEAlgebra := by
  rfl

end InvolutiveBEAlgebra

end DefinitionalEquivalence

section ConcreteInstances

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

namespace Bool

/-- Canonical BE algebra structure on `Bool`, reusing Mathlib's `One Bool` (`true`) and
`LE Bool` (`false ≤ true`). -/
instance instBEAlgebra : BEAlgebra Bool where
  imp a b := !a || b
  imp_self a := by cases a <;> rfl
  imp_one a := by cases a <;> rfl
  one_imp a := by cases a <;> rfl
  imp_left_comm a b c := by cases a <;> cases b <;> cases c <;> rfl
  le_iff_imp_eq_one a b := by cases a <;> cases b <;> decide

/-- Canonical bounded BE algebra structure on `Bool`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra Bool where
  zero_le a := by cases a <;> decide

/-- Canonical involutive BE algebra structure on `Bool`. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra Bool where
  bCompl_bCompl a := by cases a <;> rfl

/-- Evaluation of `imp` on `Bool`. -/
@[simp]
lemma imp_eq (a b : Bool) : imp a b = (!a || b) := by
  rfl

/-- Evaluation of `bCompl` on `Bool`. -/
@[simp]
lemma bCompl_eq (a : Bool) : bCompl a = !a := by
  cases a <;> rfl

/-- Evaluation of `cup` on `Bool`. -/
@[simp]
lemma cup_eq (a b : Bool) : cup a b = (a || b) := by
  cases a <;> cases b <;> rfl

/-- Evaluation of `cap` on `Bool`. -/
@[simp]
lemma cap_eq (a b : Bool) : cap a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Evaluation of `odot` on `Bool`. -/
@[simp]
lemma odot_eq (a b : Bool) : odot a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Evaluation of `oplus` on `Bool`. -/
@[simp]
lemma oplus_eq (a b : Bool) : oplus a b = (a || b) := by
  cases a <;> cases b <;> rfl

/-- Witness that `false ≤_Q true` in `Bool`. -/
lemma leQ_false_true : leQ false true := by
  decide

/-- Witness that `¬ (true ≤_Q false)` in `Bool`. -/
lemma not_leQ_true_false : ¬ leQ true false := by
  decide

end Bool

/-- A 5-element involutive BE algebra that fails the orthomodular and quantum-Wajsberg laws,
serving as a sharpness counterexample separating involutive BE algebras from stronger classes. -/
inductive NonQWInvolutiveBE : Type
  | zero : NonQWInvolutiveBE
  | a : NonQWInvolutiveBE
  | b : NonQWInvolutiveBE
  | c : NonQWInvolutiveBE
  | one : NonQWInvolutiveBE
  deriving DecidableEq, Repr

namespace NonQWInvolutiveBE

/-- Finite enumeration of all 5 elements of `NonQWInvolutiveBE`. -/
instance instFintype : Fintype NonQWInvolutiveBE where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> simp

/-- `NonQWInvolutiveBE` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial NonQWInvolutiveBE :=
  ⟨⟨.zero, .one, by decide⟩⟩

/-- Top element `1` of `NonQWInvolutiveBE`. -/
instance instOne : One NonQWInvolutiveBE :=
  ⟨.one⟩

/-- Bottom element `0` of `NonQWInvolutiveBE`. -/
instance instZero : Zero NonQWInvolutiveBE :=
  ⟨.zero⟩

/-- Implication table of `NonQWInvolutiveBE`. -/
def impTable : NonQWInvolutiveBE → NonQWInvolutiveBE → NonQWInvolutiveBE
  | .zero, _ => .one
  | .a, .zero => .b
  | .a, .a => .one
  | .a, .b => .b
  | .a, .c => .one
  | .a, .one => .one
  | .b, .zero => .a
  | .b, .a => .c
  | .b, .b => .one
  | .b, .c => .one
  | .b, .one => .one
  | .c, .zero => .c
  | .c, _ => .one
  | .one, y => y

/-- Order relation $x \le y \iff x \to y = 1$ on `NonQWInvolutiveBE`. -/
instance instLE : LE NonQWInvolutiveBE :=
  ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `NonQWInvolutiveBE`. -/
instance instDecidableLE (x y : NonQWInvolutiveBE) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- `NonQWInvolutiveBE` is a BE algebra. -/
instance instBEAlgebra : BEAlgebra NonQWInvolutiveBE where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `NonQWInvolutiveBE` is a bounded BE algebra. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra NonQWInvolutiveBE where
  zero_le x := by cases x <;> rfl

/-- `NonQWInvolutiveBE` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra NonQWInvolutiveBE where
  bCompl_bCompl x := by cases x <;> rfl

/-- Evaluation of `imp` on `NonQWInvolutiveBE`. -/
@[simp]
lemma imp_eq (x y : NonQWInvolutiveBE) : imp x y = impTable x y := by
  rfl

/-- Evaluation of `bCompl` on `NonQWInvolutiveBE`. -/
@[simp]
lemma bCompl_eq (x : NonQWInvolutiveBE) : bCompl x = impTable x .zero := by
  rfl

/-- Explicit failure witness: $a \Cap (b \to a) \neq a$ in `NonQWInvolutiveBE`. -/
lemma cap_imp_ne_self : cap NonQWInvolutiveBE.a (imp .b .a) ≠ .a := by
  decide

/-- Explicit evaluation of `imp b (cap b a)` vs `imp b a` in `NonQWInvolutiveBE`. -/
lemma imp_b_cap_b_a_ne : imp NonQWInvolutiveBE.b (cap .b .a) ≠ imp .b .a := by
  decide

/-- Explicit evaluation witness for failure of `(QW2)` in `NonQWInvolutiveBE`. -/
lemma imp_b_cap_a_cap_one_b_ne :
    imp NonQWInvolutiveBE.b (cap .a (cap .one .b)) ≠ cap (imp .b .a) (imp .b .one) := by
  decide

/-- Explicit evaluation witness for failure of prelinearity `(Prel)` in `NonQWInvolutiveBE`. -/
lemma cup_imp_a_b_ne_one :
    cup (imp NonQWInvolutiveBE.a .b) (imp .b .a) ≠ 1 := by
  decide

end NonQWInvolutiveBE

end ConcreteInstances

end
