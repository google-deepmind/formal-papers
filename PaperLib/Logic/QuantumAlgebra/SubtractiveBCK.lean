module

public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Subtractive BCK Algebras, Subalgebras, Ideals, and Quotients

This module formalizes BCK algebras in the subtractive $(X, \cdot, 0)$ convention of Imai and
Iséki, where $x \le y \iff x \cdot y = 0$ and $0$ is the least element, together with their
order-dual equivalence with implicational BCK algebras (`BCKAlgebra` on `Xᵒᵈ`), the derived meet
operation $x \wedge y := y \cdot (y \cdot x)$, commutative BCK algebras, homomorphisms (`BCKHom`),
subalgebras (`BCKSubalgebra`), ideals (`BCKIdeal`) and their Iséki–Tanaka elementwise
generation characterization, ideal congruences and quotient BCK algebras (`BCKIdeal.Quotient`),
direct products, poset-with-bottom BCK algebras, and Dudek's strict pseudo-commutator descent
lemma.

## Main declarations

- `SubtractiveBCKAlgebra`: BCK algebras $(X, \cdot, 0)$ satisfying (BCK1)–(BCK5) and
  $x \le y \iff x \cdot y = 0$.
- `SubtractiveBCKAlgebra.bckSub_self`, `SubtractiveBCKAlgebra.le_refl`,
  `SubtractiveBCKAlgebra.le_trans`, `SubtractiveBCKAlgebra.le_antisymm`,
  `SubtractiveBCKAlgebra.zero_le`, `SubtractiveBCKAlgebra.bckSub_zero`,
  `SubtractiveBCKAlgebra.bckSub_le_self`, `SubtractiveBCKAlgebra.bckSub_bckSub_le`,
  `SubtractiveBCKAlgebra.bckSub_left_comm`, `SubtractiveBCKAlgebra.bckSub_anti_left`,
  `SubtractiveBCKAlgebra.bckSub_mono_right`, `SubtractiveBCKAlgebra.bckSub_bckSub_bckSub`,
  `SubtractiveBCKAlgebra.bckSub_le_iff_bckSub_le`, `SubtractiveBCKAlgebra.toPartialOrder`,
  `SubtractiveBCKAlgebra.toOrderBot`: fundamental arithmetic and order calculus.
- `SubtractiveBCKAlgebra.toOrderDualBCKAlgebra`, `BCKAlgebra.toOrderDualSubtractiveBCKAlgebra`,
  `SubtractiveBCKAlgebra.equivOrderDualBCKAlgebra`,
  `BCKAlgebra.equivOrderDualSubtractiveBCKAlgebra`: order-dual equivalences between subtractive and
  implicational BCK algebras.
- `SubtractiveBCKAlgebra.bckMeet`, `SubtractiveBCKAlgebra.IsCommutative`,
  `SubtractiveBCKAlgebra.isCommutative_iff_forall_isGLB`: derived meet operation and
  characterization of commutative BCK algebras via greatest lower bounds.
- `BCKHom`: homomorphisms of subtractive BCK algebras.
- `BCKSubalgebra`: subalgebras of subtractive BCK algebras, their complete lattice structure,
  and generated subalgebras `BCKSubalgebra.closure`.
- `BCKIdeal`, `BCKIdeal.mem_closure_iff`, `BCKIdeal.Quotient`, `BCKIdeal.Quotient.lift`: ideals,
  the Iséki–Tanaka folded-subtraction generation characterization, ideal congruences, and the
  universal property of quotient BCK algebras.
- `Prod.instSubtractiveBCKAlgebra`, `Pi.instSubtractiveBCKAlgebra`,
  `OrderBot.toSubtractiveBCKAlgebra`: product BCK algebras and poset-with-least-element BCK
  algebras.
- `SubtractiveBCKAlgebra.bckSub_bckMeet_lt_of_ne_zero`: Dudek's strict descent inequality
  $(x \wedge y) \cdot (y \wedge x) < x$ for $x \ne 0$.

## References

* Meng & Jun (1994), BCK-Algebras, Kyung Moon Sa — standard textbook reference for subalgebras,
  ideals, quotients, and poset-with-bottom BCK-algebras.
* C. Matthew Evans, *Nilpotent BCK-algebras*, arXiv:2507.08976 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

/-- A *subtractive BCK algebra* $(X, \cdot, 0)$ with partial order $x \le y \iff x \cdot y = 0$,
axiomatized by (BCK1)–(BCK5). -/
class SubtractiveBCKAlgebra (X : Type*) extends Zero X, LE X where
  /-- Subtraction operation $\cdot$ of the BCK algebra. -/
  bckSub : X → X → X
  /-- (BCK1): $[(x \cdot y) \cdot (x \cdot z)] \cdot (z \cdot y) = 0$. -/
  bckSub_trans (x y z : X) : bckSub (bckSub (bckSub x y) (bckSub x z)) (bckSub z y) = 0
  /-- (BCK2): $[x \cdot (x \cdot y)] \cdot y = 0$. -/
  bckSub_bckSub_self (x y : X) : bckSub (bckSub x (bckSub x y)) y = 0
  /-- (BCK3): $x \cdot x = 0$. -/
  bckSub_self (x : X) : bckSub x x = 0
  /-- (BCK4): $0 \cdot x = 0$. -/
  zero_bckSub (x : X) : bckSub 0 x = 0
  /-- (BCK5): $x \cdot y = 0$ and $y \cdot x = 0$ imply $x = y$. -/
  bckSub_antisymm {x y : X} : bckSub x y = 0 → bckSub y x = 0 → x = y
  /-- Order characterization: $x \le y \iff x \cdot y = 0$. -/
  le_iff_bckSub_eq_zero (x y : X) : x ≤ y ↔ bckSub x y = 0

attribute [simp, grind =]
  SubtractiveBCKAlgebra.bckSub_trans
  SubtractiveBCKAlgebra.bckSub_bckSub_self
  SubtractiveBCKAlgebra.bckSub_self
  SubtractiveBCKAlgebra.zero_bckSub

namespace SubtractiveBCKAlgebra

/-- Extensionality for `SubtractiveBCKAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : SubtractiveBCKAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hsub : ∀ x y : X, @bckSub X A x y = @bckSub X B x y) : A = B := by
  cases A
  cases B
  dsimp only at h0 hsub
  rename_i zA leA subA _ _ _ _ _ lhA zB leB subB _ _ _ _ _ lhB
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  subst hz
  have hsubf : subA = subB := funext₂ hsub
  subst hsubf
  have hle : leA = leB := by
    cases leA; cases leB
    congr 1
    funext x y
    exact propext ((lhA x y).trans (lhB x y).symm)
  subst hle
  rfl

section BasicCalculus

variable {X : Type*} [SubtractiveBCKAlgebra X]

/-- Reflexivity of the BCK order: $x \le x$. -/
theorem le_refl (x : X) : x ≤ x :=
  (le_iff_bckSub_eq_zero x x).2 (bckSub_self x)

/-- Bottom element law for the BCK order: $0 \le x$. -/
theorem zero_le (x : X) : (0 : X) ≤ x :=
  (le_iff_bckSub_eq_zero 0 x).2 (zero_bckSub x)

/-- Antisymmetry of the BCK order: $x \le y$ and $y \le x$ imply $x = y$. -/
theorem le_antisymm {x y : X} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  bckSub_antisymm ((le_iff_bckSub_eq_zero x y).1 hxy) ((le_iff_bckSub_eq_zero y x).1 hyx)

/-- If $x \le 0$ in a subtractive BCK algebra, then $x = 0$. -/
theorem eq_zero_of_le_zero {x : X} (hx : x ≤ (0 : X)) : x = 0 :=
  le_antisymm hx (zero_le x)

/-- Characterization of $x \le 0$: $x \le 0 \iff x = 0$. -/
@[simp, grind =]
theorem le_zero_iff {x : X} : x ≤ (0 : X) ↔ x = 0 :=
  ⟨eq_zero_of_le_zero, fun h ↦ h ▸ le_refl (0 : X)⟩

/-- Right unit law: $x \cdot 0 = x$. -/
@[simp, grind =]
theorem bckSub_zero (x : X) : bckSub x 0 = x := by
  apply bckSub_antisymm
  · have h1 := bckSub_bckSub_self x x
    rw [bckSub_self] at h1
    exact h1
  · exact bckSub_antisymm (bckSub_bckSub_self x 0) (zero_bckSub _)

/-- Transitivity of the BCK order: $x \le y$ and $y \le z$ imply $x \le z$. -/
theorem le_trans {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [le_iff_bckSub_eq_zero] at hxy hyz ⊢
  have h := bckSub_trans x z y
  rw [hxy, hyz, bckSub_zero, bckSub_zero] at h
  exact h

/-- Monotonicity bound: $x \cdot y \le x$. -/
theorem bckSub_le_self (x y : X) : bckSub x y ≤ x := by
  rw [le_iff_bckSub_eq_zero]
  have h := bckSub_trans x y 0
  rw [bckSub_zero, zero_bckSub, bckSub_zero] at h
  exact h

/-- Nested subtraction bound: $x \cdot (x \cdot y) \le y$. -/
theorem bckSub_bckSub_le (x y : X) : bckSub x (bckSub x y) ≤ y :=
  (le_iff_bckSub_eq_zero _ _).2 (bckSub_bckSub_self x y)

/-- Antitonicity in the second argument: $x \le y \implies z \cdot y \le z \cdot x$. -/
theorem bckSub_anti_left {x y : X} (h : x ≤ y) (z : X) : bckSub z y ≤ bckSub z x := by
  rw [le_iff_bckSub_eq_zero] at h ⊢
  have htr := bckSub_trans z y x
  rw [h, bckSub_zero] at htr
  exact htr

/-- Triple subtraction identity: $x \cdot (x \cdot (x \cdot y)) = x \cdot y$. -/
@[simp, grind =]
theorem bckSub_bckSub_bckSub (x y : X) :
    bckSub x (bckSub x (bckSub x y)) = bckSub x y := by
  apply le_antisymm
  · exact bckSub_bckSub_le x (bckSub x y)
  · exact bckSub_anti_left (bckSub_bckSub_le x y) x

/-- Left commutation of subtraction: $(x \cdot y) \cdot z = (x \cdot z) \cdot y$. -/
theorem bckSub_left_comm (x y z : X) : bckSub (bckSub x y) z = bckSub (bckSub x z) y := by
  suffices key : ∀ a b c : X, bckSub (bckSub a b) c ≤ bckSub (bckSub a c) b from
    le_antisymm (key x y z) (key x z y)
  intro a b c
  have h1 : bckSub (bckSub a b) (bckSub a (bckSub a c)) ≤ bckSub (bckSub a c) b :=
    (le_iff_bckSub_eq_zero _ _).2 (bckSub_trans a b (bckSub a c))
  have h2 : bckSub (bckSub a b) c ≤ bckSub (bckSub a b) (bckSub a (bckSub a c)) :=
    bckSub_anti_left (bckSub_bckSub_le a c) (bckSub a b)
  exact le_trans h2 h1

/-- Monotonicity in the first argument: $x \le y \implies x \cdot z \le y \cdot z$. -/
theorem bckSub_mono_right {x y : X} (h : x ≤ y) (z : X) : bckSub x z ≤ bckSub y z := by
  rw [le_iff_bckSub_eq_zero] at h ⊢
  have htr := bckSub_trans x z y
  rw [bckSub_left_comm, h, bckSub_zero] at htr
  exact htr

/-- Exchange law: $x \cdot y \le z \iff x \cdot z \le y$. -/
theorem bckSub_le_iff_bckSub_le (x y z : X) : bckSub x y ≤ z ↔ bckSub x z ≤ y := by
  simp only [le_iff_bckSub_eq_zero, bckSub_left_comm]

end BasicCalculus

/-- Canonical `PartialOrder` induced by a `SubtractiveBCKAlgebra`. -/
@[instance_reducible]
def toPartialOrder (X : Type*) [SubtractiveBCKAlgebra X] : PartialOrder X where
  le := (· ≤ ·)
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm

/-- Canonical `OrderBot` induced by a `SubtractiveBCKAlgebra`. -/
@[instance_reducible]
def toOrderBot (X : Type*) [SubtractiveBCKAlgebra X] : OrderBot X where
  bot := 0
  bot_le := zero_le

section OrderDualEquiv

open OrderDual

/-- Order-dual conversion from a subtractive BCK algebra on `X` to an implicational `BCKAlgebra`
on `Xᵒᵈ`. -/
@[instance_reducible]
def toOrderDualBCKAlgebra (X : Type*) [A : SubtractiveBCKAlgebra X] : BCKAlgebra Xᵒᵈ where
  one := toDual (0 : X)
  le a b := ofDual b ≤ ofDual a
  bckImp a b := toDual (bckSub (ofDual b) (ofDual a))
  bckImp_trans a b c := congrArg toDual (by
    simp only [ofDual_toDual]
    exact @bckSub_trans X A (ofDual c) (ofDual a) (ofDual b))
  one_bckImp a := by
    change toDual (bckSub (ofDual a) (0 : X)) = a
    simp only [bckSub_zero, toDual_ofDual]
  bckImp_one a := congrArg toDual (zero_bckSub (ofDual a))
  bckImp_antisymm {a b} hab hba := by
    have h1 : bckSub (ofDual b) (ofDual a) = 0 := congrArg ofDual hab
    have h2 : bckSub (ofDual a) (ofDual b) = 0 := congrArg ofDual hba
    exact toDual.injective (@bckSub_antisymm X A _ _ h2 h1)
  le_iff_bckImp_eq_one a b := by
    change ofDual b ≤ ofDual a ↔ toDual (bckSub (ofDual b) (ofDual a)) = toDual (0 : X)
    rw [@le_iff_bckSub_eq_zero X A]
    exact toDual.injective.eq_iff.symm

end OrderDualEquiv

end SubtractiveBCKAlgebra

namespace BCKAlgebra

open OrderDual

/-- Order-dual conversion from an implicational `BCKAlgebra` on `X` to a
`SubtractiveBCKAlgebra` on `Xᵒᵈ`. -/
@[instance_reducible]
def toOrderDualSubtractiveBCKAlgebra (X : Type*) [A : BCKAlgebra X] :
    SubtractiveBCKAlgebra Xᵒᵈ where
  zero := toDual (1 : X)
  le a b := ofDual b ≤ ofDual a
  bckSub a b := toDual (bckImp (ofDual b) (ofDual a))
  bckSub_trans a b c := congrArg toDual (bckImp_trans (ofDual b) (ofDual c) (ofDual a))
  bckSub_bckSub_self a b := congrArg toDual (by
    rw [← @le_iff_bckImp_eq_one X A]
    exact le_bckImp_bckImp (ofDual b) (ofDual a))
  bckSub_self a := congrArg toDual (bckImp_self (ofDual a))
  zero_bckSub a := congrArg toDual (bckImp_one (ofDual a))
  bckSub_antisymm {a b} hab hba := by
    have h1 : bckImp (ofDual b) (ofDual a) = 1 := congrArg ofDual hab
    have h2 : bckImp (ofDual a) (ofDual b) = 1 := congrArg ofDual hba
    exact toDual.injective (@bckImp_antisymm X A _ _ h2 h1)
  le_iff_bckSub_eq_zero a b := by
    change ofDual b ≤ ofDual a ↔ toDual (bckImp (ofDual b) (ofDual a)) = toDual (1 : X)
    rw [@le_iff_bckImp_eq_one X A]
    exact toDual.injective.eq_iff.symm

end BCKAlgebra

namespace SubtractiveBCKAlgebra

open OrderDual

/-- Equivalence between `SubtractiveBCKAlgebra X` and `BCKAlgebra Xᵒᵈ`. -/
def equivOrderDualBCKAlgebra (X : Type*) : SubtractiveBCKAlgebra X ≃ BCKAlgebra Xᵒᵈ where
  toFun A := @toOrderDualBCKAlgebra X A
  invFun B :=
    { zero := ofDual (@One.one Xᵒᵈ B.toOne)
      le x y := @LE.le Xᵒᵈ B.toLE (toDual y) (toDual x)
      bckSub x y := ofDual (@BCKAlgebra.bckImp Xᵒᵈ B (toDual y) (toDual x))
      bckSub_trans x y z := congrArg ofDual
        (@BCKAlgebra.bckImp_trans Xᵒᵈ B (toDual y) (toDual z) (toDual x))
      bckSub_bckSub_self x y := congrArg ofDual (by
        simp only [toDual_ofDual]
        erw [← @BCKAlgebra.le_iff_bckImp_eq_one Xᵒᵈ B]
        exact @BCKAlgebra.le_bckImp_bckImp Xᵒᵈ B (toDual y) (toDual x))
      bckSub_self x := congrArg ofDual (@BCKAlgebra.bckImp_self Xᵒᵈ B (toDual x))
      zero_bckSub x := congrArg ofDual (@BCKAlgebra.bckImp_one Xᵒᵈ B (toDual x))
      bckSub_antisymm {x y} h1 h2 := toDual.injective
        (@BCKAlgebra.bckImp_antisymm Xᵒᵈ B (toDual x) (toDual y)
          (congrArg toDual h2) (congrArg toDual h1))
      le_iff_bckSub_eq_zero x y := by
        erw [@BCKAlgebra.le_iff_bckImp_eq_one Xᵒᵈ B]
        exact toDual.injective.eq_iff.symm }
  left_inv A := by
    apply SubtractiveBCKAlgebra.ext
    · exact ofDual_toDual _
    · intro x y; exact ofDual_toDual _
  right_inv B := by
    apply BCKAlgebra.ext
    · exact toDual_ofDual _
    · intro x y; exact toDual_ofDual _

/-- Equivalence between `BCKAlgebra X` and `SubtractiveBCKAlgebra Xᵒᵈ`. -/
def equivOrderDualSubtractiveBCKAlgebra (X : Type*) :
    BCKAlgebra X ≃ SubtractiveBCKAlgebra Xᵒᵈ where
  toFun A := @BCKAlgebra.toOrderDualSubtractiveBCKAlgebra X A
  invFun B :=
    { one := ofDual (@Zero.zero Xᵒᵈ B.toZero)
      le x y := @LE.le Xᵒᵈ B.toLE (toDual y) (toDual x)
      bckImp x y := ofDual (@bckSub Xᵒᵈ B (toDual y) (toDual x))
      bckImp_trans x y z := congrArg ofDual (by
        simp only [toDual_ofDual]
        exact @bckSub_trans Xᵒᵈ B (toDual z) (toDual x) (toDual y))
      one_bckImp x := by
        change ofDual (@bckSub Xᵒᵈ B (toDual x) (@Zero.zero Xᵒᵈ B.toZero)) = x
        erw [@bckSub_zero Xᵒᵈ B, ofDual_toDual]
      bckImp_one x := congrArg ofDual (@zero_bckSub Xᵒᵈ B (toDual x))
      bckImp_antisymm {x y} h1 h2 := toDual.injective
        (@bckSub_antisymm Xᵒᵈ B (toDual x) (toDual y)
          (congrArg toDual h2) (congrArg toDual h1))
      le_iff_bckImp_eq_one x y := by
        erw [@le_iff_bckSub_eq_zero Xᵒᵈ B]
        exact toDual.injective.eq_iff.symm }
  left_inv A := by
    apply BCKAlgebra.ext
    · exact ofDual_toDual _
    · intro x y; exact ofDual_toDual _
  right_inv B := by
    apply SubtractiveBCKAlgebra.ext
    · exact toDual_ofDual _
    · intro x y; exact toDual_ofDual _

section MeetAndCommutative

variable {X : Type*} [SubtractiveBCKAlgebra X]

/-- Derived meet operation $x \wedge y := y \cdot (y \cdot x)$ in a subtractive BCK algebra. -/
def bckMeet (x y : X) : X :=
  bckSub y (bckSub y x)

/-- Definition lemma for `bckMeet`. -/
theorem bckMeet_def (x y : X) : bckMeet x y = bckSub y (bckSub y x) := rfl

/-- Left lower bound: $x \wedge y \le x$. -/
theorem bckMeet_le_left (x y : X) : bckMeet x y ≤ x :=
  bckSub_bckSub_le y x

/-- Right lower bound: $x \wedge y \le y$. -/
theorem bckMeet_le_right (x y : X) : bckMeet x y ≤ y :=
  bckSub_le_self y (bckSub y x)

/-- Idempotence of derived meet: $x \wedge x = x$. -/
@[simp, grind =]
theorem bckMeet_self (x : X) : bckMeet x x = x := by
  simp only [bckMeet, bckSub_self, bckSub_zero]

/-- Left zero absorption of derived meet: $0 \wedge x = 0$. -/
@[simp, grind =]
theorem zero_bckMeet (x : X) : bckMeet 0 x = 0 := by
  simp only [bckMeet, bckSub_zero, bckSub_self]

/-- Right zero absorption of derived meet: $x \wedge 0 = 0$. -/
@[simp, grind =]
theorem bckMeet_zero (x : X) : bckMeet x 0 = 0 := by
  simp only [bckMeet, zero_bckSub]

/-- If $x \le y$, then $y \wedge x = x$. -/
theorem bckMeet_eq_right_of_le {x y : X} (h : x ≤ y) : bckMeet y x = x := by
  rw [bckMeet, (le_iff_bckSub_eq_zero x y).1 h, bckSub_zero]

end MeetAndCommutative

section Commutative

/-- A subtractive BCK algebra is *commutative* if $x \wedge y = y \wedge x$ for all $x, y$. -/
def IsCommutative (X : Type*) [SubtractiveBCKAlgebra X] : Prop :=
  ∀ x y : X, bckMeet x y = bckMeet y x

/-- Definition lemma for `IsCommutative`. -/
theorem isCommutative_def (X : Type*) [SubtractiveBCKAlgebra X] :
    IsCommutative X = ∀ x y : X, bckMeet x y = bckMeet y x := rfl

/-- Characterization of `IsCommutative`. -/
theorem isCommutative_iff (X : Type*) [SubtractiveBCKAlgebra X] :
    IsCommutative X ↔ ∀ x y : X, bckMeet x y = bckMeet y x := Iff.rfl

/-- A subtractive BCK algebra is commutative if and only if $x \wedge y$ is the greatest lower
bound of $\{x, y\}$ in the BCK partial order for all $x, y \in X$. -/
theorem isCommutative_iff_forall_isGLB (X : Type*) [SubtractiveBCKAlgebra X] :
    IsCommutative X ↔
      ∀ x y : X, @IsGLB X (toPartialOrder X).toLE {x, y} (bckMeet x y) := by
  constructor
  · intro hcomm x y
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hzx | hzy
      · rw [hzx]; exact bckMeet_le_left x y
      · rw [hzy]; exact bckMeet_le_right x y
    · intro z hz
      have hzx : z ≤ x := hz (by simp)
      have hzy : z ≤ y := hz (by simp)
      have hz1 : bckMeet z x = z := by
        rw [hcomm z x]
        exact bckMeet_eq_right_of_le hzx
      have hle : bckMeet z x ≤ bckMeet y x := by
        rw [bckMeet, bckMeet]
        exact bckSub_anti_left (bckSub_anti_left hzy x) x
      rw [hz1, hcomm y x] at hle
      exact hle
  · intro hglb x y
    apply le_antisymm
    · exact (hglb y x).2 (by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hzy | hzx
        · rw [hzy]; exact bckMeet_le_right x y
        · rw [hzx]; exact bckMeet_le_left x y)
    · exact (hglb x y).2 (by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hzx | hzy
        · rw [hzx]; exact bckMeet_le_right y x
        · rw [hzy]; exact bckMeet_le_left y x)

/-- Dudek's strict pseudo-commutator descent inequality: if $x \ne 0$, then
$(x \wedge y) \cdot (y \wedge x) < x$ in the BCK partial order. -/
theorem bckSub_bckMeet_lt_of_ne_zero {X : Type*} [SubtractiveBCKAlgebra X] {x : X} (hx : x ≠ 0)
    (y : X) :
    @LT.lt X (toPartialOrder X).toLT (bckSub (bckMeet x y) (bckMeet y x)) x := by
  have hle : bckSub (bckMeet x y) (bckMeet y x) ≤ x :=
    le_trans (bckSub_le_self _ _) (bckMeet_le_left x y)
  refine @lt_of_le_of_ne X (toPartialOrder X) _ _ hle fun heq ↦ hx ?_
  have h1 : x ≤ bckMeet x y := by
    conv_lhs => rw [← heq]
    exact @bckSub_le_self X _ (bckMeet x y) (bckMeet y x)
  have h2 : x ≤ y := le_trans h1 (bckMeet_le_right x y)
  have heq1 : bckMeet x y = x := le_antisymm (bckMeet_le_left x y) h1
  have heq2 : bckMeet y x = x := bckMeet_eq_right_of_le h2
  rw [← heq, heq1, heq2, bckSub_self]

end Commutative

end SubtractiveBCKAlgebra

end

@[expose] public section

open SubtractiveBCKAlgebra

/-- Homomorphism of subtractive BCK algebras preserving $\cdot$ and $0$. -/
structure BCKHom (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B] where
  /-- Underlying function of the BCK homomorphism. -/
  toFun : A → B
  /-- Preservation of the zero element. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of the subtraction operation. -/
  map_bckSub' (x y : A) : toFun (bckSub x y) = bckSub (toFun x) (toFun y)

namespace BCKHom

section API

variable {A B C : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
  [SubtractiveBCKAlgebra C]

instance : FunLike (BCKHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for BCK homomorphisms. -/
@[ext]
theorem ext {f g : BCKHom A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Preservation of `0` under a BCK homomorphism. -/
@[simp, grind =]
theorem map_zero (f : BCKHom A B) : f 0 = 0 :=
  f.map_zero'

/-- Preservation of `bckSub` under a BCK homomorphism. -/
@[simp, grind =]
theorem map_bckSub (f : BCKHom A B) (x y : A) : f (bckSub x y) = bckSub (f x) (f y) :=
  f.map_bckSub' x y

/-- Preservation of `bckMeet` under a BCK homomorphism. -/
@[simp, grind =]
theorem map_bckMeet (f : BCKHom A B) (x y : A) : f (bckMeet x y) = bckMeet (f x) (f y) := by
  simp only [bckMeet, map_bckSub]

/-- Monotonicity of a BCK homomorphism. -/
theorem map_le (f : BCKHom A B) {x y : A} (h : x ≤ y) : f x ≤ f y := by
  rw [le_iff_bckSub_eq_zero] at h ⊢
  rw [← map_bckSub, h, map_zero]

/-- Identity BCK homomorphism. -/
def id (X : Type*) [SubtractiveBCKAlgebra X] : BCKHom X X where
  toFun x := x
  map_zero' := rfl
  map_bckSub' _ _ := rfl

@[simp]
theorem id_apply (x : A) : id A x = x := rfl

/-- Composition of BCK homomorphisms. -/
def comp (g : BCKHom B C) (f : BCKHom A B) : BCKHom A C where
  toFun x := g (f x)
  map_zero' := by simp only [map_zero]
  map_bckSub' x y := by simp only [map_bckSub]

@[simp]
theorem comp_apply (g : BCKHom B C) (f : BCKHom A B) (x : A) : comp g f x = g (f x) := rfl

/-- Surjective homomorphic images of commutative BCK algebras are commutative. -/
theorem isCommutative_of_surjective (f : BCKHom A B) (hf : Function.Surjective f)
    (hA : IsCommutative A) : IsCommutative B := by
  intro y₁ y₂
  rcases hf y₁ with ⟨x₁, rfl⟩
  rcases hf y₂ with ⟨x₂, rfl⟩
  rw [← map_bckMeet, hA x₁ x₂, map_bckMeet]

end API

end BCKHom

/-- A *subalgebra* of a subtractive BCK algebra $A$: a subset containing $0$ and closed under
`bckSub`. -/
structure BCKSubalgebra (A : Type*) [SubtractiveBCKAlgebra A] where
  /-- Carrier set of the subalgebra. -/
  carrier : Set A
  /-- Membership of $0$. -/
  zero_mem' : (0 : A) ∈ carrier
  /-- Closure under `bckSub`. -/
  bckSub_mem' {x y : A} : x ∈ carrier → y ∈ carrier → bckSub x y ∈ carrier

namespace BCKSubalgebra

section Basic

variable {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]

instance : SetLike (BCKSubalgebra A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Extensionality for BCK subalgebras. -/
@[ext]
theorem ext {S T : BCKSubalgebra A} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- Membership of `0` in a subalgebra. -/
@[simp]
theorem zero_mem (S : BCKSubalgebra A) : (0 : A) ∈ S :=
  S.zero_mem'

/-- Closure of a subalgebra under `bckSub`. -/
theorem bckSub_mem (S : BCKSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    bckSub x y ∈ S :=
  S.bckSub_mem' hx hy

/-- Closure of a subalgebra under `bckMeet`. -/
theorem bckMeet_mem (S : BCKSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    bckMeet x y ∈ S :=
  S.bckSub_mem hy (S.bckSub_mem hy hx)

/-- Induced `SubtractiveBCKAlgebra` structure on a subalgebra `S`. -/
instance instSubtractiveBCKAlgebra (S : BCKSubalgebra A) : SubtractiveBCKAlgebra S where
  zero := ⟨0, S.zero_mem⟩
  le x y := (x : A) ≤ (y : A)
  bckSub x y := ⟨bckSub (x : A) (y : A), S.bckSub_mem x.property y.property⟩
  bckSub_trans x y z := Subtype.ext (bckSub_trans (x : A) (y : A) (z : A))
  bckSub_bckSub_self x y := Subtype.ext (bckSub_bckSub_self (x : A) (y : A))
  bckSub_self x := Subtype.ext (bckSub_self (x : A))
  zero_bckSub x := Subtype.ext (zero_bckSub (x : A))
  bckSub_antisymm h1 h2 := Subtype.ext
    (bckSub_antisymm (congrArg Subtype.val h1) (congrArg Subtype.val h2))
  le_iff_bckSub_eq_zero x y := by
    change (x : A) ≤ (y : A) ↔ (⟨bckSub (x : A) (y : A), _⟩ : S) = ⟨0, _⟩
    rw [le_iff_bckSub_eq_zero, Subtype.mk.injEq]

/-- Canonical inclusion homomorphism from a subalgebra `S` into `A`. -/
def subtype (S : BCKSubalgebra A) : BCKHom S A where
  toFun x := x
  map_zero' := rfl
  map_bckSub' _ _ := rfl

@[simp]
theorem subtype_apply (S : BCKSubalgebra A) (x : S) : S.subtype x = x := rfl

instance instInfSet : InfSet (BCKSubalgebra A) where
  sInf 𝒮 :=
    { carrier := ⋂ S ∈ 𝒮, (S : Set A)
      zero_mem' := Set.mem_iInter₂.2 fun S _ ↦ S.zero_mem
      bckSub_mem' hx hy := Set.mem_iInter₂.2 fun S hS ↦
        S.bckSub_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS) }

@[simp]
theorem mem_sInf {𝒮 : Set (BCKSubalgebra A)} {x : A} :
    x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := Set.mem_iInter₂

instance instPartialOrder : PartialOrder (BCKSubalgebra A) where
  le S T := (S : Set A) ⊆ T
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := SetLike.coe_injective (Set.Subset.antisymm h1 h2)

theorem le_def {S T : BCKSubalgebra A} : S ≤ T ↔ (S : Set A) ⊆ T := Iff.rfl

instance instSupSet : SupSet (BCKSubalgebra A) where
  sSup 𝒮 := sInf {T : BCKSubalgebra A | ∀ S ∈ 𝒮, S ≤ T}

instance instTop : Top (BCKSubalgebra A) where
  top :=
    { carrier := Set.univ
      zero_mem' := Set.mem_univ 0
      bckSub_mem' _ _ := Set.mem_univ _ }

instance instBot : Bot (BCKSubalgebra A) where
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      bckSub_mem' hx hy := by
        rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, bckSub_self] }

instance instMin : Min (BCKSubalgebra A) where
  min S₁ S₂ :=
    { carrier := S₁ ∩ S₂
      zero_mem' := ⟨S₁.zero_mem, S₂.zero_mem⟩
      bckSub_mem' hx hy := ⟨S₁.bckSub_mem hx.1 hy.1, S₂.bckSub_mem hx.2 hy.2⟩ }

@[simp]
theorem mem_top (x : A) : x ∈ (⊤ : BCKSubalgebra A) := Set.mem_univ x

@[simp]
theorem mem_bot {x : A} : x ∈ (⊥ : BCKSubalgebra A) ↔ x = 0 := Set.mem_singleton_iff

@[simp]
theorem mem_inf {S T : BCKSubalgebra A} {x : A} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

instance instCompleteLattice : CompleteLattice (BCKSubalgebra A) where
  sup S₁ S₂ := sInf {T : BCKSubalgebra A | S₁ ≤ T ∧ S₂ ≤ T}
  inf := (· ⊓ ·)
  sSup := sSup
  sInf := sInf
  top := ⊤
  bot := ⊥
  le_sup_left _ _ _ hx := mem_sInf.2 fun _ hT ↦ hT.1 hx
  le_sup_right _ _ _ hx := mem_sInf.2 fun _ hT ↦ hT.2 hx
  sup_le _ _ T h₁ h₂ _ hx := mem_sInf.1 hx T ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := Set.mem_univ _
  bot_le S x hx := by
    change x ∈ ({0} : Set A) at hx
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ S.zero_mem
  isLUB_sSup _ :=
    ⟨fun S hS _ hx ↦ mem_sInf.2 fun _ hT ↦ hT S hS hx,
      fun T hT _ hx ↦ mem_sInf.1 hx T hT⟩
  isGLB_sInf _ :=
    ⟨fun S hS _ hx ↦ mem_sInf.1 hx S hS,
      fun _ hT _ hx ↦ mem_sInf.2 fun _ hS ↦ hT hS hx⟩

/-- Inductive closure predicate for the subalgebra generated by `S : Set A`. -/
inductive ClosureMem (S : Set A) : A → Prop
  | basic {x : A} (hx : x ∈ S) : ClosureMem S x
  | zero : ClosureMem S 0
  | bckSub {x y : A} : ClosureMem S x → ClosureMem S y → ClosureMem S (bckSub x y)

/-- Subalgebra generated by a subset `S : Set A`. -/
def closure (S : Set A) : BCKSubalgebra A where
  carrier := {x | ClosureMem S x}
  zero_mem' := ClosureMem.zero
  bckSub_mem' hx hy := ClosureMem.bckSub hx hy

/-- Membership in `closure S` is equivalent to inductive generation `ClosureMem S`. -/
theorem mem_closure_iff {S : Set A} {x : A} : x ∈ closure S ↔ ClosureMem S x := Iff.rfl

/-- Every element of `S` belongs to `closure S`. -/
theorem subset_closure {S : Set A} : S ⊆ (closure S : Set A) :=
  fun _ hx ↦ ClosureMem.basic hx

/-- `closure S` is the least subalgebra containing `S`. -/
theorem closure_le {S : Set A} {T : BCKSubalgebra A} (h : S ⊆ (T : Set A)) : closure S ≤ T := by
  intro x hx
  induction hx with
  | basic hx => exact h hx
  | zero => exact T.zero_mem
  | bckSub _ _ ihx ihy => exact T.bckSub_mem ihx ihy

/-- Monotonicity of `closure`. -/
theorem closure_mono {S T : Set A} (h : S ⊆ T) : closure S ≤ closure T :=
  closure_le (h.trans subset_closure)

/-- Image of a subalgebra under a BCK homomorphism. -/
def map (f : BCKHom A B) (S : BCKSubalgebra A) : BCKSubalgebra B where
  carrier := f '' S
  zero_mem' := ⟨0, S.zero_mem, f.map_zero⟩
  bckSub_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨bckSub x y, S.bckSub_mem hx hy, f.map_bckSub x y⟩

@[simp]
theorem mem_map {f : BCKHom A B} {S : BCKSubalgebra A} {y : B} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

/-- Preimage of a subalgebra under a BCK homomorphism. -/
def comap (f : BCKHom A B) (T : BCKSubalgebra B) : BCKSubalgebra A where
  carrier := f ⁻¹' T
  zero_mem' := by
    change f 0 ∈ T
    rw [f.map_zero]
    exact T.zero_mem
  bckSub_mem' hx hy := by
    change f (bckSub _ _) ∈ T
    rw [f.map_bckSub]
    exact T.bckSub_mem hx hy

@[simp]
theorem mem_comap {f : BCKHom A B} {T : BCKSubalgebra B} {x : A} :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

end Basic

end BCKSubalgebra

/-- An *ideal* of a subtractive BCK algebra $A$: a subset containing $0$ such that
$x \cdot y \in I$ and $y \in I$ imply $x \in I$. -/
structure BCKIdeal (A : Type*) [SubtractiveBCKAlgebra A] where
  /-- Carrier set of the ideal. -/
  carrier : Set A
  /-- Membership of $0$. -/
  zero_mem' : (0 : A) ∈ carrier
  /-- Ideal closure: $x \cdot y \in I$ and $y \in I$ imply $x \in I$. -/
  mem_of_bckSub_mem' {x y : A} : bckSub x y ∈ carrier → y ∈ carrier → x ∈ carrier

namespace BCKIdeal

section Basic

variable {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]

instance : SetLike (BCKIdeal A) A where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Extensionality for BCK ideals. -/
@[ext]
theorem ext {I J : BCKIdeal A} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- Membership of `0` in an ideal. -/
@[simp]
theorem zero_mem (I : BCKIdeal A) : (0 : A) ∈ I :=
  I.zero_mem'

/-- Ideal closure property: $x \cdot y \in I$ and $y \in I$ imply $x \in I$. -/
theorem mem_of_bckSub_mem (I : BCKIdeal A) {x y : A} (hxy : bckSub x y ∈ I) (hy : y ∈ I) :
    x ∈ I :=
  I.mem_of_bckSub_mem' hxy hy

/-- Every BCK ideal is downward closed: $x \le y$ and $y \in I$ imply $x \in I$. -/
theorem mem_of_le (I : BCKIdeal A) {x y : A} (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  I.mem_of_bckSub_mem ((le_iff_bckSub_eq_zero x y).1 hxy ▸ I.zero_mem) hy

/-- Every BCK ideal is closed under `bckSub`. -/
theorem bckSub_mem (I : BCKIdeal A) {x y : A} (hx : x ∈ I) (_hy : y ∈ I) : bckSub x y ∈ I :=
  I.mem_of_le (bckSub_le_self x y) hx

/-- Coercion of a BCK ideal to a BCK subalgebra. -/
def toBCKSubalgebra (I : BCKIdeal A) : BCKSubalgebra A where
  carrier := I
  zero_mem' := I.zero_mem
  bckSub_mem' hx hy := I.bckSub_mem hx hy

@[simp]
theorem mem_toBCKSubalgebra {I : BCKIdeal A} {x : A} : x ∈ I.toBCKSubalgebra ↔ x ∈ I := Iff.rfl

instance instInfSet : InfSet (BCKIdeal A) where
  sInf ℐ :=
    { carrier := ⋂ I ∈ ℐ, (I : Set A)
      zero_mem' := Set.mem_iInter₂.2 fun I _ ↦ I.zero_mem
      mem_of_bckSub_mem' hxy hy := Set.mem_iInter₂.2 fun I hI ↦
        I.mem_of_bckSub_mem (Set.mem_iInter₂.1 hxy I hI) (Set.mem_iInter₂.1 hy I hI) }

@[simp]
theorem mem_sInf {ℐ : Set (BCKIdeal A)} {x : A} : x ∈ sInf ℐ ↔ ∀ I ∈ ℐ, x ∈ I := Set.mem_iInter₂

instance instPartialOrder : PartialOrder (BCKIdeal A) where
  le I J := (I : Set A) ⊆ J
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := SetLike.coe_injective (Set.Subset.antisymm h1 h2)

theorem le_def {I J : BCKIdeal A} : I ≤ J ↔ (I : Set A) ⊆ J := Iff.rfl

instance instSupSet : SupSet (BCKIdeal A) where
  sSup ℐ := sInf {J : BCKIdeal A | ∀ I ∈ ℐ, I ≤ J}

instance instTop : Top (BCKIdeal A) where
  top :=
    { carrier := Set.univ
      zero_mem' := Set.mem_univ 0
      mem_of_bckSub_mem' _ _ := Set.mem_univ _ }

instance instBot : Bot (BCKIdeal A) where
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      mem_of_bckSub_mem' hxy hy := by
        rw [Set.mem_singleton_iff] at hxy hy ⊢
        rw [hy, bckSub_zero] at hxy
        exact hxy }

instance instMin : Min (BCKIdeal A) where
  min I₁ I₂ :=
    { carrier := I₁ ∩ I₂
      zero_mem' := ⟨I₁.zero_mem, I₂.zero_mem⟩
      mem_of_bckSub_mem' hxy hy :=
        ⟨I₁.mem_of_bckSub_mem hxy.1 hy.1, I₂.mem_of_bckSub_mem hxy.2 hy.2⟩ }

@[simp]
theorem mem_top (x : A) : x ∈ (⊤ : BCKIdeal A) := Set.mem_univ x

@[simp]
theorem mem_bot {x : A} : x ∈ (⊥ : BCKIdeal A) ↔ x = 0 := Set.mem_singleton_iff

@[simp]
theorem mem_inf {I J : BCKIdeal A} {x : A} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

instance instCompleteLattice : CompleteLattice (BCKIdeal A) where
  sup I₁ I₂ := sInf {J : BCKIdeal A | I₁ ≤ J ∧ I₂ ≤ J}
  inf := (· ⊓ ·)
  sSup := sSup
  sInf := sInf
  top := ⊤
  bot := ⊥
  le_sup_left _ _ _ hx := mem_sInf.2 fun _ hJ ↦ hJ.1 hx
  le_sup_right _ _ _ hx := mem_sInf.2 fun _ hJ ↦ hJ.2 hx
  sup_le _ _ J h₁ h₂ _ hx := mem_sInf.1 hx J ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := Set.mem_univ _
  bot_le I x hx := by
    change x ∈ ({0} : Set A) at hx
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ I.zero_mem
  isLUB_sSup _ :=
    ⟨fun I hI _ hx ↦ mem_sInf.2 fun _ hJ ↦ hJ I hI hx,
      fun J hJ _ hx ↦ mem_sInf.1 hx J hJ⟩
  isGLB_sInf _ :=
    ⟨fun I hI _ hx ↦ mem_sInf.1 hx I hI,
      fun _ hJ _ hx ↦ mem_sInf.2 fun _ hI ↦ hJ hI hx⟩

/-- Iséki–Tanaka folded-subtraction membership predicate for the ideal generated by `S`. -/
def IdealGenMem (S : Set A) (x : A) : Prop :=
  ∃ l : List A, (∀ s ∈ l, s ∈ S) ∧ l.foldl bckSub x = 0

private lemma foldl_bckSub_le_self (x : A) (l : List A) : l.foldl bckSub x ≤ x := by
  induction l generalizing x with
  | nil => exact SubtractiveBCKAlgebra.le_refl x
  | cons s tl ih =>
    simp only [List.foldl_cons]
    exact SubtractiveBCKAlgebra.le_trans (ih (bckSub x s)) (bckSub_le_self x s)

private lemma foldl_bckSub_mono {x y : A} (hxy : x ≤ y) (l : List A) :
    l.foldl bckSub x ≤ l.foldl bckSub y := by
  induction l generalizing x y with
  | nil => exact hxy
  | cons s tl ih =>
    simp only [List.foldl_cons]
    exact ih (bckSub_mono_right hxy s)

private lemma foldl_bckSub_bckSub (x y : A) (l : List A) :
    l.foldl bckSub (bckSub x y) = bckSub (l.foldl bckSub x) y := by
  induction l generalizing x y with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.foldl_cons]
    rw [bckSub_left_comm x y s]
    exact ih (bckSub x s) y

/-- Ideal generated by a subset `S : Set A`, defined via Iséki–Tanaka folded subtractions. -/
def closure (S : Set A) : BCKIdeal A where
  carrier := {x | IdealGenMem S x}
  zero_mem' := ⟨[], by simp, rfl⟩
  mem_of_bckSub_mem' := by
    rintro x y ⟨l₁, hl₁, h1⟩ ⟨l₂, hl₂, h2⟩
    refine ⟨l₁ ++ l₂, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with h | h
      · exact hl₁ s h
      · exact hl₂ s h
    · rw [List.foldl_append]
      rw [foldl_bckSub_bckSub] at h1
      have h0 : l₁.foldl bckSub x ≤ y := (le_iff_bckSub_eq_zero _ _).2 h1
      have hfin := foldl_bckSub_mono h0 l₂
      rw [h2, SubtractiveBCKAlgebra.le_zero_iff] at hfin
      exact hfin

/-- Iséki–Tanaka elementwise characterization of the generated ideal `(S]`. -/
theorem mem_closure_iff {S : Set A} {x : A} :
    x ∈ closure S ↔ ∃ l : List A, (∀ s ∈ l, s ∈ S) ∧ l.foldl bckSub x = 0 := Iff.rfl

/-- Every element of `S` belongs to `closure S`. -/
theorem subset_closure {S : Set A} : S ⊆ (closure S : Set A) := by
  intro s hs
  refine ⟨[s], ?_, ?_⟩
  · intro t ht
    rw [List.mem_singleton] at ht
    exact ht ▸ hs
  · simp only [List.foldl_cons, bckSub_self, List.foldl_nil]

/-- `closure S` is the least ideal containing `S`. -/
theorem closure_le {S : Set A} {I : BCKIdeal A} (h : S ⊆ (I : Set A)) : closure S ≤ I := by
  rintro x ⟨l, hl, hfold⟩
  induction l generalizing x with
  | nil =>
    simp only [List.foldl_nil] at hfold
    exact hfold ▸ I.zero_mem
  | cons s tl ih =>
    simp only [List.foldl_cons] at hfold
    have hxs : bckSub x s ∈ I :=
      ih (fun t ht ↦ hl t (List.mem_cons_of_mem s ht)) hfold
    exact I.mem_of_bckSub_mem hxs (h (hl s List.mem_cons_self))

/-- Monotonicity of `BCKIdeal.closure`. -/
theorem closure_mono {S T : Set A} (h : S ⊆ T) : closure S ≤ closure T :=
  closure_le (h.trans subset_closure)

/-- Kernel ideal $\{x \in A \mid f(x) = 0\}$ of a BCK homomorphism. -/
def ker (f : BCKHom A B) : BCKIdeal A where
  carrier := {x | f x = 0}
  zero_mem' := f.map_zero
  mem_of_bckSub_mem' {x y} hxy hy := by
    change f (bckSub x y) = 0 at hxy
    change f y = 0 at hy
    change f x = 0
    rw [f.map_bckSub, hy, bckSub_zero] at hxy
    exact hxy

@[simp]
theorem mem_ker {f : BCKHom A B} {x : A} : x ∈ ker f ↔ f x = 0 := Iff.rfl

/-- Equivalence relation $x \sim_I y \iff x \cdot y \in I \land y \cdot x \in I$ induced by an
ideal `I`. -/
def congr (I : BCKIdeal A) : Setoid A where
  r x y := bckSub x y ∈ I ∧ bckSub y x ∈ I
  iseqv :=
    { refl x := ⟨bckSub_self x ▸ I.zero_mem, bckSub_self x ▸ I.zero_mem⟩
      symm h := ⟨h.2, h.1⟩
      trans {x y z} hxy hyz := by
        refine ⟨?_, ?_⟩
        · have h1 : bckSub (bckSub x z) (bckSub x y) ≤ bckSub y z :=
            (le_iff_bckSub_eq_zero _ _).2 (bckSub_trans x z y)
          exact I.mem_of_bckSub_mem (I.mem_of_le h1 hyz.1) hxy.1
        · have h1 : bckSub (bckSub z x) (bckSub z y) ≤ bckSub y x :=
            (le_iff_bckSub_eq_zero _ _).2 (bckSub_trans z x y)
          exact I.mem_of_bckSub_mem (I.mem_of_le h1 hxy.2) hyz.2 }

/-- Quotient BCK algebra $A / I$ modulo an ideal $I$. -/
abbrev Quotient (I : BCKIdeal A) : Type _ :=
  _root_.Quotient (congr I)

namespace Quotient

/-- Canonical quotient map $A \to A / I$. -/
def mkVal (I : BCKIdeal A) (x : A) : Quotient I :=
  _root_.Quotient.mk (congr I) x

theorem bckSub_congr (I : BCKIdeal A) {x₁ x₂ y₁ y₂ : A}
    (hx : (congr I).r x₁ x₂) (hy : (congr I).r y₁ y₂) :
    (congr I).r (bckSub x₁ y₁) (bckSub x₂ y₂) := by
  suffices half : ∀ a₁ a₂ b₁ b₂ : A,
      (congr I).r a₁ a₂ → (congr I).r b₁ b₂ → bckSub (bckSub a₁ b₁) (bckSub a₂ b₂) ∈ I from
    ⟨half x₁ x₂ y₁ y₂ hx hy, half x₂ x₁ y₂ y₁ hx.symm hy.symm⟩
  intro a₁ a₂ b₁ b₂ ha hb
  have h1 : bckSub (bckSub a₁ b₁) (bckSub a₂ b₁) ≤ bckSub a₁ a₂ := by
    rw [le_iff_bckSub_eq_zero, bckSub_left_comm]
    exact bckSub_trans a₁ b₁ a₂
  have h2 : bckSub (bckSub a₂ b₁) (bckSub a₂ b₂) ≤ bckSub b₂ b₁ :=
    (le_iff_bckSub_eq_zero _ _).2 (bckSub_trans a₂ b₁ b₂)
  have m1 : bckSub (bckSub a₁ b₁) (bckSub a₂ b₁) ∈ I := I.mem_of_le h1 ha.1
  have m2 : bckSub (bckSub a₂ b₁) (bckSub a₂ b₂) ∈ I := I.mem_of_le h2 hb.2
  have h3 : bckSub (bckSub (bckSub a₁ b₁) (bckSub a₂ b₂))
      (bckSub (bckSub a₁ b₁) (bckSub a₂ b₁)) ≤ bckSub (bckSub a₂ b₁) (bckSub a₂ b₂) :=
    (le_iff_bckSub_eq_zero _ _).2 (bckSub_trans (bckSub a₁ b₁) (bckSub a₂ b₂) (bckSub a₂ b₁))
  exact I.mem_of_bckSub_mem (I.mem_of_le h3 m2) m1

/-- Subtractive BCK algebra structure on the quotient `A / I` (Iséki–Tanaka 1978). -/
instance instSubtractiveBCKAlgebra (I : BCKIdeal A) : SubtractiveBCKAlgebra (Quotient I) where
  zero := mkVal I 0
  le := _root_.Quotient.lift₂ (fun x y ↦ bckSub x y ∈ I) fun x₁ y₁ x₂ y₂ hx hy ↦ propext ⟨
    fun h ↦ I.mem_of_bckSub_mem (bckSub_congr I hx hy).2 h,
    fun h ↦ I.mem_of_bckSub_mem (bckSub_congr I hx hy).1 h⟩
  bckSub := _root_.Quotient.map₂ bckSub fun _ _ hx _ _ hy ↦ bckSub_congr I hx hy
  bckSub_trans q₁ q₂ q₃ := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
    _root_.Quotient.sound (by rw [bckSub_trans]; exact (congr I).refl 0)
  bckSub_bckSub_self q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    _root_.Quotient.sound (by rw [bckSub_bckSub_self]; exact (congr I).refl 0)
  bckSub_self q := _root_.Quotient.inductionOn q fun x ↦
    _root_.Quotient.sound (by rw [bckSub_self]; exact (congr I).refl 0)
  zero_bckSub q := _root_.Quotient.inductionOn q fun x ↦
    _root_.Quotient.sound (by rw [zero_bckSub]; exact (congr I).refl 0)
  bckSub_antisymm {q₁ q₂} := _root_.Quotient.inductionOn₂ q₁ q₂ fun x y h1 h2 ↦ by
    have h1' : bckSub (bckSub x y) 0 ∈ I ∧ bckSub 0 (bckSub x y) ∈ I :=
      (@_root_.Quotient.eq A (congr I) (bckSub x y) 0).1 h1
    have h2' : bckSub (bckSub y x) 0 ∈ I ∧ bckSub 0 (bckSub y x) ∈ I :=
      (@_root_.Quotient.eq A (congr I) (bckSub y x) 0).1 h2
    rw [bckSub_zero] at h1' h2'
    exact _root_.Quotient.sound ⟨h1'.1, h2'.1⟩
  le_iff_bckSub_eq_zero q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
    change bckSub x y ∈ I ↔ mkVal I (bckSub x y) = mkVal I 0
    rw [mkVal, mkVal, @_root_.Quotient.eq A (congr I)]
    change bckSub x y ∈ I ↔ bckSub (bckSub x y) 0 ∈ I ∧ bckSub 0 (bckSub x y) ∈ I
    simp only [bckSub_zero, zero_bckSub, I.zero_mem, and_true]

/-- Canonical quotient homomorphism $\pi_I : A \to A / I$. -/
def mk (I : BCKIdeal A) : BCKHom A (Quotient I) where
  toFun := mkVal I
  map_zero' := rfl
  map_bckSub' _ _ := rfl

@[simp]
theorem mk_apply (I : BCKIdeal A) (x : A) : mk I x = mkVal I x := rfl

theorem mk_surjective (I : BCKIdeal A) : Function.Surjective (mk I) :=
  _root_.Quotient.mk_surjective

theorem mk_eq_zero_iff (I : BCKIdeal A) (x : A) : mk I x = 0 ↔ x ∈ I := by
  change mkVal I x = mkVal I 0 ↔ x ∈ I
  rw [mkVal, mkVal, @_root_.Quotient.eq A (congr I)]
  change bckSub x 0 ∈ I ∧ bckSub 0 x ∈ I ↔ x ∈ I
  simp only [bckSub_zero, zero_bckSub, I.zero_mem, and_true]

theorem mk_eq_mk_iff (I : BCKIdeal A) (x y : A) :
    mk I x = mk I y ↔ bckSub x y ∈ I ∧ bckSub y x ∈ I :=
  @_root_.Quotient.eq A (congr I) x y

/-- Universal property of quotient BCK algebras (Iséki–Tanaka 1978, Theorem 15): any BCK
homomorphism $\varphi : A \to B$ whose kernel contains $I$ factors uniquely through $A / I$. -/
def lift (I : BCKIdeal A) (φ : BCKHom A B) (hI : I ≤ ker φ) :
    BCKHom (Quotient I) B where
  toFun := _root_.Quotient.lift φ fun x y hxy ↦ by
    apply bckSub_antisymm
    · rw [← φ.map_bckSub]
      exact hI hxy.1
    · rw [← φ.map_bckSub]
      exact hI hxy.2
  map_zero' := φ.map_zero
  map_bckSub' q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun x y ↦ φ.map_bckSub x y

theorem lift_mk (I : BCKIdeal A) (φ : BCKHom A B) (hI : I ≤ ker φ) (x : A) :
    lift I φ hI (mk I x) = φ x := rfl

theorem lift_unique (I : BCKIdeal A) (φ : BCKHom A B) (hI : I ≤ ker φ)
    (ψ : BCKHom (Quotient I) B) (hψ : ∀ x, ψ (mk I x) = φ x) :
    ψ = lift I φ hI := by
  ext q
  rcases mk_surjective I q with ⟨x, rfl⟩
  exact hψ x

end Quotient

end Basic

end BCKIdeal

section ProductsAndPosets

/-- Direct product of two subtractive BCK algebras. -/
instance Prod.instSubtractiveBCKAlgebra (A B : Type*) [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra B] : SubtractiveBCKAlgebra (A × B) where
  zero := (0, 0)
  le p q := p.1 ≤ q.1 ∧ p.2 ≤ q.2
  bckSub p q := (bckSub p.1 q.1, bckSub p.2 q.2)
  bckSub_trans p q r := Prod.ext (bckSub_trans p.1 q.1 r.1) (bckSub_trans p.2 q.2 r.2)
  bckSub_bckSub_self p q := Prod.ext (bckSub_bckSub_self p.1 q.1) (bckSub_bckSub_self p.2 q.2)
  bckSub_self p := Prod.ext (bckSub_self p.1) (bckSub_self p.2)
  zero_bckSub p := Prod.ext (zero_bckSub p.1) (zero_bckSub p.2)
  bckSub_antisymm h1 h2 := Prod.ext
    (bckSub_antisymm (congrArg Prod.fst h1) (congrArg Prod.fst h2))
    (bckSub_antisymm (congrArg Prod.snd h1) (congrArg Prod.snd h2))
  le_iff_bckSub_eq_zero p q := by
    change p.1 ≤ q.1 ∧ p.2 ≤ q.2 ↔ (bckSub p.1 q.1, bckSub p.2 q.2) = (0, 0)
    simp only [le_iff_bckSub_eq_zero, Prod.mk.injEq]

@[simp]
theorem Prod.bckSub_fst {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (p q : A × B) : (bckSub p q).1 = bckSub p.1 q.1 := rfl

@[simp]
theorem Prod.bckSub_snd {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (p q : A × B) : (bckSub p q).2 = bckSub p.2 q.2 := rfl

@[simp]
theorem Prod.bckMeet_fst {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (p q : A × B) : (bckMeet p q).1 = bckMeet p.1 q.1 := rfl

@[simp]
theorem Prod.bckMeet_snd {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (p q : A × B) : (bckMeet p q).2 = bckMeet p.2 q.2 := rfl

/-- Indexed direct product of subtractive BCK algebras. -/
instance Pi.instSubtractiveBCKAlgebra {ι : Type*} {A : ι → Type*}
    [∀ i, SubtractiveBCKAlgebra (A i)] : SubtractiveBCKAlgebra (∀ i, A i) where
  zero _ := 0
  le f g := ∀ i, f i ≤ g i
  bckSub f g i := bckSub (f i) (g i)
  bckSub_trans f g h := funext fun i ↦ bckSub_trans (f i) (g i) (h i)
  bckSub_bckSub_self f g := funext fun i ↦ bckSub_bckSub_self (f i) (g i)
  bckSub_self f := funext fun i ↦ bckSub_self (f i)
  zero_bckSub f := funext fun i ↦ zero_bckSub (f i)
  bckSub_antisymm h1 h2 := funext fun i ↦
    bckSub_antisymm (congrFun h1 i) (congrFun h2 i)
  le_iff_bckSub_eq_zero f g := by
    change (∀ i, f i ≤ g i) ↔ (fun i ↦ bckSub (f i) (g i)) = fun _ ↦ 0
    simp only [le_iff_bckSub_eq_zero, funext_iff]

@[simp]
theorem SubtractiveBCKAlgebra.pi_bckSub_apply {ι : Type*} {A : ι → Type*}
    [∀ i, SubtractiveBCKAlgebra (A i)]
    (f g : ∀ i, A i) (i : ι) : bckSub f g i = bckSub (f i) (g i) := rfl

@[simp]
theorem SubtractiveBCKAlgebra.pi_bckMeet_apply {ι : Type*} {A : ι → Type*}
    [∀ i, SubtractiveBCKAlgebra (A i)]
    (f g : ∀ i, A i) (i : ι) : bckMeet f g i = bckMeet (f i) (g i) := rfl

/-- Subtraction operation $x \cdot y = \bot$ if $x \le y$ and $x \cdot y = x$ otherwise on a
partial order with least element. -/
def OrderBot.posetSub (α : Type*) [PartialOrder α] [OrderBot α]
    [DecidableRel (α := α) (· ≤ ·)] (x y : α) : α :=
  if x ≤ y then ⊥ else x

private lemma posetSub_of_le {α : Type*} [PartialOrder α] [OrderBot α]
    [DecidableRel (α := α) (· ≤ ·)] {x y : α} (h : x ≤ y) : OrderBot.posetSub α x y = ⊥ :=
  ite_eq_left h

private lemma posetSub_of_not_le {α : Type*} [PartialOrder α] [OrderBot α]
    [DecidableRel (α := α) (· ≤ ·)] {x y : α} (h : ¬ x ≤ y) : OrderBot.posetSub α x y = x :=
  ite_eq_right h

/-- Subtractive BCK algebra on any partial order with a least element via
$x \cdot y = 0$ if $x \le y$ and $x \cdot y = x$ otherwise (Guzmán–Lynch 1992). -/
@[instance_reducible]
def OrderBot.toSubtractiveBCKAlgebra (α : Type*) [PartialOrder α] [OrderBot α]
    [DecidableRel (α := α) (· ≤ ·)] : SubtractiveBCKAlgebra α where
  zero := ⊥
  le := (· ≤ ·)
  bckSub := OrderBot.posetSub α
  bckSub_trans x y z := by
    by_cases hxy : x ≤ y
    · rw [posetSub_of_le hxy, posetSub_of_le (bot_le (a := _)),
        posetSub_of_le (bot_le (a := _))]; rfl
    · rw [posetSub_of_not_le hxy]
      by_cases hxz : x ≤ z
      · have hzy : ¬ z ≤ y := fun hzy ↦ hxy (_root_.le_trans hxz hzy)
        rw [posetSub_of_le hxz, posetSub_of_not_le hzy]
        by_cases hx0 : x ≤ ⊥
        · rw [posetSub_of_le hx0]; exact posetSub_of_le (bot_le (a := z))
        · rw [posetSub_of_not_le hx0]; exact posetSub_of_le hxz
      · rw [posetSub_of_not_le hxz, posetSub_of_le (_root_.le_refl x),
          posetSub_of_le (bot_le (a := _))]; rfl
  bckSub_bckSub_self x y := by
    by_cases hxy : x ≤ y
    · rw [posetSub_of_le hxy]
      by_cases hx0 : x ≤ ⊥
      · rw [posetSub_of_le hx0]; exact posetSub_of_le (bot_le (a := y))
      · rw [posetSub_of_not_le hx0, posetSub_of_le hxy]; rfl
    · rw [posetSub_of_not_le hxy, posetSub_of_le (_root_.le_refl x)]
      exact posetSub_of_le (bot_le (a := y))
  bckSub_self x := by
    rw [posetSub_of_le (_root_.le_refl x)]; rfl
  zero_bckSub x := by
    change OrderBot.posetSub α ⊥ x = ⊥
    exact posetSub_of_le (bot_le (a := x))
  bckSub_antisymm {x y} h1 h2 := by
    by_cases hxy : x ≤ y <;> by_cases hyx : y ≤ x
    · exact _root_.le_antisymm hxy hyx
    · rw [posetSub_of_not_le hyx] at h2
      change y = ⊥ at h2
      subst h2
      exact _root_.le_antisymm hxy (bot_le (a := x))
    · rw [posetSub_of_not_le hxy] at h1
      change x = ⊥ at h1
      subst h1
      exact _root_.le_antisymm (bot_le (a := y)) hyx
    · rw [posetSub_of_not_le hxy] at h1
      change x = ⊥ at h1
      subst h1
      exact (hxy (bot_le (a := y))).elim
  le_iff_bckSub_eq_zero x y := by
    by_cases hxy : x ≤ y
    · rw [posetSub_of_le hxy]; exact ⟨fun _ ↦ rfl, fun _ ↦ hxy⟩
    · rw [posetSub_of_not_le hxy]; refine ⟨fun h ↦ (hxy h).elim, fun hx ↦ ?_⟩
      change x = ⊥ at hx
      subst hx
      exact (hxy (bot_le (a := y))).elim

end ProductsAndPosets

end
