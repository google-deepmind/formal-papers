/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.CommDirectoid

/-!
# Snášel's $\lambda$-Lattices and Assigned $\lambda$-Lattices

This module develops **$\lambda$-lattices** (Snášel, 1997), algebras $(L, \sqcup, \sqcap)$ of type
$(2, 2)$ generalizing lattices to doubly directed partially ordered sets via commutativity,
right directoid absorption, and lattice absorption laws, together with their induced poset
reconstruction, ternary majority polynomial, equational characterization of assigned
$\lambda$-lattices, and non-associative realization on `Order.BowtiePoset`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `LambdaLattice`: typeclass of $\lambda$-lattices $(L, \sqcup, \sqcap)$ extending `Max L` and
  `Min L` with commutativity, right directoid absorption, and lattice absorption laws.
- `LambdaLattice.InducedPoset`: induced doubly directed poset wrapper for a $\lambda$-lattice.
- `LambdaLattice.majority`: Snášel's ternary majority polynomial
  $m(x, y, z) = ((x \sqcup y) \sqcap (y \sqcup z)) \sqcap (z \sqcup x)$.
- `Order.IsAssignedLambdaLattice`: predicate on a pair `(sup, inf)` on a poset `P` asserting
  that `sup` is an assigned commutative join-directoid and `inf` is an assigned commutative
  meet-directoid.

## Main results

- `LambdaLattice.sup_idem`, `LambdaLattice.inf_idem`, `LambdaLattice.inf_eq_left_iff_sup_eq_right`,
  `LambdaLattice.toCommJoinDirectoid`, `LambdaLattice.toCommMeetDirectoid`,
  `OrderDual.instLambdaLattice`, `Lattice.toLambdaLattice`: derived idempotence and absorption
  laws, order-agreement equivalence, commutative directoid instances, order duality, and lattice
  embedding.
- `LambdaLattice.InducedPoset.instPartialOrder`, `LambdaLattice.InducedPoset.le_iff`,
  `LambdaLattice.InducedPoset.le_iff_sup`, `LambdaLattice.InducedPoset.instIsDirectedOrder`,
  `LambdaLattice.InducedPoset.instIsCodirectedOrder`: induced doubly directed poset structure and
  meet/join characterizations.
- `LambdaLattice.majority_self_left`, `LambdaLattice.majority_self_mid`,
  `LambdaLattice.majority_self_right`: majority identities for `LambdaLattice.majority`.
- `Order.IsAssignedLambdaLattice.toLambdaLattice`, `Order.isAssignedLambdaLattice_iff_axioms`,
  `Order.isAssignedLambdaLattice_sup_inf`, `Order.exists_isAssignedLambdaLattice`,
  `Order.BowtiePoset.instLambdaLattice`: equational axiomatization of assigned $\lambda$-lattices,
  existence on every doubly directed poset, and non-associative bowtie witness.

## References

- V. Snášel, *$\lambda$-lattices*, Mathematica Bohemica (1997), `doi:10.21136/mb.1997.126144`.
- J. Ježek and R. W. Quackenbush, *Directoids: algebraic models of up-directed sets*, Algebra
  Universalis (1990), `doi:10.1007/bf01190253`.
* Ivan Chajda, Helmut Länger, *Algebras describing pseudocomplemented, relatively
  pseudocomplemented and sectionally pseudocomplemented posets*, arXiv:2103.12582 (2021) (source
  licensed under CC BY 4.0).

## Tags

lambda-lattice, directoid, majority polynomial, doubly directed poset, bowtie poset
-/

public section

open OrderDual (toDual ofDual)

/-! ### 1. Snášel's $\lambda$-Lattices and Majority Operation -/

/-- A **$\lambda$-lattice** (Snášel, 1997) is an algebra $(L, \sqcup, \sqcap)$ whose operations are
commutative, satisfy the right directoid absorption laws, and satisfy the lattice absorption laws
$(x \sqcup y) \sqcap x = x$ and $(x \sqcap y) \sqcup x = x$. -/
class LambdaLattice (L : Type*) extends Max L, Min L where
  /-- Commutativity of join: $x \sqcup y = y \sqcup x$. -/
  sup_comm (x y : L) : x ⊔ y = y ⊔ x
  /-- Commutativity of meet: $x \sqcap y = y \sqcap x$. -/
  inf_comm (x y : L) : x ⊓ y = y ⊓ x
  /-- Right join absorption: $x \sqcup ((x \sqcup y) \sqcup z) = (x \sqcup y) \sqcup z$. -/
  sup_absorb_right (x y z : L) : x ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z
  /-- Right meet absorption: $x \sqcap ((x \sqcap y) \sqcap z) = (x \sqcap y) \sqcap z$. -/
  inf_absorb_right (x y z : L) : x ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z
  /-- Meet-over-join absorption: $(x \sqcup y) \sqcap x = x$. -/
  inf_sup_self (x y : L) : (x ⊔ y) ⊓ x = x
  /-- Join-over-meet absorption: $(x \sqcap y) \sqcup x = x$. -/
  sup_inf_self (x y : L) : (x ⊓ y) ⊔ x = x

attribute [simp, grind =] LambdaLattice.inf_sup_self LambdaLattice.sup_inf_self

namespace LambdaLattice

section AlgebraicAPI
variable {L : Type*} [LambdaLattice L]

/-- Idempotence of $\sqcup$ in a $\lambda$-lattice, derived from Snášel's absorption laws. -/
@[grind =] theorem sup_idem (x : L) : x ⊔ x = x :=
  (congrArg (· ⊔ x) ((inf_comm x (x ⊔ x)).trans (inf_sup_self x x)).symm).trans
    (sup_inf_self x (x ⊔ x))

/-- Idempotence of $\sqcap$ in a $\lambda$-lattice, derived from Snášel's absorption laws. -/
@[grind =] theorem inf_idem (x : L) : x ⊓ x = x :=
  (congrArg (· ⊓ x) ((sup_comm x (x ⊓ x)).trans (sup_inf_self x x)).symm).trans
    (inf_sup_self x (x ⊓ x))

/-- Agreement of the meet and join order relations: $x \sqcap y = x \iff x \sqcup y = y$. -/
theorem inf_eq_left_iff_sup_eq_right (x y : L) : x ⊓ y = x ↔ x ⊔ y = y :=
  ⟨fun h ↦ by rw [← h, inf_comm, sup_inf_self], fun h ↦ by rw [inf_comm, ← h, inf_sup_self]⟩

/-- Every $\lambda$-lattice is a commutative join-directoid under $\sqcup$. -/
instance (priority := 100) toCommJoinDirectoid : CommJoinDirectoid L :=
  { sup_idem := sup_idem, sup_comm := sup_comm, sup_absorb_right := sup_absorb_right }

/-- Every $\lambda$-lattice is a commutative meet-directoid under $\sqcap$. -/
instance (priority := 100) toCommMeetDirectoid : CommMeetDirectoid L :=
  { inf_idem := inf_idem, inf_comm := inf_comm, inf_absorb_right := inf_absorb_right }

/-- Left-first meet-over-join absorption: $x \sqcap (x \sqcup y) = x$. -/
@[simp, grind =] theorem self_inf_sup (x y : L) : x ⊓ (x ⊔ y) = x := by rw [inf_comm, inf_sup_self]

/-- Left-first join-over-meet absorption: $x \sqcup (x \sqcap y) = x$. -/
@[simp, grind =] theorem self_sup_inf (x y : L) : x ⊔ (x ⊓ y) = x := by rw [sup_comm, sup_inf_self]

/-- Commuted meet-over-join absorption: $(y \sqcup x) \sqcap x = x$. -/
@[simp, grind =] theorem inf_sup_self' (x y : L) : (y ⊔ x) ⊓ x = x := by
  rw [sup_comm y x, inf_sup_self]

/-- Commuted join-over-meet absorption: $(y \sqcap x) \sqcup x = x$. -/
@[simp, grind =] theorem sup_inf_self' (x y : L) : (y ⊓ x) ⊔ x = x := by
  rw [inf_comm y x, sup_inf_self]

/-- Right-commuted meet-over-join absorption: $x \sqcap (y \sqcup x) = x$. -/
@[simp, grind =] theorem self_inf_sup' (x y : L) : x ⊓ (y ⊔ x) = x := by
  rw [inf_comm, inf_sup_self']

/-- Right-commuted join-over-meet absorption: $x \sqcup (y \sqcap x) = x$. -/
@[simp, grind =] theorem self_sup_inf' (x y : L) : x ⊔ (y ⊓ x) = x := by
  rw [sup_comm, sup_inf_self']

end AlgebraicAPI

/-- Type wrapper equipping a $\lambda$-lattice $L$ with its common induced doubly directed partial
order $x \le y \iff x \sqcap y = x \iff x \sqcup y = y$. -/
@[ext] structure InducedPoset (L : Type*) where
  /-- Wrap an element of $L$ in `LambdaLattice.InducedPoset L`. -/ ofDirectoid ::
  /-- Underlying element of $L$. -/ toDirectoid : L

namespace InducedPoset

/-- Canonical bijection between `LambdaLattice.InducedPoset L` and $L$. -/
@[expose] def equiv (L : Type*) : InducedPoset L ≃ L :=
  ⟨toDirectoid, ofDirectoid, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `LambdaLattice.InducedPoset.equiv`. -/
@[simp, grind =] theorem equiv_apply {L : Type*} (x : InducedPoset L) :
    equiv L x = x.toDirectoid := rfl

/-- Evaluation of the inverse of `LambdaLattice.InducedPoset.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply {L : Type*} (x : L) :
    (equiv L).symm x = ofDirectoid x := rfl

section OrderInstances
variable {L : Type*} [LambdaLattice L]

/-- Induced partial order $x \le y \iff x.\mathrm{toDirectoid} \sqcap y.\mathrm{toDirectoid} =
x.\mathrm{toDirectoid}$. -/
instance instPartialOrder : PartialOrder (InducedPoset L) where
  le x y := x.toDirectoid ⊓ y.toDirectoid = x.toDirectoid
  le_refl x := CommMeetDirectoid.inf_idem x.toDirectoid
  le_trans x y z hxy hyz :=
    (CommMeetDirectoid.InducedPoset.instPartialOrder (D := L)).le_trans
      ⟨x.toDirectoid⟩ ⟨y.toDirectoid⟩ ⟨z.toDirectoid⟩ hxy hyz
  le_antisymm x y hxy hyx := InducedPoset.ext <|
    congrArg CommMeetDirectoid.InducedPoset.toDirectoid <|
      (CommMeetDirectoid.InducedPoset.instPartialOrder (D := L)).le_antisymm
        ⟨x.toDirectoid⟩ ⟨y.toDirectoid⟩ hxy hyx

/-- Meet characterization of `≤` on `LambdaLattice.InducedPoset L`. -/
@[simp, grind =] theorem le_iff {x y : InducedPoset L} :
    x ≤ y ↔ x.toDirectoid ⊓ y.toDirectoid = x.toDirectoid := Iff.rfl

/-- Join characterization of `≤` on `LambdaLattice.InducedPoset L`. -/
theorem le_iff_sup {x y : InducedPoset L} :
    x ≤ y ↔ x.toDirectoid ⊔ y.toDirectoid = y.toDirectoid :=
  inf_eq_left_iff_sup_eq_right x.toDirectoid y.toDirectoid

/-- Every $\lambda$-lattice induces an upward-directed (`IsDirectedOrder`) poset. -/
instance instIsDirectedOrder : IsDirectedOrder (InducedPoset L) where
  directed x y :=
    ⟨ofDirectoid (x.toDirectoid ⊔ y.toDirectoid),
      le_iff_sup.mpr (CommJoinDirectoid.sup_right_self _ _),
      le_iff_sup.mpr (CommJoinDirectoid.sup_right_self' _ _)⟩

/-- Every $\lambda$-lattice induces a downward-directed (`IsCodirectedOrder`) poset. -/
instance instIsCodirectedOrder : IsCodirectedOrder (InducedPoset L) where
  directed x y :=
    ⟨ofDirectoid (x.toDirectoid ⊓ y.toDirectoid),
      CommMeetDirectoid.inf_left_self _ _, CommMeetDirectoid.inf_left_self' _ _⟩

end OrderInstances
end InducedPoset

section Majority
variable {L : Type*} [LambdaLattice L]

/-- **Snášel's ternary majority polynomial** $m(x, y, z) = ((x \sqcup y) \sqcap (y \sqcup z))
\sqcap (z \sqcup x)$ on a $\lambda$-lattice. -/
@[expose] def majority (x y z : L) : L := ((x ⊔ y) ⊓ (y ⊔ z)) ⊓ (z ⊔ x)

/-- Definitional formula for `LambdaLattice.majority` as a three-argument function. -/
theorem majority_def : (majority (L := L)) = fun x y z ↦ ((x ⊔ y) ⊓ (y ⊔ z)) ⊓ (z ⊔ x) := rfl

/-- Pointwise evaluation formula for `LambdaLattice.majority`. -/
@[grind =] theorem majority_apply (x y z : L) :
    majority x y z = ((x ⊔ y) ⊓ (y ⊔ z)) ⊓ (z ⊔ x) := rfl

/-- Left majority law: $m(x, x, y) = x$. -/
@[simp, grind =] theorem majority_self_left (x y : L) : majority x x y = x := by
  rw [majority_apply, sup_idem, self_inf_sup, self_inf_sup']

/-- Middle majority law: $m(x, y, x) = x$. -/
@[simp, grind =] theorem majority_self_mid (x y : L) : majority x y x = x := by
  rw [majority_apply, sup_comm y x, CommMeetDirectoid.inf_idem, CommJoinDirectoid.sup_idem,
    inf_sup_self]

/-- Right majority law: $m(y, x, x) = x$. -/
@[simp, grind =] theorem majority_self_right (x y : L) : majority y x x = x := by
  rw [majority_apply, sup_idem, inf_sup_self', self_inf_sup]

end Majority
end LambdaLattice

/-- Order-dual transfer for $\lambda$-lattices. -/
instance OrderDual.instLambdaLattice (L : Type*) [LambdaLattice L] :
    LambdaLattice Lᵒᵈ where
  sup_comm x y := toDual.injective (LambdaLattice.inf_comm (ofDual x) (ofDual y))
  inf_comm x y := toDual.injective (LambdaLattice.sup_comm (ofDual x) (ofDual y))
  sup_absorb_right x y z :=
    toDual.injective (LambdaLattice.inf_absorb_right (ofDual x) (ofDual y) (ofDual z))
  inf_absorb_right x y z :=
    toDual.injective (LambdaLattice.sup_absorb_right (ofDual x) (ofDual y) (ofDual z))
  inf_sup_self x y := toDual.injective (LambdaLattice.sup_inf_self (ofDual x) (ofDual y))
  sup_inf_self x y := toDual.injective (LambdaLattice.inf_sup_self (ofDual x) (ofDual y))

/-- Every lattice is canonically a $\lambda$-lattice. -/
instance (priority := 100) Lattice.toLambdaLattice {L : Type*} [Lattice L] :
    LambdaLattice L :=
  { sup_comm := sup_comm, inf_comm := inf_comm,
    sup_absorb_right := CommJoinDirectoid.sup_absorb_right,
    inf_absorb_right := CommMeetDirectoid.inf_absorb_right,
    inf_sup_self := fun x y ↦ by rw [inf_comm, _root_.inf_sup_self],
    sup_inf_self := fun x y ↦ by rw [sup_comm, _root_.sup_inf_self] }

/-! ### 2. Assigned $\lambda$-Lattices -/

namespace Order

section AssignedLambdaBasic
variable {P : Type*} [PartialOrder P] {sup inf : P → P → P}

/-- A pair `(sup, inf)` on a poset $P$ forms an **assigned $\lambda$-lattice** if `sup` is an
assigned commutative join-directoid and `inf` is an assigned commutative meet-directoid on $P$. -/
def IsAssignedLambdaLattice (sup inf : P → P → P) : Prop :=
  IsAssignedJoinDirectoid sup ∧ IsAssignedMeetDirectoid inf

/-- Logical characterization of `Order.IsAssignedLambdaLattice`. -/
@[simp, grind =] theorem isAssignedLambdaLattice_iff :
    IsAssignedLambdaLattice sup inf ↔
      IsAssignedJoinDirectoid sup ∧ IsAssignedMeetDirectoid inf := Iff.rfl

/-- Definitional formula for `Order.IsAssignedLambdaLattice`. -/
theorem isAssignedLambdaLattice_def (sup inf : P → P → P) :
    IsAssignedLambdaLattice sup inf =
      (IsAssignedJoinDirectoid sup ∧ IsAssignedMeetDirectoid inf) :=
  propext isAssignedLambdaLattice_iff

namespace IsAssignedLambdaLattice

/-- Bundle an assigned $\lambda$-lattice `(sup, inf)` on $P$ as a `LambdaLattice P`. -/
@[expose, instance_reducible]
def toLambdaLattice (h : IsAssignedLambdaLattice sup inf) : LambdaLattice P :=
  let h' := isAssignedLambdaLattice_iff.mp h
  { max := sup, min := inf, sup_comm := h'.1.comm, inf_comm := h'.2.comm,
    sup_absorb_right := h'.1.absorb_right, inf_absorb_right := h'.2.absorb_right,
    inf_sup_self := fun x y ↦ h'.2.eq_right_of_le (h'.1.le_sup_left x y),
    sup_inf_self := fun x y ↦ h'.1.eq_right_of_le (h'.2.inf_le_left x y) }

/-- Left majority identity for the majority polynomial of an assigned $\lambda$-lattice. -/
theorem majority_self_left (h : IsAssignedLambdaLattice sup inf) (x y : P) :
    inf (inf (sup x x) (sup x y)) (sup y x) = x :=
  @LambdaLattice.majority_self_left P h.toLambdaLattice x y

/-- Middle majority identity for the majority polynomial of an assigned $\lambda$-lattice. -/
theorem majority_self_mid (h : IsAssignedLambdaLattice sup inf) (x y : P) :
    inf (inf (sup x y) (sup y x)) (sup x x) = x :=
  @LambdaLattice.majority_self_mid P h.toLambdaLattice x y

/-- Right majority identity for the majority polynomial of an assigned $\lambda$-lattice. -/
theorem majority_self_right (h : IsAssignedLambdaLattice sup inf) (x y : P) :
    inf (inf (sup y x) (sup x x)) (sup x y) = x :=
  @LambdaLattice.majority_self_right P h.toLambdaLattice x y

end IsAssignedLambdaLattice

/-- **Equational characterization of assigned $\lambda$-lattices** via Snášel's six equational laws
and $x \le y \iff \mathrm{inf}(x, y) = x$. -/
theorem isAssignedLambdaLattice_iff_axioms :
    IsAssignedLambdaLattice sup inf ↔
      (∀ x y, sup x y = sup y x) ∧ (∀ x y, inf x y = inf y x) ∧
      (∀ x y z, sup x (sup (sup x y) z) = sup (sup x y) z) ∧
      (∀ x y z, inf x (inf (inf x y) z) = inf (inf x y) z) ∧
      (∀ x y, inf (sup x y) x = x) ∧ (∀ x y, sup (inf x y) x = x) ∧
      (∀ x y, x ≤ y ↔ inf x y = x) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let instL : LambdaLattice P := h.toLambdaLattice
    exact ⟨instL.sup_comm, instL.inf_comm, instL.sup_absorb_right, instL.inf_absorb_right,
      instL.inf_sup_self, instL.sup_inf_self, fun _ _ ↦ (isAssignedLambdaLattice_iff.mp h).2.le_iff⟩
  · rintro ⟨hsup_comm, hinf_comm, hsup_abs, hinf_abs, hinf_sup, hsup_inf, hle⟩
    let instL : LambdaLattice P :=
      { max := sup, min := inf, sup_comm := hsup_comm, inf_comm := hinf_comm,
        sup_absorb_right := hsup_abs, inf_absorb_right := hinf_abs,
        inf_sup_self := hinf_sup, sup_inf_self := hsup_inf }
    refine isAssignedLambdaLattice_iff.mpr
      ⟨isAssignedJoinDirectoid_iff.mpr ⟨@LambdaLattice.sup_idem P instL, hsup_comm, hsup_abs,
        fun x y ↦ ?_⟩,
       isAssignedMeetDirectoid_iff.mpr
         ⟨@LambdaLattice.inf_idem P instL, hinf_comm, hinf_abs, hle⟩⟩
    exact (hle x y).trans (@LambdaLattice.inf_eq_left_iff_sup_eq_right P instL x y)

end AssignedLambdaBasic

/-- In any lattice, `((· ⊔ ·), (· ⊓ ·))` is an assigned $\lambda$-lattice. -/
theorem isAssignedLambdaLattice_sup_inf {P : Type*} [Lattice P] :
    IsAssignedLambdaLattice ((· ⊔ ·) : P → P → P) (· ⊓ ·) :=
  isAssignedLambdaLattice_iff.mpr ⟨isAssignedJoinDirectoid_sup, isAssignedMeetDirectoid_inf⟩

/-- Every doubly directed poset admits an assigned $\lambda$-lattice structure. -/
theorem exists_isAssignedLambdaLattice (P : Type*) [PartialOrder P]
    [IsDirectedOrder P] [IsCodirectedOrder P] :
    ∃ sup inf : P → P → P, IsAssignedLambdaLattice sup inf :=
  ⟨assignedJoinDirectoidOp, assignedMeetDirectoidOp,
    isAssignedLambdaLattice_iff.mpr
      ⟨isAssignedJoinDirectoid_assignedJoinDirectoidOp,
        isAssignedMeetDirectoid_assignedMeetDirectoidOp⟩⟩

/-- Non-associative `LambdaLattice` instance on `Order.BowtiePoset` from `(supLeft, infLeft)`. -/
instance BowtiePoset.instLambdaLattice : LambdaLattice BowtiePoset :=
  IsAssignedLambdaLattice.toLambdaLattice
    (isAssignedLambdaLattice_iff.mpr
      ⟨BowtiePoset.isAssignedJoinDirectoid_supLeft, BowtiePoset.isAssignedMeetDirectoid_infLeft⟩)

end Order
