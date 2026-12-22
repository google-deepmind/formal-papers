module

public import Mathlib.Order.Bounds.Basic

import Mathlib.Data.Sym.Sym2

/-!
# Commutative Directoids and Assigned Directoid Poset Correspondences

This module develops **commutative directoids** (Ježek and Quackenbush, 1990), generalizing
semilattices to downward-directed and upward-directed partially ordered sets via directional
absorption laws, binary cone polynomials, order reconstruction uniqueness, and the six-element
bowtie non-uniqueness witness `Order.BowtiePoset`.

## Main declarations

- `CommMeetDirectoid`, `CommMeetDirectoid.InducedPoset`, `SemilatticeInf.toCommMeetDirectoid`:
  commutative meet-directoids, induced codirected posets, and semilattice embeddings.
- `CommJoinDirectoid`, `CommJoinDirectoid.InducedPoset`, `SemilatticeSup.toCommJoinDirectoid`,
  `OrderDual.instCommJoinDirectoid`, `OrderDual.instCommMeetDirectoid`: commutative join-directoids,
  induced directed posets, and order-dual transfers.
- `Order.IsAssignedMeetDirectoid`, `Order.isAssignedMeetDirectoid_iff_prescription`,
  `Order.exists_isAssignedMeetDirectoid`, `Order.assignedMeetDirectoidOp`,
  `Order.eq_of_isAssignedMeetDirectoid`: assigned meet-directoids and Ježek–Quackenbush poset
  correspondence.
- `Order.IsAssignedJoinDirectoid`, `Order.isAssignedJoinDirectoid_iff_prescription`,
  `Order.exists_isAssignedJoinDirectoid`, `Order.assignedJoinDirectoidOp`,
  `Order.eq_of_isAssignedJoinDirectoid`: assigned join-directoids and dual correspondence.
- `Order.IsAssignedMeetDirectoid.lowerBounds_pair_eq_range`,
  `Order.IsAssignedMeetDirectoid.mem_lowerBounds_pair_iff`,
  `Order.IsAssignedJoinDirectoid.upperBounds_pair_eq_range`,
  `Order.IsAssignedJoinDirectoid.mem_upperBounds_pair_iff`: binary cone characterizations.
- `Order.BowtiePoset`, `Order.exists_ne_isAssignedMeetDirectoid`: six-element bowtie poset
  witnessing non-uniqueness and non-associativity of assigned directoids.

## References

* Ivan Chajda, Helmut Länger, *Algebras describing pseudocomplemented, relatively
  pseudocomplemented and sectionally pseudocomplemented posets*, arXiv:2103.12582 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open OrderDual (toDual ofDual)

/-! ### 1. Commutative Meet-Directoids and Join-Directoids -/

/-- A **commutative meet-directoid** (Ježek–Quackenbush) is an idempotent, commutative binary
algebra $(D, \sqcap)$ satisfying $x \sqcap ((x \sqcap y) \sqcap z) = (x \sqcap y) \sqcap z$. -/
class CommMeetDirectoid (D : Type*) extends Min D where
  /-- Idempotence: $x \sqcap x = x$. -/
  inf_idem (x : D) : x ⊓ x = x
  /-- Commutativity: $x \sqcap y = y \sqcap x$. -/
  inf_comm (x y : D) : x ⊓ y = y ⊓ x
  /-- Right directoid absorption: $x \sqcap ((x \sqcap y) \sqcap z) = (x \sqcap y) \sqcap z$. -/
  inf_absorb_right (x y z : D) : x ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z

attribute [simp, grind =] CommMeetDirectoid.inf_idem CommMeetDirectoid.inf_absorb_right

namespace CommMeetDirectoid

section AlgebraicAPI
variable {D : Type*} [CommMeetDirectoid D]

/-- Standard library idempotence instance for `CommMeetDirectoid`. -/
instance instIdempotentOp : Std.IdempotentOp (α := D) (· ⊓ ·) := ⟨inf_idem⟩

/-- Standard library commutativity instance for `CommMeetDirectoid`. -/
instance instCommutative : Std.Commutative (α := D) (· ⊓ ·) := ⟨inf_comm⟩

/-- Right self-absorption: $x \sqcap (x \sqcap y) = x \sqcap y$. -/
@[simp, grind =] theorem inf_right_self (x y : D) : x ⊓ (x ⊓ y) = x ⊓ y :=
  (congrArg (x ⊓ ·) (inf_idem (x ⊓ y)).symm).trans
    ((inf_absorb_right x y (x ⊓ y)).trans (inf_idem (x ⊓ y)))

/-- Left self-absorption: $(x \sqcap y) \sqcap x = x \sqcap y$. -/
@[simp, grind =] theorem inf_left_self (x y : D) : (x ⊓ y) ⊓ x = x ⊓ y := by
  rw [inf_comm _ x, inf_right_self]

/-- Right self-absorption in the second argument: $y \sqcap (x \sqcap y) = x \sqcap y$. -/
@[simp, grind =] theorem inf_right_self' (x y : D) : y ⊓ (x ⊓ y) = x ⊓ y := by
  rw [inf_comm x y, inf_right_self, inf_comm y x]

/-- Left self-absorption in the second argument: $(x \sqcap y) \sqcap y = x \sqcap y$. -/
@[simp, grind =] theorem inf_left_self' (x y : D) : (x ⊓ y) ⊓ y = x ⊓ y := by
  rw [inf_comm _ y, inf_right_self']

end AlgebraicAPI

/-- Type wrapper equipping a commutative meet-directoid $D$ with its induced codirected partial
order $x \le y \iff x \sqcap y = x$. -/
@[ext] structure InducedPoset (D : Type*) where
  /-- Wrap an element of $D$ in `CommMeetDirectoid.InducedPoset D`. -/ ofDirectoid ::
  /-- Underlying element of $D$. -/ toDirectoid : D

namespace InducedPoset

/-- Canonical bijection between `CommMeetDirectoid.InducedPoset D` and $D$. -/
@[expose] def equiv (D : Type*) : InducedPoset D ≃ D :=
  ⟨toDirectoid, ofDirectoid, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `CommMeetDirectoid.InducedPoset.equiv`. -/
@[simp, grind =] theorem equiv_apply {D : Type*} (x : InducedPoset D) :
    equiv D x = x.toDirectoid := rfl

/-- Evaluation of the inverse of `CommMeetDirectoid.InducedPoset.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply {D : Type*} (x : D) :
    (equiv D).symm x = ofDirectoid x := rfl

section OrderInstances
variable {D : Type*} [CommMeetDirectoid D]

/-- Induced partial order $x \le y \iff x.\mathrm{toDirectoid} \sqcap y.\mathrm{toDirectoid} =
x.\mathrm{toDirectoid}$. -/
instance instPartialOrder : PartialOrder (InducedPoset D) where
  le x y := x.toDirectoid ⊓ y.toDirectoid = x.toDirectoid
  le_refl x := inf_idem x.toDirectoid
  le_trans x y z hxy hyz := by
    have hcb : (z.toDirectoid ⊓ y.toDirectoid) ⊓ x.toDirectoid = x.toDirectoid := by
      rw [inf_comm z.toDirectoid, hyz, inf_comm y.toDirectoid, hxy]
    have habs := inf_absorb_right z.toDirectoid y.toDirectoid x.toDirectoid
    rw [hcb] at habs; rwa [inf_comm]
  le_antisymm x y hxy hyx := InducedPoset.ext <|
    hxy.symm.trans ((inf_comm x.toDirectoid y.toDirectoid).trans hyx)

/-- Characterization of `≤` on `CommMeetDirectoid.InducedPoset D`. -/
@[simp, grind =] theorem le_iff {x y : InducedPoset D} :
    x ≤ y ↔ x.toDirectoid ⊓ y.toDirectoid = x.toDirectoid := Iff.rfl

/-- Every commutative meet-directoid induces a codirected partial order. -/
instance instIsCodirectedOrder : IsCodirectedOrder (InducedPoset D) where
  directed x y :=
    ⟨ofDirectoid (x.toDirectoid ⊓ y.toDirectoid), inf_left_self _ _, inf_left_self' _ _⟩

end OrderInstances
end InducedPoset
end CommMeetDirectoid

/-- Every meet-semilattice is canonically a commutative meet-directoid. -/
instance (priority := 100) SemilatticeInf.toCommMeetDirectoid
    {D : Type*} [SemilatticeInf D] : CommMeetDirectoid D :=
  { inf_idem := inf_idem, inf_comm := inf_comm,
    inf_absorb_right := fun _ _ _ ↦ inf_eq_right.mpr (inf_le_left.trans inf_le_left) }

/-- A **commutative join-directoid** (Ježek–Quackenbush) is an idempotent, commutative binary
algebra $(D, \sqcup)$ satisfying $x \sqcup ((x \sqcup y) \sqcup z) = (x \sqcup y) \sqcup z$. -/
class CommJoinDirectoid (D : Type*) extends Max D where
  /-- Idempotence: $x \sqcup x = x$. -/
  sup_idem (x : D) : x ⊔ x = x
  /-- Commutativity: $x \sqcup y = y \sqcup x$. -/
  sup_comm (x y : D) : x ⊔ y = y ⊔ x
  /-- Right directoid absorption: $x \sqcup ((x \sqcup y) \sqcup z) = (x \sqcup y) \sqcup z$. -/
  sup_absorb_right (x y z : D) : x ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z

attribute [simp, grind =] CommJoinDirectoid.sup_idem CommJoinDirectoid.sup_absorb_right

/-- Dual transfer from `CommMeetDirectoid D` to `CommJoinDirectoid Dᵒᵈ`. -/
instance OrderDual.instCommJoinDirectoid (D : Type*) [CommMeetDirectoid D] :
    CommJoinDirectoid Dᵒᵈ where
  sup_idem x := toDual.injective (CommMeetDirectoid.inf_idem (ofDual x))
  sup_comm x y := toDual.injective (CommMeetDirectoid.inf_comm (ofDual x) (ofDual y))
  sup_absorb_right x y z :=
    toDual.injective (CommMeetDirectoid.inf_absorb_right (ofDual x) (ofDual y) (ofDual z))

/-- Dual transfer from `CommJoinDirectoid D` to `CommMeetDirectoid Dᵒᵈ`. -/
instance OrderDual.instCommMeetDirectoid (D : Type*) [CommJoinDirectoid D] :
    CommMeetDirectoid Dᵒᵈ where
  inf_idem x := toDual.injective (CommJoinDirectoid.sup_idem (ofDual x))
  inf_comm x y := toDual.injective (CommJoinDirectoid.sup_comm (ofDual x) (ofDual y))
  inf_absorb_right x y z :=
    toDual.injective (CommJoinDirectoid.sup_absorb_right (ofDual x) (ofDual y) (ofDual z))

namespace CommJoinDirectoid

section AlgebraicAPI
variable {D : Type*} [CommJoinDirectoid D]

/-- Standard library idempotence instance for `CommJoinDirectoid`. -/
instance instIdempotentOp : Std.IdempotentOp (α := D) (· ⊔ ·) := ⟨sup_idem⟩

/-- Standard library commutativity instance for `CommJoinDirectoid`. -/
instance instCommutative : Std.Commutative (α := D) (· ⊔ ·) := ⟨sup_comm⟩

/-- Right self-absorption: $x \sqcup (x \sqcup y) = x \sqcup y$. -/
@[simp, grind =] theorem sup_right_self (x y : D) : x ⊔ (x ⊔ y) = x ⊔ y :=
  ofDual.injective (CommMeetDirectoid.inf_right_self (toDual x) (toDual y))

/-- Left self-absorption: $(x \sqcup y) \sqcup x = x \sqcup y$. -/
@[simp, grind =] theorem sup_left_self (x y : D) : (x ⊔ y) ⊔ x = x ⊔ y :=
  ofDual.injective (CommMeetDirectoid.inf_left_self (toDual x) (toDual y))

/-- Right self-absorption in the second argument: $y \sqcup (x \sqcup y) = x \sqcup y$. -/
@[simp, grind =] theorem sup_right_self' (x y : D) : y ⊔ (x ⊔ y) = x ⊔ y :=
  ofDual.injective (CommMeetDirectoid.inf_right_self' (toDual x) (toDual y))

/-- Left self-absorption in the second argument: $(x \sqcup y) \sqcup y = x \sqcup y$. -/
@[simp, grind =] theorem sup_left_self' (x y : D) : (x ⊔ y) ⊔ y = x ⊔ y :=
  ofDual.injective (CommMeetDirectoid.inf_left_self' (toDual x) (toDual y))

end AlgebraicAPI

/-- Type wrapper equipping a commutative join-directoid $D$ with its induced directed partial
order $x \le y \iff x \sqcup y = y$. -/
@[ext] structure InducedPoset (D : Type*) where
  /-- Wrap an element of $D$ in `CommJoinDirectoid.InducedPoset D`. -/ ofDirectoid ::
  /-- Underlying element of $D$. -/ toDirectoid : D

namespace InducedPoset

/-- Canonical bijection between `CommJoinDirectoid.InducedPoset D` and $D$. -/
@[expose] def equiv (D : Type*) : InducedPoset D ≃ D :=
  ⟨toDirectoid, ofDirectoid, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `CommJoinDirectoid.InducedPoset.equiv`. -/
@[simp, grind =] theorem equiv_apply {D : Type*} (x : InducedPoset D) :
    equiv D x = x.toDirectoid := rfl

/-- Evaluation of the inverse of `CommJoinDirectoid.InducedPoset.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply {D : Type*} (x : D) :
    (equiv D).symm x = ofDirectoid x := rfl

section OrderInstances
variable {D : Type*} [CommJoinDirectoid D]

/-- Induced partial order $x \le y \iff x.\mathrm{toDirectoid} \sqcup y.\mathrm{toDirectoid} =
y.\mathrm{toDirectoid}$. -/
instance instPartialOrder : PartialOrder (InducedPoset D) where
  le x y := x.toDirectoid ⊔ y.toDirectoid = y.toDirectoid
  le_refl x := sup_idem x.toDirectoid
  le_trans x y z hxy hyz := by
    have habs := sup_absorb_right x.toDirectoid y.toDirectoid z.toDirectoid
    rwa [hxy, hyz] at habs
  le_antisymm x y hxy hyx := InducedPoset.ext <|
    hyx.symm.trans ((sup_comm y.toDirectoid x.toDirectoid).trans hxy)

/-- Characterization of `≤` on `CommJoinDirectoid.InducedPoset D`. -/
@[simp, grind =] theorem le_iff {x y : InducedPoset D} :
    x ≤ y ↔ x.toDirectoid ⊔ y.toDirectoid = y.toDirectoid := Iff.rfl

/-- Every commutative join-directoid induces a directed partial order. -/
instance instIsDirectedOrder : IsDirectedOrder (InducedPoset D) where
  directed x y :=
    ⟨ofDirectoid (x.toDirectoid ⊔ y.toDirectoid), sup_right_self _ _, sup_right_self' _ _⟩

end OrderInstances
end InducedPoset
end CommJoinDirectoid

/-- Every join-semilattice is canonically a commutative join-directoid. -/
instance (priority := 100) SemilatticeSup.toCommJoinDirectoid
    {D : Type*} [SemilatticeSup D] : CommJoinDirectoid D :=
  { sup_idem := sup_idem, sup_comm := sup_comm,
    sup_absorb_right := fun _ _ _ ↦ sup_eq_right.mpr (le_sup_left.trans le_sup_left) }

/-! ### 2. Assigned Commutative Directoids and Cone Characterizations -/

namespace Order

section AssignedMeetBasic
variable {P : Type*} [PartialOrder P] {inf : P → P → P}

/-- `inf` is an **assigned commutative meet-directoid** on a poset $P$ if it satisfies the
commutative meet-directoid axioms and recovers the order via $x \le y \iff \mathrm{inf}(x, y) = x$.
-/
def IsAssignedMeetDirectoid (inf : P → P → P) : Prop :=
  (∀ x, inf x x = x) ∧ (∀ x y, inf x y = inf y x) ∧
  (∀ x y z, inf x (inf (inf x y) z) = inf (inf x y) z) ∧ (∀ x y, x ≤ y ↔ inf x y = x)

/-- Logical characterization of `Order.IsAssignedMeetDirectoid`. -/
@[grind =] theorem isAssignedMeetDirectoid_iff :
    IsAssignedMeetDirectoid inf ↔
      (∀ x, inf x x = x) ∧ (∀ x y, inf x y = inf y x) ∧
      (∀ x y z, inf x (inf (inf x y) z) = inf (inf x y) z) ∧ (∀ x y, x ≤ y ↔ inf x y = x) :=
  Iff.rfl

/-- Definitional formula for `Order.IsAssignedMeetDirectoid`. -/
theorem isAssignedMeetDirectoid_def (inf : P → P → P) :
    IsAssignedMeetDirectoid inf =
      ((∀ x, inf x x = x) ∧ (∀ x y, inf x y = inf y x) ∧
      (∀ x y z, inf x (inf (inf x y) z) = inf (inf x y) z) ∧ (∀ x y, x ≤ y ↔ inf x y = x)) :=
  propext isAssignedMeetDirectoid_iff

namespace IsAssignedMeetDirectoid

/-- Idempotence of an assigned meet-directoid operation. -/
theorem idem (h : IsAssignedMeetDirectoid inf) (x : P) : inf x x = x := h.1 x

/-- Commutativity of an assigned meet-directoid operation. -/
theorem comm (h : IsAssignedMeetDirectoid inf) (x y : P) : inf x y = inf y x := h.2.1 x y

/-- Right absorption identity for an assigned meet-directoid operation. -/
theorem absorb_right (h : IsAssignedMeetDirectoid inf) (x y z : P) :
    inf x (inf (inf x y) z) = inf (inf x y) z := h.2.2.1 x y z

/-- Order compatibility equivalence $x \le y \iff \mathrm{inf}(x, y) = x$. -/
theorem le_iff (h : IsAssignedMeetDirectoid inf) {x y : P} : x ≤ y ↔ inf x y = x := h.2.2.2 x y

/-- Bundle an assigned meet-directoid operation on $P$ as a `CommMeetDirectoid P`. -/
@[expose, instance_reducible]
def toCommMeetDirectoid (h : IsAssignedMeetDirectoid inf) : CommMeetDirectoid P :=
  { min := inf, inf_idem := h.idem, inf_comm := h.comm, inf_absorb_right := h.absorb_right }

/-- If $x \le y$, then $\mathrm{inf}(x, y) = x$. -/
theorem eq_left_of_le (h : IsAssignedMeetDirectoid inf) {x y : P} (hxy : x ≤ y) : inf x y = x :=
  h.le_iff.mp hxy

/-- If $y \le x$, then $\mathrm{inf}(x, y) = y$. -/
theorem eq_right_of_le (h : IsAssignedMeetDirectoid inf) {x y : P} (hyx : y ≤ x) : inf x y = y := by
  rw [h.comm, h.eq_left_of_le hyx]

/-- Every assigned meet-directoid satisfies $\mathrm{inf}(x, y) \le x$. -/
theorem inf_le_left (h : IsAssignedMeetDirectoid inf) (x y : P) : inf x y ≤ x :=
  h.le_iff.mpr (@CommMeetDirectoid.inf_left_self P h.toCommMeetDirectoid x y)

/-- Every assigned meet-directoid satisfies $\mathrm{inf}(x, y) \le y$. -/
theorem inf_le_right (h : IsAssignedMeetDirectoid inf) (x y : P) : inf x y ≤ y :=
  h.le_iff.mpr (@CommMeetDirectoid.inf_left_self' P h.toCommMeetDirectoid x y)

/-- $\mathrm{inf}(x, y)$ belongs to `lowerBounds {x, y}`. -/
theorem mem_lowerBounds_pair (h : IsAssignedMeetDirectoid inf) (x y : P) :
    inf x y ∈ lowerBounds ({x, y} : Set P) := by
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨h.inf_le_left x y, h.inf_le_right x y⟩

/-- Any poset admitting an assigned meet-directoid is downward-directed (`IsCodirectedOrder`). -/
theorem isCodirectedOrder (h : IsAssignedMeetDirectoid inf) : IsCodirectedOrder P :=
  ⟨fun x y ↦ ⟨inf x y, h.inf_le_left x y, h.inf_le_right x y⟩⟩

/-- Fixed-point characterization of common lower bounds:
$c \in \mathrm{lowerBounds}\{a, b\} \iff \mathrm{inf}(\mathrm{inf}(a, c), \mathrm{inf}(b, c)) = c$.
-/
theorem mem_lowerBounds_pair_iff (h : IsAssignedMeetDirectoid inf) {a b c : P} :
    c ∈ lowerBounds ({a, b} : Set P) ↔ inf (inf a c) (inf b c) = c := by
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨hca, hcb⟩ ↦ by rw [h.eq_right_of_le hca, h.eq_right_of_le hcb, h.idem], fun hc ↦ ?_⟩
  exact ⟨hc ▸ (h.inf_le_left _ _).trans (h.inf_le_left a c),
    hc ▸ (h.inf_le_right _ _).trans (h.inf_le_left b c)⟩

/-- Polynomial range characterization of the binary lower cone:
$\mathrm{lowerBounds}\{a, b\} = \{ \mathrm{inf}(\mathrm{inf}(a, x), \mathrm{inf}(b, x)) \mid
x \in P \}$. -/
theorem lowerBounds_pair_eq_range (h : IsAssignedMeetDirectoid inf) (a b : P) :
    lowerBounds ({a, b} : Set P) = Set.range (fun x : P ↦ inf (inf a x) (inf b x)) := by
  ext c
  refine ⟨fun hc ↦ ⟨c, h.mem_lowerBounds_pair_iff.mp hc⟩, fun ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨(h.inf_le_left _ _).trans (h.inf_le_left a x),
    (h.inf_le_right _ _).trans (h.inf_le_left b x)⟩

end IsAssignedMeetDirectoid

/-- **Ježek–Quackenbush prescription characterization** of assigned meet-directoids. -/
theorem isAssignedMeetDirectoid_iff_prescription :
    IsAssignedMeetDirectoid inf ↔
      (∀ x y, inf x y = inf y x) ∧ (∀ x y, x ≤ y → inf x y = x) ∧
      (∀ x y, inf x y ∈ lowerBounds {x, y}) := by
  refine ⟨fun h ↦ ⟨h.comm, fun x y hxy ↦ h.eq_left_of_le hxy, h.mem_lowerBounds_pair⟩, ?_⟩
  rintro ⟨hcomm, hle, hlb⟩
  have hleft : ∀ x y, inf x y ≤ x := fun x y ↦ hlb x y (Set.mem_insert x {y})
  have hright : ∀ x y, inf x y ≤ y := fun x y ↦
    hlb x y (Set.mem_insert_of_mem x (Set.mem_singleton y))
  refine ⟨fun x ↦ hle x x le_rfl, hcomm, fun x y z ↦ ?_, fun x y ↦ ⟨hle x y, fun hxy ↦ ?_⟩⟩
  · exact (hcomm x _).trans (hle _ x ((hleft (inf x y) z).trans (hleft x y)))
  · exact hxy ▸ hright x y

end AssignedMeetBasic

/-- In any meet-semilattice, `(· ⊓ ·)` is an assigned meet-directoid. -/
@[simp] theorem isAssignedMeetDirectoid_inf {P : Type*} [SemilatticeInf P] :
    IsAssignedMeetDirectoid ((· ⊓ ·) : P → P → P) := by
  rw [isAssignedMeetDirectoid_iff_prescription]
  refine ⟨inf_comm, fun _ _ ↦ inf_eq_left.mpr, fun x y ↦ ?_⟩
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨inf_le_left, inf_le_right⟩

/-- Every codirected poset admits an assigned commutative meet-directoid via symmetric choice on
unordered pairs in `Sym2 P`. -/
theorem exists_isAssignedMeetDirectoid (P : Type*) [PartialOrder P] [IsCodirectedOrder P] :
    ∃ inf : P → P → P, IsAssignedMeetDirectoid inf := by
  classical
  have hPair : ∀ p : Sym2 P, ∃ z : P, ∀ u ∈ p, z ≤ u :=
    Sym2.ind fun a b ↦
      let ⟨z, hza, hzb⟩ := exists_le_le a b
      ⟨z, fun u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
  let chooseLower (p : Sym2 P) : P := (hPair p).choose
  have hChoose (p : Sym2 P) : ∀ u ∈ p, chooseLower p ≤ u := (hPair p).choose_spec
  let inf (x y : P) : P := if x ≤ y then x else if y ≤ x then y else chooseLower s(x, y)
  refine ⟨inf, isAssignedMeetDirectoid_iff_prescription.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x y
    dsimp only [inf]
    split_ifs with hxy hyx
    · exact le_antisymm hxy hyx
    · rfl
    · rfl
    · exact congrArg chooseLower Sym2.eq_swap
  · intro x y hxy
    dsimp only [inf]; split_ifs; rfl
  · intro x y
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, inf]
    split_ifs with hxy hyx
    · exact ⟨le_rfl, hxy⟩
    · exact ⟨hyx, le_rfl⟩
    · exact ⟨hChoose s(x, y) x (Sym2.mem_mk_left x y),
        hChoose s(x, y) y (Sym2.mem_mk_right x y)⟩

/-- Canonical choice of an assigned commutative meet-directoid operation on a codirected poset. -/
noncomputable def assignedMeetDirectoidOp {P : Type*} [PartialOrder P] [IsCodirectedOrder P] :
    P → P → P := (exists_isAssignedMeetDirectoid P).choose

/-- `Order.assignedMeetDirectoidOp` is an assigned commutative meet-directoid on $P$. -/
@[simp] theorem isAssignedMeetDirectoid_assignedMeetDirectoidOp {P : Type*} [PartialOrder P]
    [IsCodirectedOrder P] : IsAssignedMeetDirectoid (assignedMeetDirectoidOp (P := P)) :=
  (exists_isAssignedMeetDirectoid P).choose_spec

/-- **Uniqueness of poset reconstruction** from an assigned meet-directoid. -/
theorem eq_of_isAssignedMeetDirectoid {P : Type*} {inst₁ inst₂ : PartialOrder P}
    {inf : P → P → P} (h₁ : @IsAssignedMeetDirectoid P inst₁ inf)
    (h₂ : @IsAssignedMeetDirectoid P inst₂ inf) : inst₁ = inst₂ :=
  @PartialOrder.ext P inst₁ inst₂ fun _ _ ↦
    (@IsAssignedMeetDirectoid.le_iff P inst₁ inf h₁ _ _).trans
      (@IsAssignedMeetDirectoid.le_iff P inst₂ inf h₂ _ _).symm

section AssignedJoinBasic
variable {P : Type*} [PartialOrder P] {sup : P → P → P}

/-- `sup` is an **assigned commutative join-directoid** on a poset $P$ if it satisfies the
commutative join-directoid axioms and recovers the order via $x \le y \iff \mathrm{sup}(x, y) = y$.
-/
def IsAssignedJoinDirectoid (sup : P → P → P) : Prop :=
  (∀ x, sup x x = x) ∧ (∀ x y, sup x y = sup y x) ∧
  (∀ x y z, sup x (sup (sup x y) z) = sup (sup x y) z) ∧ (∀ x y, x ≤ y ↔ sup x y = y)

/-- Logical characterization of `Order.IsAssignedJoinDirectoid`. -/
@[grind =] theorem isAssignedJoinDirectoid_iff :
    IsAssignedJoinDirectoid sup ↔
      (∀ x, sup x x = x) ∧ (∀ x y, sup x y = sup y x) ∧
      (∀ x y z, sup x (sup (sup x y) z) = sup (sup x y) z) ∧ (∀ x y, x ≤ y ↔ sup x y = y) :=
  Iff.rfl

/-- Definitional formula for `Order.IsAssignedJoinDirectoid`. -/
theorem isAssignedJoinDirectoid_def (sup : P → P → P) :
    IsAssignedJoinDirectoid sup =
      ((∀ x, sup x x = x) ∧ (∀ x y, sup x y = sup y x) ∧
      (∀ x y z, sup x (sup (sup x y) z) = sup (sup x y) z) ∧ (∀ x y, x ≤ y ↔ sup x y = y)) :=
  propext isAssignedJoinDirectoid_iff

/-- Order-dual equivalence between `IsAssignedJoinDirectoid` on $P$ and `IsAssignedMeetDirectoid`
on $P^{\mathrm{op}}$. -/
theorem isAssignedJoinDirectoid_iff_toDual :
    IsAssignedJoinDirectoid sup ↔
      IsAssignedMeetDirectoid (P := Pᵒᵈ) (fun x y ↦ toDual (sup (ofDual x) (ofDual y))) := by
  simp only [isAssignedJoinDirectoid_iff, isAssignedMeetDirectoid_iff, OrderDual.forall,
    OrderDual.toDual_inj, OrderDual.ofDual_toDual, OrderDual.toDual_le_toDual]
  refine and_congr_right fun _ ↦ and_congr_right fun hcomm ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x y ↦ (h y x).trans (by rw [hcomm y x]),
    fun h x y ↦ (h y x).trans (by rw [hcomm x y])⟩

namespace IsAssignedJoinDirectoid

/-- Dualize an assigned join-directoid on $P$ to an assigned meet-directoid on $P^{\mathrm{op}}$. -/
theorem toDual_meet (h : IsAssignedJoinDirectoid sup) :
    IsAssignedMeetDirectoid (P := Pᵒᵈ) (fun x y ↦ toDual (sup (ofDual x) (ofDual y))) :=
  isAssignedJoinDirectoid_iff_toDual.mp h

/-- Idempotence of an assigned join-directoid operation. -/
theorem idem (h : IsAssignedJoinDirectoid sup) (x : P) : sup x x = x := h.1 x

/-- Commutativity of an assigned join-directoid operation. -/
theorem comm (h : IsAssignedJoinDirectoid sup) (x y : P) : sup x y = sup y x := h.2.1 x y

/-- Right absorption identity for an assigned join-directoid operation. -/
theorem absorb_right (h : IsAssignedJoinDirectoid sup) (x y z : P) :
    sup x (sup (sup x y) z) = sup (sup x y) z := h.2.2.1 x y z

/-- Order compatibility equivalence $x \le y \iff \mathrm{sup}(x, y) = y$. -/
theorem le_iff (h : IsAssignedJoinDirectoid sup) {x y : P} : x ≤ y ↔ sup x y = y := h.2.2.2 x y

/-- Bundle an assigned join-directoid operation on $P$ as a `CommJoinDirectoid P`. -/
@[expose, instance_reducible]
def toCommJoinDirectoid (h : IsAssignedJoinDirectoid sup) : CommJoinDirectoid P :=
  { max := sup, sup_idem := h.idem, sup_comm := h.comm, sup_absorb_right := h.absorb_right }

/-- If $x \le y$, then $\mathrm{sup}(x, y) = y$. -/
theorem eq_right_of_le (h : IsAssignedJoinDirectoid sup) {x y : P} (hxy : x ≤ y) : sup x y = y :=
  h.le_iff.mp hxy

/-- If $y \le x$, then $\mathrm{sup}(x, y) = x$. -/
theorem eq_left_of_le (h : IsAssignedJoinDirectoid sup) {x y : P} (hyx : y ≤ x) : sup x y = x := by
  rw [h.comm, h.eq_right_of_le hyx]

/-- Every assigned join-directoid satisfies $x \le \mathrm{sup}(x, y)$. -/
theorem le_sup_left (h : IsAssignedJoinDirectoid sup) (x y : P) : x ≤ sup x y :=
  h.toDual_meet.inf_le_left (toDual x) (toDual y)

/-- Every assigned join-directoid satisfies $y \le \mathrm{sup}(x, y)$. -/
theorem le_sup_right (h : IsAssignedJoinDirectoid sup) (x y : P) : y ≤ sup x y :=
  h.toDual_meet.inf_le_right (toDual x) (toDual y)

/-- $\mathrm{sup}(x, y)$ belongs to `upperBounds {x, y}`. -/
theorem mem_upperBounds_pair (h : IsAssignedJoinDirectoid sup) (x y : P) :
    sup x y ∈ upperBounds ({x, y} : Set P) := by
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨h.le_sup_left x y, h.le_sup_right x y⟩

/-- Any poset admitting an assigned join-directoid is upward-directed (`IsDirectedOrder`). -/
theorem isDirectedOrder (h : IsAssignedJoinDirectoid sup) : IsDirectedOrder P :=
  ⟨fun x y ↦ ⟨sup x y, h.le_sup_left x y, h.le_sup_right x y⟩⟩

/-- Fixed-point characterization of common upper bounds:
$c \in \mathrm{upperBounds}\{a, b\} \iff \mathrm{sup}(\mathrm{sup}(a, c), \mathrm{sup}(b, c)) = c$.
-/
theorem mem_upperBounds_pair_iff (h : IsAssignedJoinDirectoid sup) {a b c : P} :
    c ∈ upperBounds ({a, b} : Set P) ↔ sup (sup a c) (sup b c) = c := by
  have hdual := h.toDual_meet.mem_lowerBounds_pair_iff (a := toDual a) (b := toDual b)
    (c := toDual c)
  simpa only [mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, OrderDual.toDual_le_toDual, OrderDual.toDual_inj,
    OrderDual.ofDual_toDual] using hdual

/-- Polynomial range characterization of the binary upper cone:
$\mathrm{upperBounds}\{a, b\} = \{ \mathrm{sup}(\mathrm{sup}(a, x), \mathrm{sup}(b, x)) \mid
x \in P \}$. -/
theorem upperBounds_pair_eq_range (h : IsAssignedJoinDirectoid sup) (a b : P) :
    upperBounds ({a, b} : Set P) = Set.range (fun x : P ↦ sup (sup a x) (sup b x)) := by
  ext c
  refine ⟨fun hc ↦ ⟨c, h.mem_upperBounds_pair_iff.mp hc⟩, fun ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨(h.le_sup_left a x).trans (h.le_sup_left _ _),
    (h.le_sup_left b x).trans (h.le_sup_right _ _)⟩

end IsAssignedJoinDirectoid

/-- **Ježek–Quackenbush prescription characterization** of assigned join-directoids. -/
theorem isAssignedJoinDirectoid_iff_prescription :
    IsAssignedJoinDirectoid sup ↔
      (∀ x y, sup x y = sup y x) ∧ (∀ x y, x ≤ y → sup x y = y) ∧
      (∀ x y, sup x y ∈ upperBounds {x, y}) := by
  rw [isAssignedJoinDirectoid_iff_toDual, isAssignedMeetDirectoid_iff_prescription]
  simp only [OrderDual.forall, OrderDual.toDual_inj, OrderDual.ofDual_toDual,
    OrderDual.toDual_le_toDual, mem_lowerBounds, mem_upperBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine and_congr_right fun hcomm ↦ and_congr ?_ Iff.rfl
  exact ⟨fun h x y hxy ↦ (hcomm x y).trans (h y x hxy),
    fun h x y hyx ↦ (hcomm x y).trans (h y x hyx)⟩

end AssignedJoinBasic

/-- In any join-semilattice, `(· ⊔ ·)` is an assigned join-directoid. -/
@[simp] theorem isAssignedJoinDirectoid_sup {P : Type*} [SemilatticeSup P] :
    IsAssignedJoinDirectoid ((· ⊔ ·) : P → P → P) :=
  isAssignedJoinDirectoid_iff_toDual.mpr (isAssignedMeetDirectoid_inf (P := Pᵒᵈ))

/-- Every directed poset admits an assigned commutative join-directoid. -/
theorem exists_isAssignedJoinDirectoid (P : Type*) [PartialOrder P] [IsDirectedOrder P] :
    ∃ sup : P → P → P, IsAssignedJoinDirectoid sup := by
  obtain ⟨infDual, hDual⟩ := exists_isAssignedMeetDirectoid Pᵒᵈ
  exact ⟨fun x y ↦ ofDual (infDual (toDual x) (toDual y)),
    isAssignedJoinDirectoid_iff_toDual.mpr hDual⟩

/-- Canonical choice of an assigned commutative join-directoid operation on a directed poset. -/
noncomputable def assignedJoinDirectoidOp {P : Type*} [PartialOrder P] [IsDirectedOrder P] :
    P → P → P := (exists_isAssignedJoinDirectoid P).choose

/-- `Order.assignedJoinDirectoidOp` is an assigned commutative join-directoid on $P$. -/
@[simp] theorem isAssignedJoinDirectoid_assignedJoinDirectoidOp {P : Type*} [PartialOrder P]
    [IsDirectedOrder P] : IsAssignedJoinDirectoid (assignedJoinDirectoidOp (P := P)) :=
  (exists_isAssignedJoinDirectoid P).choose_spec

/-- **Uniqueness of poset reconstruction** from an assigned join-directoid. -/
theorem eq_of_isAssignedJoinDirectoid {P : Type*} {inst₁ inst₂ : PartialOrder P}
    {sup : P → P → P} (h₁ : @IsAssignedJoinDirectoid P inst₁ sup)
    (h₂ : @IsAssignedJoinDirectoid P inst₂ sup) : inst₁ = inst₂ :=
  @PartialOrder.ext P inst₁ inst₂ fun _ _ ↦
    (@IsAssignedJoinDirectoid.le_iff P inst₁ sup h₁ _ _).trans
      (@IsAssignedJoinDirectoid.le_iff P inst₂ sup h₂ _ _).symm

/-! ### 3. Six-Element Bowtie Non-Uniqueness Witness -/

/-- Six-element bounded **bowtie poset** $B_6 = \{\bot, b_0, b_1, a_0, a_1, \top\}$ with
$\bot < \{b_0, b_1\} < \{a_0, a_1\} < \top$ and every $b_i < a_j$, witnessing non-uniqueness of
assigned directoids and non-associativity of $\lambda$-lattices. -/
inductive BowtiePoset : Type
  /-- Bottom element $\bot$. -/ | bot
  /-- Lower-left bowtie element $b_0$. -/ | lowLeft
  /-- Lower-right bowtie element $b_1$. -/ | lowRight
  /-- Upper-left bowtie element $a_0$. -/ | highLeft
  /-- Upper-right bowtie element $a_1$. -/ | highRight
  /-- Top element $\top$. -/ | top
  deriving DecidableEq

namespace BowtiePoset

/-- Default element `BowtiePoset.bot`. -/
instance instInhabited : Inhabited BowtiePoset := ⟨.bot⟩

/-- Boolean order predicate on `BowtiePoset`. -/
@[expose] def leBool : BowtiePoset → BowtiePoset → Bool
  | .bot, _ | _, .top => true
  | .lowLeft, .lowLeft | .lowLeft, .highLeft | .lowLeft, .highRight => true
  | .lowRight, .lowRight | .lowRight, .highLeft | .lowRight, .highRight => true
  | .highLeft, .highLeft | .highRight, .highRight => true
  | _, _ => false

/-- Partial order structure on `BowtiePoset`. -/
instance instPartialOrder : PartialOrder BowtiePoset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidable `≤` relation on `BowtiePoset`. -/
instance instDecidableLE : DecidableLE BowtiePoset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- `BowtiePoset` is downward-directed (`IsCodirectedOrder`). -/
instance instIsCodirectedOrder : IsCodirectedOrder BowtiePoset where
  directed x y := ⟨.bot, by cases x <;> rfl, by cases y <;> rfl⟩

/-- `BowtiePoset` is upward-directed (`IsDirectedOrder`). -/
instance instIsDirectedOrder : IsDirectedOrder BowtiePoset where
  directed x y := ⟨.top, by cases x <;> rfl, by cases y <;> rfl⟩

/-- Assigned meet-directoid on `BowtiePoset` sending `{highLeft, highRight}` to `lowLeft`. -/
def infLeft (x y : BowtiePoset) : BowtiePoset :=
  if leBool x y then x else if leBool y x then y else match x, y with
    | .highLeft, .highRight | .highRight, .highLeft => .lowLeft | _, _ => .bot

/-- Assigned meet-directoid on `BowtiePoset` sending `{highLeft, highRight}` to `lowRight`. -/
def infRight (x y : BowtiePoset) : BowtiePoset :=
  if leBool x y then x else if leBool y x then y else match x, y with
    | .highLeft, .highRight | .highRight, .highLeft => .lowRight | _, _ => .bot

/-- Assigned join-directoid on `BowtiePoset` sending `{lowLeft, lowRight}` to `highLeft`. -/
def supLeft (x y : BowtiePoset) : BowtiePoset :=
  if leBool x y then y else if leBool y x then x else match x, y with
    | .lowLeft, .lowRight | .lowRight, .lowLeft => .highLeft | _, _ => .top

private lemma isAssignedMeetDirectoid_of_dec {f : BowtiePoset → BowtiePoset → BowtiePoset}
    (hc : ∀ x y, f x y = f y x) (hle : ∀ x y, x ≤ y → f x y = x)
    (hlb : ∀ x y, f x y ≤ x ∧ f x y ≤ y) : IsAssignedMeetDirectoid f :=
  isAssignedMeetDirectoid_iff_prescription.mpr ⟨hc, hle, fun x y ↦ by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]; exact hlb x y⟩

/-- `BowtiePoset.infLeft` is an assigned commutative meet-directoid. -/
theorem isAssignedMeetDirectoid_infLeft : IsAssignedMeetDirectoid infLeft :=
  isAssignedMeetDirectoid_of_dec (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> decide)

/-- `BowtiePoset.infRight` is an assigned commutative meet-directoid. -/
theorem isAssignedMeetDirectoid_infRight : IsAssignedMeetDirectoid infRight :=
  isAssignedMeetDirectoid_of_dec (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> decide)

/-- `BowtiePoset.infLeft` and `BowtiePoset.infRight` are distinct operations. -/
theorem infLeft_ne_infRight : infLeft ≠ infRight := fun h ↦
  absurd (congrFun (congrFun h .highLeft) .highRight) (by decide)

/-- `BowtiePoset.supLeft` is an assigned commutative join-directoid. -/
theorem isAssignedJoinDirectoid_supLeft : IsAssignedJoinDirectoid supLeft :=
  isAssignedJoinDirectoid_iff_prescription.mpr ⟨fun x y ↦ by cases x <;> cases y <;> rfl,
    fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl,
    fun x y ↦ by
      simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      cases x <;> cases y <;> decide⟩

/-- `BowtiePoset.infLeft` is not associative, separating meet-directoids from semilattices. -/
theorem not_associative_infLeft : ¬ Std.Associative infLeft := fun ⟨h⟩ ↦
  absurd (h .highLeft .highRight .lowRight) (by decide)

end BowtiePoset

/-- Non-uniqueness of assigned commutative meet-directoids on the six-element bowtie poset. -/
theorem exists_ne_isAssignedMeetDirectoid :
    ∃ inf₁ inf₂ : BowtiePoset → BowtiePoset → BowtiePoset,
      inf₁ ≠ inf₂ ∧ IsAssignedMeetDirectoid inf₁ ∧ IsAssignedMeetDirectoid inf₂ :=
  ⟨BowtiePoset.infLeft, BowtiePoset.infRight, BowtiePoset.infLeft_ne_infRight,
    BowtiePoset.isAssignedMeetDirectoid_infLeft, BowtiePoset.isAssignedMeetDirectoid_infRight⟩

end Order
