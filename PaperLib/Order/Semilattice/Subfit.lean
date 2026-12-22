/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Frame.Regular

/-!
# Subfit Semigroups, Subfit Semilattices, Ideal Subfitness, and Yosida Frames

This module develops Pierce's absorbing-element subfitness criterion for multiplicative magmas and
commutative semigroups alongside its order-theoretic specializations to join-semilattices,
meet-semilattices, principal intervals, order-ideal completions, and Yosida frames.

## Main declarations

- `PaperLib.Semigroup.IsAbsorbingElem`, `PaperLib.Semigroup.IsSubfitWith`: two-sided absorbing
  elements and Pierce semigroup subfitness with respect to a distinguished element, uniqueness in
  magmas, existential separation, and `MulEquiv` invariance
  (`PaperLib.MulEquiv.isAbsorbingElem_iff`, `PaperLib.MulEquiv.isSubfitWith_iff`).
- `PaperLib.Order.SupSemigroup`, `PaperLib.Order.MeetSemigroup`: multiplicative semigroup and
  monoid views of `(A, ⊔)` and `(A, ⊓)` with absorbing top and bottom elements.
- `PaperLib.Order.IsJoinSubfit`, `PaperLib.Order.IsMeetSubfit`: join-subfit and meet-subfit
  semilattice typeclasses, Pierce characterizations
  (`PaperLib.Order.isSubfitWith_top_supSemigroup_iff`,
  `PaperLib.Order.isSubfitWith_bot_meetSemigroup_iff`), order duality, `OrderIso` transfer
  (`PaperLib.OrderIso.isJoinSubfit_iff`, `PaperLib.OrderIso.isMeetSubfit_iff`), frame bridge
  `PaperLib.Order.isSubfitFrame_iff_isJoinSubfit`, Boolean algebra instances, and `Fin 3`
  counterexamples.
- `PaperLib.Order.IsJoinSubfitElem`, `PaperLib.Order.IsMeetSubfitElem`: join-subfit and
  meet-subfit elements via principal intervals `Set.Iic a` and `Set.Ici a`, interval-free
  characterizations, boundary laws, duality, and `OrderIso` invariance
  (`PaperLib.OrderIso.isJoinSubfitElem_iff`, `PaperLib.OrderIso.isMeetSubfitElem_iff`).
- `PaperLib.Order.IsIdeallySubfit`, `PaperLib.Order.IsYosidaFrame`: ideal subfitness of
  join-semilattices with `⊥` and Yosida frames, bounded equivalence
  `PaperLib.Order.isIdeallySubfit_iff_isJoinSubfit`, `OrderIso` invariance
  (`PaperLib.OrderIso.isIdeallySubfit_iff`, `PaperLib.OrderIso.isYosidaFrame_iff`,
  `PaperLib.IsCompactElement.map_orderIso`), compact algebraic, coherent, and ideal frame
  characterizations
  (`PaperLib.Order.isYosidaFrame_iff_isJoinSubfit_compactElements_of_isCompactElement_top`,
  `PaperLib.Order.isYosidaFrame_iff_isJoinSubfit_compactElements`,
  `PaperLib.Order.Ideal.isYosidaFrame_iff_isJoinSubfit`), regularity bridge
  `PaperLib.Order.IsRegularFrame.isYosidaFrame` yielding `PaperLib.Order.instIsYosidaFrameSet`,
  and `Fin 3` counterexample `PaperLib.Order.not_isYosidaFrame_fin_three`.

## References

- J. Picado and A. Pultr, *Frames and Locales: Topology without points*,
  Frontiers in Mathematics, Birkhäuser, 2012, `doi:10.1007/978-3-0348-0154-6`.
- P. T. Johnstone, *Stone Spaces*, Cambridge Studies in Advanced Mathematics **3**,
  Cambridge University Press, 1982, ISBN `0-521-23893-5`.
- J. R. Isbell, *Atomless parts of spaces*, Mathematica Scandinavica **31** (1972), 5–32,
  `doi:10.7146/math.scand.a-11409`.
- J. Martínez and E. R. Zenk, *Yosida frames*, Journal of Pure and Applied Algebra **204**
  (2005), 473–492, `doi:10.1016/j.jpaa.2005.05.010`.
* Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland,
  *Subfitness in distributive (semi)lattices*, arXiv:2404.06071 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib

namespace Semigroup
section Mul
variable {G : Type*} [Mul G]

/-- An element `z : G` of a multiplicative type is *absorbing* (two-sided) if `x * z = z` and
`z * x = z` for every `x : G`. -/
@[expose] def IsAbsorbingElem (z : G) : Prop := ∀ x : G, x * z = z ∧ z * x = z

/-- Unfolding equation for `PaperLib.Semigroup.IsAbsorbingElem`. -/
theorem isAbsorbingElem_def (z : G) :
    IsAbsorbingElem z = (∀ x : G, x * z = z ∧ z * x = z) := rfl

@[grind =] theorem isAbsorbingElem_iff {z : G} :
    IsAbsorbingElem z ↔ ∀ x : G, x * z = z ∧ z * x = z := Iff.rfl

/-- Right-absorption law `x * z = z` for an absorbing element `z`. -/
theorem IsAbsorbingElem.mul_right {z : G} (hz : IsAbsorbingElem z) (x : G) : x * z = z :=
  (hz x).1

/-- Left-absorption law `z * x = z` for an absorbing element `z`. -/
theorem IsAbsorbingElem.mul_left {z : G} (hz : IsAbsorbingElem z) (x : G) : z * x = z :=
  (hz x).2

/-- A magma has at most one absorbing element. -/
theorem IsAbsorbingElem.unique {z₁ z₂ : G} (h₁ : IsAbsorbingElem z₁) (h₂ : IsAbsorbingElem z₂) :
    z₁ = z₂ :=
  (h₁.mul_left z₂).symm.trans (h₂.mul_right z₁)

/-- Pierce subfitness of a multiplicative type `G` with respect to `z : G`: distinct elements are
separated by their right `z`-annihilator sets `{c : G | a * c = z}`. -/
@[expose] def IsSubfitWith (z : G) : Prop :=
  ∀ ⦃a b : G⦄, {c : G | a * c = z} = {c : G | b * c = z} → a = b

/-- Unfolding equation for `PaperLib.Semigroup.IsSubfitWith`. -/
theorem isSubfitWith_def (z : G) :
    IsSubfitWith z = (∀ ⦃a b : G⦄, {c : G | a * c = z} = {c : G | b * c = z} → a = b) := rfl

@[grind =] theorem isSubfitWith_iff {z : G} :
    IsSubfitWith z ↔ ∀ ⦃a b : G⦄, {c : G | a * c = z} = {c : G | b * c = z} → a = b := Iff.rfl

/-- Elimination rule for `PaperLib.Semigroup.IsSubfitWith`. -/
theorem IsSubfitWith.eq_of_setOf_mul_eq {z a b : G} (hz : IsSubfitWith z)
    (h : {c : G | a * c = z} = {c : G | b * c = z}) : a = b := hz h

/-- `PaperLib.Semigroup.IsSubfitWith z` holds if and only if every pair of distinct elements
`a ≠ b` admits a witness `c : G` such that exactly one of `a * c` and `b * c` equals `z`. -/
theorem isSubfitWith_iff_exists_sep {z : G} :
    IsSubfitWith z ↔
      ∀ ⦃a b : G⦄, a ≠ b → ∃ c : G, (a * c = z ∧ b * c ≠ z) ∨ (a * c ≠ z ∧ b * c = z) := by
  rw [isSubfitWith_iff]
  refine ⟨fun hz a b hab ↦ ?_, fun hsep a b hset ↦ ?_⟩
  · by_contra! h
    refine hab (hz (Set.ext fun c ↦
      ⟨fun hac ↦ (h c).1 hac, fun hbc ↦ Classical.byContradiction fun hac ↦ (h c).2 hac hbc⟩))
  · by_contra hab
    obtain ⟨c, ⟨hac, hbc⟩ | ⟨hac, hbc⟩⟩ := hsep hab
    · exact hbc ((Set.ext_iff.mp hset c).mp hac)
    · exact hac ((Set.ext_iff.mp hset c).mpr hbc)
end Mul

section CommMagma
variable {G : Type*} [CommMagma G]

/-- In a commutative magma, right-absorption suffices for
`PaperLib.Semigroup.IsAbsorbingElem`. -/
theorem isAbsorbingElem_iff_mul_right {z : G} :
    IsAbsorbingElem z ↔ ∀ x : G, x * z = z :=
  ⟨fun hz x ↦ hz.mul_right x, fun hz x ↦ ⟨hz x, (mul_comm z x).trans (hz x)⟩⟩
end CommMagma
end Semigroup

namespace MulEquiv
section SubfitTransfer
private lemma isSubfitWith_of_mulEquiv {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) {z : G}
    (hz : Semigroup.IsSubfitWith (e z)) : Semigroup.IsSubfitWith z := by
  intro a b hset
  refine e.injective (hz (Set.ext fun d ↦ ?_))
  change e a * d = e z ↔ e b * d = e z
  rw [← e.apply_symm_apply d, ← map_mul, ← map_mul, e.injective.eq_iff, e.injective.eq_iff]
  exact Set.ext_iff.mp hset (e.symm d)

/-- Multiplicative isomorphisms preserve `PaperLib.Semigroup.IsAbsorbingElem`. -/
theorem isAbsorbingElem_iff {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) {z : G} :
    Semigroup.IsAbsorbingElem (e z) ↔ Semigroup.IsAbsorbingElem z := by
  rw [Semigroup.isAbsorbingElem_iff, Semigroup.isAbsorbingElem_iff]
  refine ⟨fun h x ↦ ⟨e.injective (by rw [map_mul, (h (e x)).1]),
      e.injective (by rw [map_mul, (h (e x)).2])⟩, fun h y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact ⟨by rw [← map_mul, (h x).1], by rw [← map_mul, (h x).2]⟩

/-- Multiplicative isomorphisms preserve Pierce's `PaperLib.Semigroup.IsSubfitWith`
condition. -/
@[simp, grind =] theorem isSubfitWith_iff {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) {z : G} :
    Semigroup.IsSubfitWith (e z) ↔ Semigroup.IsSubfitWith z :=
  ⟨isSubfitWith_of_mulEquiv e,
    fun hz ↦ isSubfitWith_of_mulEquiv e.symm (by rwa [e.symm_apply_apply])⟩
end SubfitTransfer
end MulEquiv

namespace Order

/-- Multiplicative wrapper on `A` viewing binary join `⊔` as commutative semigroup
multiplication. -/
@[ext]
structure SupSemigroup (A : Type*) where
  /-- Underlying element of `A`. -/
  val : A

namespace SupSemigroup
section TypeWrapper
variable {A : Type*}

variable (A) in
/-- Canonical equivalence between `PaperLib.Order.SupSemigroup A` and `A`. -/
@[expose] def equiv : SupSemigroup A ≃ A where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding equation for `PaperLib.Order.SupSemigroup.equiv`. -/
theorem equiv_def (A : Type*) : equiv A = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : SupSemigroup A) : equiv A x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (a : A) : (equiv A).symm a = ⟨a⟩ := rfl
end TypeWrapper

section SemilatticeSup
variable {A : Type*} [SemilatticeSup A]
/-- Commutative semigroup structure on `PaperLib.Order.SupSemigroup A` with multiplication given
by `⊔`. -/
instance instCommSemigroup : CommSemigroup (SupSemigroup A) where
  mul x y := ⟨x.val ⊔ y.val⟩
  mul_assoc x y z := SupSemigroup.ext (sup_assoc x.val y.val z.val)
  mul_comm x y := SupSemigroup.ext (sup_comm x.val y.val)

@[simp, grind =] theorem mul_val (x y : SupSemigroup A) : (x * y).val = x.val ⊔ y.val := rfl

@[simp, grind =] theorem mk_mul_mk (a b : A) : (⟨a⟩ : SupSemigroup A) * ⟨b⟩ = ⟨a ⊔ b⟩ := rfl

@[simp] theorem mul_self (x : SupSemigroup A) : x * x = x := SupSemigroup.ext (sup_idem x.val)
end SemilatticeSup

section OrderBot
variable {A : Type*} [SemilatticeSup A] [OrderBot A]
/-- Commutative monoid structure on `PaperLib.Order.SupSemigroup A` with identity element `⟨⊥⟩`.
-/
instance instCommMonoid : CommMonoid (SupSemigroup A) where
  one := ⟨⊥⟩
  one_mul x := SupSemigroup.ext (bot_sup_eq x.val)
  mul_one x := SupSemigroup.ext (sup_bot_eq x.val)

/-- Unfolding equation for `1 : PaperLib.Order.SupSemigroup A`. -/
theorem one_def : (1 : SupSemigroup A) = ⟨⊥⟩ := rfl

@[simp, grind =] theorem one_val : (1 : SupSemigroup A).val = ⊥ := rfl
end OrderBot

section OrderTop
variable {A : Type*} [SemilatticeSup A] [OrderTop A]
/-- In a join-semilattice with top, `⟨⊤⟩` is an absorbing element of
`PaperLib.Order.SupSemigroup A`. -/
theorem isAbsorbingElem_top : Semigroup.IsAbsorbingElem (⟨⊤⟩ : SupSemigroup A) :=
  fun x ↦ ⟨SupSemigroup.ext (sup_top_eq x.val), SupSemigroup.ext (top_sup_eq x.val)⟩
end OrderTop
end SupSemigroup

/-- Multiplicative wrapper on `A` viewing binary meet `⊓` as commutative semigroup
multiplication. -/
@[ext]
structure MeetSemigroup (A : Type*) where
  /-- Underlying element of `A`. -/
  val : A

namespace MeetSemigroup
section TypeWrapper
variable {A : Type*}
variable (A) in
/-- Canonical equivalence between `PaperLib.Order.MeetSemigroup A` and `A`. -/
@[expose] def equiv : MeetSemigroup A ≃ A where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding equation for `PaperLib.Order.MeetSemigroup.equiv`. -/
theorem equiv_def (A : Type*) : equiv A = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : MeetSemigroup A) : equiv A x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (a : A) : (equiv A).symm a = ⟨a⟩ := rfl
end TypeWrapper

section SemilatticeInf
variable {A : Type*} [SemilatticeInf A]
/-- Commutative semigroup structure on `PaperLib.Order.MeetSemigroup A` with multiplication given
by `⊓`. -/
instance instCommSemigroup : CommSemigroup (MeetSemigroup A) where
  mul x y := ⟨x.val ⊓ y.val⟩
  mul_assoc x y z := MeetSemigroup.ext (inf_assoc x.val y.val z.val)
  mul_comm x y := MeetSemigroup.ext (inf_comm x.val y.val)

@[simp, grind =] theorem mul_val (x y : MeetSemigroup A) : (x * y).val = x.val ⊓ y.val := rfl

@[simp, grind =] theorem mk_mul_mk (a b : A) : (⟨a⟩ : MeetSemigroup A) * ⟨b⟩ = ⟨a ⊓ b⟩ := rfl

@[simp] theorem mul_self (x : MeetSemigroup A) : x * x = x := MeetSemigroup.ext (inf_idem x.val)
end SemilatticeInf

section OrderTop
variable {A : Type*} [SemilatticeInf A] [OrderTop A]
/-- Commutative monoid structure on `PaperLib.Order.MeetSemigroup A` with identity element `⟨⊤⟩`.
-/
instance instCommMonoid : CommMonoid (MeetSemigroup A) where
  one := ⟨⊤⟩
  one_mul x := MeetSemigroup.ext (top_inf_eq x.val)
  mul_one x := MeetSemigroup.ext (inf_top_eq x.val)

/-- Unfolding equation for `1 : PaperLib.Order.MeetSemigroup A`. -/
theorem one_def : (1 : MeetSemigroup A) = ⟨⊤⟩ := rfl

@[simp, grind =] theorem one_val : (1 : MeetSemigroup A).val = ⊤ := rfl
end OrderTop

section OrderBot
variable {A : Type*} [SemilatticeInf A] [OrderBot A]

/-- In a meet-semilattice with bottom, `⟨⊥⟩` is an absorbing element of
`PaperLib.Order.MeetSemigroup A`. -/
theorem isAbsorbingElem_bot : Semigroup.IsAbsorbingElem (⟨⊥⟩ : MeetSemigroup A) :=
  fun x ↦ ⟨MeetSemigroup.ext (inf_bot_eq x.val), MeetSemigroup.ext (bot_inf_eq x.val)⟩
end OrderBot
end MeetSemigroup

section JoinAndMeetSubfitClasses
/-- A join-semilattice `A` with top element `⊤` is *join-subfit* if `(∀ c, a ⊔ c = ⊤ → b ⊔ c = ⊤)`
implies `a ≤ b` for all `a, b : A`. -/
class IsJoinSubfit (A : Type*) [SemilatticeSup A] [OrderTop A] : Prop where
  /-- Join-subfitness implication criterion. -/
  le_of_forall_sup_eq_top : ∀ ⦃a b : A⦄, (∀ c : A, a ⊔ c = ⊤ → b ⊔ c = ⊤) → a ≤ b

/-- A meet-semilattice `A` with bottom element `⊥` is *meet-subfit* if
`(∀ c, b ⊓ c = ⊥ → a ⊓ c = ⊥)` implies `a ≤ b` for all `a, b : A`. -/
class IsMeetSubfit (A : Type*) [SemilatticeInf A] [OrderBot A] : Prop where
  /-- Meet-subfitness implication criterion. -/
  le_of_forall_inf_eq_bot : ∀ ⦃a b : A⦄, (∀ c : A, b ⊓ c = ⊥ → a ⊓ c = ⊥) → a ≤ b
end JoinAndMeetSubfitClasses

section JoinSubfitCalculus
variable {A : Type*} [SemilatticeSup A] [OrderTop A]

@[grind =] theorem isJoinSubfit_iff :
    IsJoinSubfit A ↔ ∀ ⦃a b : A⦄, (∀ c : A, a ⊔ c = ⊤ → b ⊔ c = ⊤) → a ≤ b :=
  ⟨fun h ↦ h.le_of_forall_sup_eq_top, fun h ↦ ⟨h⟩⟩

/-- Contrapositive characterization of `PaperLib.Order.IsJoinSubfit` with `v ⊔ c ≠ ⊤`. -/
theorem isJoinSubfit_iff_exists_sup_eq_top_and_ne_top :
    IsJoinSubfit A ↔ ∀ ⦃u v : A⦄, ¬ u ≤ v → ∃ c : A, u ⊔ c = ⊤ ∧ v ⊔ c ≠ ⊤ := by
  rw [isJoinSubfit_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h a b hab ↦ ?_⟩
  · by_contra! hc; exact huv (h hc)
  · by_contra hab'; obtain ⟨c, hac, hbc⟩ := h hab'; exact hbc (hab c hac)

/-- Contrapositive characterization of `PaperLib.Order.IsJoinSubfit` with `v ⊔ c < ⊤`. -/
theorem isJoinSubfit_iff_exists_sup_eq_top_and_lt_top :
    IsJoinSubfit A ↔ ∀ ⦃u v : A⦄, ¬ u ≤ v → ∃ c : A, u ⊔ c = ⊤ ∧ v ⊔ c < ⊤ := by
  simp_rw [isJoinSubfit_iff_exists_sup_eq_top_and_ne_top, lt_top_iff_ne_top]

/-- Witness extraction for `PaperLib.Order.IsJoinSubfit` with `v ⊔ c ≠ ⊤`. -/
theorem IsJoinSubfit.exists_sup_eq_top_and_ne_top [IsJoinSubfit A] {u v : A} (huv : ¬ u ≤ v) :
    ∃ c : A, u ⊔ c = ⊤ ∧ v ⊔ c ≠ ⊤ :=
  isJoinSubfit_iff_exists_sup_eq_top_and_ne_top.mp ‹_› huv

/-- Witness extraction for `PaperLib.Order.IsJoinSubfit` with `v ⊔ c < ⊤`. -/
theorem IsJoinSubfit.exists_sup_eq_top_and_lt_top [IsJoinSubfit A] {u v : A} (huv : ¬ u ≤ v) :
    ∃ c : A, u ⊔ c = ⊤ ∧ v ⊔ c < ⊤ :=
  isJoinSubfit_iff_exists_sup_eq_top_and_lt_top.mp ‹_› huv

/-- Pierce characterization of `PaperLib.Order.IsJoinSubfit`: elements are uniquely determined by
the set of elements joining with them to `⊤`. -/
theorem isJoinSubfit_iff_setOf_sup_eq_top :
    IsJoinSubfit A ↔ ∀ ⦃a b : A⦄, {c : A | a ⊔ c = ⊤} = {c : A | b ⊔ c = ⊤} → a = b := by
  rw [isJoinSubfit_iff]
  refine ⟨fun h a b hset ↦ le_antisymm
      (h fun c hac ↦ (Set.ext_iff.mp hset c).mp hac)
      (h fun c hbc ↦ (Set.ext_iff.mp hset c).mpr hbc),
    fun hp a b hab ↦ sup_eq_right.mp (hp (Set.ext fun c ↦ ⟨fun habc ↦ ?_, fun hbc ↦ ?_⟩))⟩
  · have hbb : b ⊔ (b ⊔ c) = ⊤ := hab (b ⊔ c) (sup_assoc a b c ▸ habc)
    rwa [← sup_assoc, sup_idem] at hbb
  · change (a ⊔ b) ⊔ c = ⊤
    have hbc' : b ⊔ c = ⊤ := hbc
    rw [sup_assoc, hbc', sup_top_eq]

/-- `PaperLib.Order.SupSemigroup A` is Pierce-subfit with respect to `⟨⊤⟩` if and only if `A` is
join-subfit. -/
@[simp, grind =] theorem isSubfitWith_top_supSemigroup_iff :
    Semigroup.IsSubfitWith (⟨⊤⟩ : SupSemigroup A) ↔ IsJoinSubfit A := by
  rw [Semigroup.isSubfitWith_iff, isJoinSubfit_iff_setOf_sup_eq_top]
  refine ⟨fun h a b hset ↦ ?_, fun h x y hset ↦ SupSemigroup.ext ?_⟩
  · have hset' : {c : SupSemigroup A | (⟨a⟩ : SupSemigroup A) * c = ⟨⊤⟩} =
        {c : SupSemigroup A | (⟨b⟩ : SupSemigroup A) * c = ⟨⊤⟩} := by
      ext ⟨c⟩; simpa [SupSemigroup.ext_iff] using Set.ext_iff.mp hset c
    exact congr_arg SupSemigroup.val (h hset')
  · exact h (Set.ext fun c ↦ by simpa [SupSemigroup.ext_iff] using Set.ext_iff.mp hset ⟨c⟩)
end JoinSubfitCalculus

section OrderDualSubfit
/-- The order dual `Aᵒᵈ` of a join-subfit semilattice is meet-subfit. -/
instance instIsMeetSubfitOrderDual {A : Type*} [SemilatticeSup A] [OrderTop A] [IsJoinSubfit A] :
    IsMeetSubfit Aᵒᵈ where
  le_of_forall_inf_eq_bot a b h :=
    IsJoinSubfit.le_of_forall_sup_eq_top (A := A)
      (a := OrderDual.ofDual b) (b := OrderDual.ofDual a) fun c hc ↦ h (OrderDual.toDual c) hc

/-- The order dual `Aᵒᵈ` of a meet-subfit semilattice is join-subfit. -/
instance instIsJoinSubfitOrderDual {A : Type*} [SemilatticeInf A] [OrderBot A] [IsMeetSubfit A] :
    IsJoinSubfit Aᵒᵈ where
  le_of_forall_sup_eq_top a b h :=
    IsMeetSubfit.le_of_forall_inf_eq_bot (A := A)
      (a := OrderDual.ofDual b) (b := OrderDual.ofDual a) fun c hc ↦ h (OrderDual.toDual c) hc

/-- `Aᵒᵈ` is meet-subfit if and only if `A` is join-subfit. -/
theorem isMeetSubfit_orderDual_iff {A : Type*} [SemilatticeSup A] [OrderTop A] :
    IsMeetSubfit Aᵒᵈ ↔ IsJoinSubfit A :=
  ⟨fun h ↦ ⟨fun a b hab ↦
      @IsMeetSubfit.le_of_forall_inf_eq_bot Aᵒᵈ _ _ h
        (OrderDual.toDual b) (OrderDual.toDual a) fun c hc ↦ hab (OrderDual.ofDual c) hc⟩,
    fun _ ↦ inferInstance⟩

/-- `Aᵒᵈ` is join-subfit if and only if `A` is meet-subfit. -/
theorem isJoinSubfit_orderDual_iff {A : Type*} [SemilatticeInf A] [OrderBot A] :
    IsJoinSubfit Aᵒᵈ ↔ IsMeetSubfit A :=
  ⟨fun h ↦ ⟨fun a b hab ↦
      @IsJoinSubfit.le_of_forall_sup_eq_top Aᵒᵈ _ _ h
        (OrderDual.toDual b) (OrderDual.toDual a) fun c hc ↦ hab (OrderDual.ofDual c) hc⟩,
    fun _ ↦ inferInstance⟩
end OrderDualSubfit

section MeetSubfitCalculus
variable {A : Type*} [SemilatticeInf A] [OrderBot A]

@[grind =] theorem isMeetSubfit_iff :
    IsMeetSubfit A ↔ ∀ ⦃a b : A⦄, (∀ c : A, b ⊓ c = ⊥ → a ⊓ c = ⊥) → a ≤ b :=
  ⟨fun h ↦ h.le_of_forall_inf_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Contrapositive characterization of `PaperLib.Order.IsMeetSubfit` with `v ⊓ c ≠ ⊥`. -/
theorem isMeetSubfit_iff_exists_inf_eq_bot_and_ne_bot :
    IsMeetSubfit A ↔ ∀ ⦃u v : A⦄, ¬ v ≤ u → ∃ c : A, u ⊓ c = ⊥ ∧ v ⊓ c ≠ ⊥ := by
  rw [← isJoinSubfit_orderDual_iff, isJoinSubfit_iff_exists_sup_eq_top_and_ne_top]
  exact ⟨fun h u v hvu ↦ h (u := OrderDual.toDual u) (v := OrderDual.toDual v) hvu,
    fun h u v huv ↦ h (u := OrderDual.ofDual u) (v := OrderDual.ofDual v) huv⟩

/-- Contrapositive characterization of `PaperLib.Order.IsMeetSubfit` with `⊥ < v ⊓ c`. -/
theorem isMeetSubfit_iff_exists_inf_eq_bot_and_bot_lt :
    IsMeetSubfit A ↔ ∀ ⦃u v : A⦄, ¬ v ≤ u → ∃ c : A, u ⊓ c = ⊥ ∧ ⊥ < v ⊓ c := by
  simp_rw [isMeetSubfit_iff_exists_inf_eq_bot_and_ne_bot, bot_lt_iff_ne_bot]

/-- Witness extraction for `PaperLib.Order.IsMeetSubfit` with `v ⊓ c ≠ ⊥`. -/
theorem IsMeetSubfit.exists_inf_eq_bot_and_ne_bot [IsMeetSubfit A] {u v : A} (hvu : ¬ v ≤ u) :
    ∃ c : A, u ⊓ c = ⊥ ∧ v ⊓ c ≠ ⊥ :=
  isMeetSubfit_iff_exists_inf_eq_bot_and_ne_bot.mp ‹_› hvu

/-- Witness extraction for `PaperLib.Order.IsMeetSubfit` with `⊥ < v ⊓ c`. -/
theorem IsMeetSubfit.exists_inf_eq_bot_and_bot_lt [IsMeetSubfit A] {u v : A} (hvu : ¬ v ≤ u) :
    ∃ c : A, u ⊓ c = ⊥ ∧ ⊥ < v ⊓ c :=
  isMeetSubfit_iff_exists_inf_eq_bot_and_bot_lt.mp ‹_› hvu

/-- Pierce characterization of `PaperLib.Order.IsMeetSubfit`: elements are uniquely determined by
the set of elements meeting them to `⊥`. -/
theorem isMeetSubfit_iff_setOf_inf_eq_bot :
    IsMeetSubfit A ↔ ∀ ⦃a b : A⦄, {c : A | a ⊓ c = ⊥} = {c : A | b ⊓ c = ⊥} → a = b := by
  rw [← isJoinSubfit_orderDual_iff, isJoinSubfit_iff_setOf_sup_eq_top]
  exact ⟨fun h a b hset ↦ congr_arg OrderDual.ofDual
      (h (a := OrderDual.toDual a) (b := OrderDual.toDual b) hset),
    fun h a b hset ↦ congr_arg OrderDual.toDual
      (h (a := OrderDual.ofDual a) (b := OrderDual.ofDual b) hset)⟩

/-- `PaperLib.Order.MeetSemigroup A` is Pierce-subfit with respect to `⟨⊥⟩` if and only if `A` is
meet-subfit. -/
@[simp, grind =] theorem isSubfitWith_bot_meetSemigroup_iff :
    Semigroup.IsSubfitWith (⟨⊥⟩ : MeetSemigroup A) ↔ IsMeetSubfit A := by
  rw [Semigroup.isSubfitWith_iff, isMeetSubfit_iff_setOf_inf_eq_bot]
  refine ⟨fun h a b hset ↦ ?_, fun h x y hset ↦ MeetSemigroup.ext ?_⟩
  · have hset' : {c : MeetSemigroup A | (⟨a⟩ : MeetSemigroup A) * c = ⟨⊥⟩} =
        {c : MeetSemigroup A | (⟨b⟩ : MeetSemigroup A) * c = ⟨⊥⟩} := by
      ext ⟨c⟩; simpa [MeetSemigroup.ext_iff] using Set.ext_iff.mp hset c
    exact congr_arg MeetSemigroup.val (h hset')
  · exact h (Set.ext fun c ↦ by simpa [MeetSemigroup.ext_iff] using Set.ext_iff.mp hset ⟨c⟩)
end MeetSubfitCalculus

end Order

section OrderIsoTransfer
private lemma isJoinSubfit_of_orderIso {A B : Type*} [SemilatticeSup A] [OrderTop A]
    [SemilatticeSup B] [OrderTop B] (e : A ≃o B) [Order.IsJoinSubfit A] :
    Order.IsJoinSubfit B where
  le_of_forall_sup_eq_top a b hab := by
    rw [← e.symm.le_iff_le]
    refine Order.IsJoinSubfit.le_of_forall_sup_eq_top fun c hc ↦ ?_
    have hfc : a ⊔ e c = ⊤ := by
      rw [← e.apply_symm_apply a, ← map_sup, hc, map_top]
    have hfb : b ⊔ e c = ⊤ := hab (e c) hfc
    rw [← e.symm_apply_apply c, ← map_sup, hfb, map_top]

/-- Order isomorphisms preserve `PaperLib.Order.IsJoinSubfit`. -/
theorem OrderIso.isJoinSubfit_iff {A B : Type*} [SemilatticeSup A] [OrderTop A]
    [SemilatticeSup B] [OrderTop B] (e : A ≃o B) :
    Order.IsJoinSubfit A ↔ Order.IsJoinSubfit B :=
  ⟨fun h ↦ @isJoinSubfit_of_orderIso A B _ _ _ _ e h,
    fun h ↦ @isJoinSubfit_of_orderIso B A _ _ _ _ e.symm h⟩

/-- Order isomorphisms preserve `PaperLib.Order.IsMeetSubfit`. -/
theorem OrderIso.isMeetSubfit_iff {A B : Type*} [SemilatticeInf A] [OrderBot A]
    [SemilatticeInf B] [OrderBot B] (e : A ≃o B) :
    Order.IsMeetSubfit A ↔ Order.IsMeetSubfit B := by
  rw [← Order.isJoinSubfit_orderDual_iff, ← Order.isJoinSubfit_orderDual_iff (A := B)]
  exact PaperLib.OrderIso.isJoinSubfit_iff e.dual
end OrderIsoTransfer

namespace Order

section FrameAndBenchmarks
/-- Every subfit frame is a join-subfit semilattice. -/
instance IsSubfitFrame.toIsJoinSubfit {L : Type*} [_root_.Order.Frame L]
    [_root_.Order.IsSubfitFrame L] : IsJoinSubfit L where
  le_of_forall_sup_eq_top := _root_.Order.IsSubfitFrame.le_of_forall_sup_eq_top

/-- Every join-subfit frame satisfies `Order.IsSubfitFrame` (stated as a theorem rather than an
instance to avoid a typeclass cycle with `PaperLib.Order.IsSubfitFrame.toIsJoinSubfit`). -/
theorem IsJoinSubfit.isSubfitFrame {L : Type*} [_root_.Order.Frame L] [IsJoinSubfit L] :
    _root_.Order.IsSubfitFrame L :=
  _root_.Order.isSubfitFrame_iff.mpr IsJoinSubfit.le_of_forall_sup_eq_top

/-- On any frame `L`, point-free frame subfitness `Order.IsSubfitFrame L` coincides with
semilattice join-subfitness `PaperLib.Order.IsJoinSubfit L`. -/
@[grind =] theorem isSubfitFrame_iff_isJoinSubfit {L : Type*} [_root_.Order.Frame L] :
    _root_.Order.IsSubfitFrame L ↔ IsJoinSubfit L :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ IsJoinSubfit.isSubfitFrame⟩

/-- Every subsingleton join-semilattice with top is join-subfit. -/
instance instIsJoinSubfitOfSubsingleton {A : Type*} [SemilatticeSup A] [OrderTop A]
    [Subsingleton A] : IsJoinSubfit A where
  le_of_forall_sup_eq_top a b _ := Subsingleton.elim a b ▸ le_rfl

/-- Every subsingleton meet-semilattice with bottom is meet-subfit. -/
instance instIsMeetSubfitOfSubsingleton {A : Type*} [SemilatticeInf A] [OrderBot A]
    [Subsingleton A] : IsMeetSubfit A where
  le_of_forall_inf_eq_bot a b _ := Subsingleton.elim a b ▸ le_rfl

/-- Every Boolean algebra is join-subfit. -/
instance instIsJoinSubfitOfBooleanAlgebra {B : Type*} [BooleanAlgebra B] : IsJoinSubfit B where
  le_of_forall_sup_eq_top a b h := by
    have hb : b ⊔ aᶜ = ⊤ := h aᶜ sup_compl_eq_top
    calc a = a ⊓ ⊤ := (inf_top_eq a).symm
      _ = a ⊓ (b ⊔ aᶜ) := by rw [hb]
      _ = (a ⊓ b) ⊔ (a ⊓ aᶜ) := inf_sup_left a b aᶜ
      _ = (a ⊓ b) ⊔ ⊥ := by rw [inf_compl_eq_bot]
      _ = a ⊓ b := sup_bot_eq _
      _ ≤ b := inf_le_right

/-- Every Boolean algebra is meet-subfit. -/
instance instIsMeetSubfitOfBooleanAlgebra {B : Type*} [BooleanAlgebra B] : IsMeetSubfit B :=
  isJoinSubfit_orderDual_iff.mp inferInstance

/-- The three-element chain `Fin 3` is not join-subfit. -/
theorem not_isJoinSubfit_fin_three : ¬ IsJoinSubfit (Fin 3) := by
  rw [← isSubfitFrame_iff_isJoinSubfit]
  exact _root_.Order.not_isSubfitFrame_fin_three

/-- The three-element chain `Fin 3` is not meet-subfit. -/
theorem not_isMeetSubfit_fin_three : ¬ IsMeetSubfit (Fin 3) := by
  intro h
  have hle : (2 : Fin 3) ≤ 1 :=
    IsMeetSubfit.le_of_forall_inf_eq_bot (a := (2 : Fin 3)) (b := (1 : Fin 3)) fun c hc ↦ by
      fin_cases c <;> first | exact absurd hc (by decide) | decide
  exact absurd hle (by decide)
end FrameAndBenchmarks

section SubfitElements
/-- An element `a` of a join-semilattice `A` is a *join-subfit element* if its principal downset
`Set.Iic a` (with top element `a`) is join-subfit. -/
@[expose] def IsJoinSubfitElem {A : Type*} [SemilatticeSup A] (a : A) : Prop :=
  IsJoinSubfit (Set.Iic a)

/-- Unfolding equation for `PaperLib.Order.IsJoinSubfitElem`. -/
theorem isJoinSubfitElem_def {A : Type*} [SemilatticeSup A] (a : A) :
    IsJoinSubfitElem a = IsJoinSubfit (Set.Iic a) := rfl

@[grind =] theorem isJoinSubfitElem_iff_isJoinSubfit_Iic {A : Type*} [SemilatticeSup A] {a : A} :
    IsJoinSubfitElem a ↔ IsJoinSubfit (Set.Iic a) := Iff.rfl

theorem isJoinSubfit_Iic_iff {A : Type*} [SemilatticeSup A] {a : A} :
    IsJoinSubfit (Set.Iic a) ↔ IsJoinSubfitElem a := Iff.rfl

/-- An element `a` of a meet-semilattice `A` is a *meet-subfit element* if its principal upset
`Set.Ici a` (with bottom element `a`) is meet-subfit. -/
@[expose] def IsMeetSubfitElem {A : Type*} [SemilatticeInf A] (a : A) : Prop :=
  IsMeetSubfit (Set.Ici a)

/-- Unfolding equation for `PaperLib.Order.IsMeetSubfitElem`. -/
theorem isMeetSubfitElem_def {A : Type*} [SemilatticeInf A] (a : A) :
    IsMeetSubfitElem a = IsMeetSubfit (Set.Ici a) := rfl

@[grind =] theorem isMeetSubfitElem_iff_isMeetSubfit_Ici {A : Type*} [SemilatticeInf A] {a : A} :
    IsMeetSubfitElem a ↔ IsMeetSubfit (Set.Ici a) := Iff.rfl

theorem isMeetSubfit_Ici_iff {A : Type*} [SemilatticeInf A] {a : A} :
    IsMeetSubfit (Set.Ici a) ↔ IsMeetSubfitElem a := Iff.rfl

/-- Interval-free implication characterization of `PaperLib.Order.IsJoinSubfitElem`. -/
theorem isJoinSubfitElem_iff_forall_le {A : Type*} [SemilatticeSup A] {a : A} :
    IsJoinSubfitElem a ↔
      ∀ ⦃u v : A⦄, u ≤ a → v ≤ a → (∀ c ≤ a, u ⊔ c = a → v ⊔ c = a) → u ≤ v := by
  rw [isJoinSubfitElem_iff_isJoinSubfit_Iic, isJoinSubfit_iff]
  refine ⟨fun h u v hu hv hab ↦
      h (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) fun ⟨c, hc⟩ huc ↦
        Set.Iic.eq_top_iff.mpr (hab c hc (Set.Iic.eq_top_iff.mp huc)),
    fun h ⟨u, hu⟩ ⟨v, hv⟩ hab ↦
      h hu hv fun c hc huc ↦ Set.Iic.eq_top_iff.mp (hab ⟨c, hc⟩ (Set.Iic.eq_top_iff.mpr huc))⟩

/-- Interval-free contrapositive characterization of `PaperLib.Order.IsJoinSubfitElem`. -/
theorem isJoinSubfitElem_iff {A : Type*} [SemilatticeSup A] {a : A} :
    IsJoinSubfitElem a ↔
      ∀ ⦃u v : A⦄, u ≤ a → v ≤ a → ¬ u ≤ v → ∃ c ≤ a, u ⊔ c = a ∧ v ⊔ c < a := by
  rw [isJoinSubfitElem_iff_isJoinSubfit_Iic, isJoinSubfit_iff_exists_sup_eq_top_and_ne_top]
  refine ⟨fun h u v hu hv huv ↦ ?_, fun h ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_⟩
  · obtain ⟨⟨c, hc⟩, huc, hvc⟩ := h (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv
    exact ⟨c, hc, Set.Iic.eq_top_iff.mp huc,
      lt_of_le_of_ne (sup_le hv hc) (fun heq ↦ hvc (Set.Iic.eq_top_iff.mpr heq))⟩
  · obtain ⟨c, hc, huc, hvc⟩ := h hu hv huv
    exact ⟨⟨c, hc⟩, Set.Iic.eq_top_iff.mpr huc, fun htop ↦ hvc.ne (Set.Iic.eq_top_iff.mp htop)⟩

/-- In any join-semilattice with bottom, `⊥` is a join-subfit element. -/
@[simp] theorem isJoinSubfitElem_bot {A : Type*} [SemilatticeSup A] [OrderBot A] :
    IsJoinSubfitElem (⊥ : A) :=
  isJoinSubfitElem_iff_forall_le.mpr fun _ _ hu _ _ ↦ (le_bot_iff.mp hu).trans_le bot_le

/-- In any join-semilattice with top, `⊤` is a join-subfit element if and only if `A` is
join-subfit. -/
@[simp] theorem isJoinSubfitElem_top_iff {A : Type*} [SemilatticeSup A] [OrderTop A] :
    IsJoinSubfitElem (⊤ : A) ↔ IsJoinSubfit A :=
  PaperLib.OrderIso.isJoinSubfit_iff (_root_.OrderIso.IicTop (α := A))

private def orderIsoIicToDual {A : Type*} [Preorder A] (a : A) :
    Set.Iic (OrderDual.toDual a) ≃o (Set.Ici a)ᵒᵈ where
  toFun x := OrderDual.toDual ⟨OrderDual.ofDual x.val, x.property⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).val, (OrderDual.ofDual y).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def orderIsoIciToDual {A : Type*} [Preorder A] (a : A) :
    Set.Ici (OrderDual.toDual a) ≃o (Set.Iic a)ᵒᵈ where
  toFun x := OrderDual.toDual ⟨OrderDual.ofDual x.val, x.property⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).val, (OrderDual.ofDual y).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `OrderDual.toDual a` is a join-subfit element of `Aᵒᵈ` if and only if `a` is a meet-subfit
element of `A`. -/
@[simp] theorem isJoinSubfitElem_toDual_iff {A : Type*} [SemilatticeInf A] {a : A} :
    IsJoinSubfitElem (OrderDual.toDual a) ↔ IsMeetSubfitElem a := by
  rw [isJoinSubfitElem_iff_isJoinSubfit_Iic,
    PaperLib.OrderIso.isJoinSubfit_iff (orderIsoIicToDual a),
    isJoinSubfit_orderDual_iff, isMeetSubfitElem_iff_isMeetSubfit_Ici]

/-- `OrderDual.toDual a` is a meet-subfit element of `Aᵒᵈ` if and only if `a` is a join-subfit
element of `A`. -/
@[simp] theorem isMeetSubfitElem_toDual_iff {A : Type*} [SemilatticeSup A] {a : A} :
    IsMeetSubfitElem (OrderDual.toDual a) ↔ IsJoinSubfitElem a := by
  rw [isMeetSubfitElem_iff_isMeetSubfit_Ici,
    PaperLib.OrderIso.isMeetSubfit_iff (orderIsoIciToDual a),
    isMeetSubfit_orderDual_iff, isJoinSubfitElem_iff_isJoinSubfit_Iic]

@[simp] theorem isJoinSubfitElem_ofDual_iff {A : Type*} [SemilatticeSup A] {a : Aᵒᵈ} :
    IsJoinSubfitElem (OrderDual.ofDual a) ↔ IsMeetSubfitElem a :=
  isMeetSubfitElem_toDual_iff.symm

@[simp] theorem isMeetSubfitElem_ofDual_iff {A : Type*} [SemilatticeInf A] {a : Aᵒᵈ} :
    IsMeetSubfitElem (OrderDual.ofDual a) ↔ IsJoinSubfitElem a :=
  isJoinSubfitElem_toDual_iff.symm

/-- Interval-free implication characterization of `PaperLib.Order.IsMeetSubfitElem`. -/
theorem isMeetSubfitElem_iff_forall_le {A : Type*} [SemilatticeInf A] {a : A} :
    IsMeetSubfitElem a ↔
      ∀ ⦃u v : A⦄, a ≤ u → a ≤ v → (∀ c, a ≤ c → v ⊓ c = a → u ⊓ c = a) → u ≤ v := by
  rw [← isJoinSubfitElem_toDual_iff, isJoinSubfitElem_iff_forall_le]
  exact ⟨fun h u v hu hv hab ↦
      h (u := OrderDual.toDual v) (v := OrderDual.toDual u) hv hu fun c hc hvc ↦
        hab (OrderDual.ofDual c) hc hvc,
    fun h u v hu hv hab ↦
      h (u := OrderDual.ofDual v) (v := OrderDual.ofDual u) hv hu fun c hc hvc ↦
        hab (OrderDual.toDual c) hc hvc⟩

/-- Interval-free contrapositive characterization of `PaperLib.Order.IsMeetSubfitElem`. -/
theorem isMeetSubfitElem_iff {A : Type*} [SemilatticeInf A] {a : A} :
    IsMeetSubfitElem a ↔
      ∀ ⦃u v : A⦄, a ≤ u → a ≤ v → ¬ v ≤ u → ∃ c ≥ a, u ⊓ c = a ∧ a < v ⊓ c := by
  rw [← isJoinSubfitElem_toDual_iff, isJoinSubfitElem_iff]
  exact ⟨fun h u v hu hv hvu ↦
      let ⟨c, hc, huc, hvc⟩ := h (u := OrderDual.toDual u) (v := OrderDual.toDual v) hu hv hvu
      ⟨OrderDual.ofDual c, hc, huc, hvc⟩,
    fun h u v hu hv huv ↦
      let ⟨c, hc, huc, hvc⟩ := h (u := OrderDual.ofDual u) (v := OrderDual.ofDual v) hu hv huv
      ⟨OrderDual.toDual c, hc, huc, hvc⟩⟩

/-- In any meet-semilattice with top, `⊤` is a meet-subfit element. -/
@[simp] theorem isMeetSubfitElem_top {A : Type*} [SemilatticeInf A] [OrderTop A] :
    IsMeetSubfitElem (⊤ : A) :=
  isJoinSubfitElem_toDual_iff.mp (isJoinSubfitElem_bot (A := Aᵒᵈ))

/-- In any meet-semilattice with bottom, `⊥` is a meet-subfit element if and only if `A` is
meet-subfit. -/
@[simp] theorem isMeetSubfitElem_bot_iff {A : Type*} [SemilatticeInf A] [OrderBot A] :
    IsMeetSubfitElem (⊥ : A) ↔ IsMeetSubfit A :=
  PaperLib.OrderIso.isMeetSubfit_iff (_root_.OrderIso.IciBot (α := A))
end SubfitElements

end Order

section SubfitElementsOrderIso
private def orderIsoIicMap {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B) (a : A) :
    Set.Iic a ≃o Set.Iic (e a) where
  toFun x := ⟨e x.val, e.monotone x.property⟩
  invFun y := ⟨e.symm y.val, e.symm_apply_le.mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff'

/-- Order isomorphisms preserve `PaperLib.Order.IsJoinSubfitElem`. -/
@[simp, grind =] theorem OrderIso.isJoinSubfitElem_iff {A B : Type*}
    [SemilatticeSup A] [SemilatticeSup B] (e : A ≃o B) {a : A} :
    Order.IsJoinSubfitElem (e a) ↔ Order.IsJoinSubfitElem a := by
  rw [Order.isJoinSubfitElem_iff_isJoinSubfit_Iic, Order.isJoinSubfitElem_iff_isJoinSubfit_Iic]
  exact (PaperLib.OrderIso.isJoinSubfit_iff (orderIsoIicMap e a)).symm

/-- Order isomorphisms preserve `PaperLib.Order.IsMeetSubfitElem`. -/
@[simp, grind =] theorem OrderIso.isMeetSubfitElem_iff {A B : Type*}
    [SemilatticeInf A] [SemilatticeInf B] (e : A ≃o B) {a : A} :
    Order.IsMeetSubfitElem (e a) ↔ Order.IsMeetSubfitElem a := by
  rw [← Order.isJoinSubfitElem_toDual_iff, ← Order.isJoinSubfitElem_toDual_iff (a := a)]
  exact PaperLib.OrderIso.isJoinSubfitElem_iff e.dual
end SubfitElementsOrderIso

namespace Order

namespace Ideal
section PrincipalAndOrderIso
/-- In a codirected join-semilattice, the join of two principal ideals is the principal ideal of
their join. -/
theorem principal_sup_principal {A : Type*} [SemilatticeSup A]
    [IsCodirectedOrder A] (a b : A) :
    _root_.Order.Ideal.principal a ⊔ _root_.Order.Ideal.principal b =
      _root_.Order.Ideal.principal (a ⊔ b) :=
  SetLike.ext fun x ↦ by
    rw [_root_.Order.Ideal.mem_sup, _root_.Order.Ideal.mem_principal]
    exact ⟨fun ⟨u, hua, v, hvb, hx⟩ ↦
        hx.trans (sup_le_sup (_root_.Order.Ideal.mem_principal.mp hua)
          (_root_.Order.Ideal.mem_principal.mp hvb)),
      fun hx ↦ ⟨a, _root_.Order.Ideal.mem_principal_self, b,
        _root_.Order.Ideal.mem_principal_self, hx⟩⟩

/-- Pullback of an `Order.Ideal` along an order isomorphism `e : A ≃o B`. -/
@[expose] def comapOrderIso {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B)
    (J : _root_.Order.Ideal B) : _root_.Order.Ideal A where
  carrier := {x : A | e x ∈ J}
  lower' _ _ hyx hx := J.lower (e.monotone hyx) hx
  nonempty' :=
    let ⟨b, hb⟩ := J.nonempty
    ⟨e.symm b, show e (e.symm b) ∈ J by rwa [e.apply_symm_apply]⟩
  directed' _ hx _ hy :=
    let ⟨z, hz, hxz, hyz⟩ := J.directed _ hx _ hy
    ⟨e.symm z, show e (e.symm z) ∈ J by rwa [e.apply_symm_apply],
      e.le_symm_apply.mpr hxz, e.le_symm_apply.mpr hyz⟩

/-- Unfolding equation for the carrier of `PaperLib.Order.Ideal.comapOrderIso`. -/
theorem comapOrderIso_def {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B)
    (J : _root_.Order.Ideal B) : (comapOrderIso e J : Set A) = {x : A | e x ∈ J} := rfl

@[simp, grind =] theorem mem_comapOrderIso_iff {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) {J : _root_.Order.Ideal B} {x : A} :
    x ∈ comapOrderIso e J ↔ e x ∈ J := Iff.rfl

/-- Order isomorphism `Order.Ideal A ≃o Order.Ideal B` induced by an order isomorphism
`e : A ≃o B`. -/
@[expose] def mapOrderIso {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B) :
    _root_.Order.Ideal A ≃o _root_.Order.Ideal B where
  toFun := comapOrderIso e.symm
  invFun := comapOrderIso e
  left_inv I := SetLike.ext fun x ↦ by simp
  right_inv J := SetLike.ext fun y ↦ by simp
  map_rel_iff' {I₁ I₂} :=
    ⟨fun h x hx ↦ by
      have hex : e.symm (e x) ∈ I₁ := by rwa [e.symm_apply_apply]
      have h2 : e.symm (e x) ∈ I₂ := h hex
      rwa [e.symm_apply_apply] at h2,
    fun h _ hy ↦ h hy⟩

/-- Unfolding equation for `PaperLib.Order.Ideal.mapOrderIso`. -/
theorem mapOrderIso_def {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B)
    (I : _root_.Order.Ideal A) : mapOrderIso e I = comapOrderIso e.symm I := rfl

@[simp, grind =] theorem mem_mapOrderIso_iff {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) {I : _root_.Order.Ideal A} {y : B} :
    y ∈ mapOrderIso e I ↔ e.symm y ∈ I := Iff.rfl

@[simp, grind =] theorem mem_mapOrderIso_symm_iff {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) {J : _root_.Order.Ideal B} {x : A} :
    x ∈ (mapOrderIso e).symm J ↔ e x ∈ J := Iff.rfl

/-- `PaperLib.Order.Ideal.mapOrderIso` maps principal ideals to principal ideals. -/
@[simp, grind =] theorem mapOrderIso_principal {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) (a : A) :
    mapOrderIso e (_root_.Order.Ideal.principal a) = _root_.Order.Ideal.principal (e a) :=
  SetLike.ext fun y ↦ by
    rw [mem_mapOrderIso_iff, _root_.Order.Ideal.mem_principal,
      _root_.Order.Ideal.mem_principal, e.symm_apply_le]
end PrincipalAndOrderIso
end Ideal

section IdealSubfitness
/-- A join-semilattice `A` with bottom element `⊥` is *ideally subfit* if whenever `¬ u ≤ v` in `A`,
there exists an order ideal `W : Order.Ideal A` joining with `Order.Ideal.principal u` to `⊤` but
not joining with `Order.Ideal.principal v` to `⊤`. -/
class IsIdeallySubfit (A : Type*) [SemilatticeSup A] [OrderBot A] : Prop where
  /-- Ideal separation witness for non-comparable elements. -/
  exists_ideal_sup_eq_top :
    ∀ ⦃u v : A⦄, ¬ u ≤ v →
      ∃ W : _root_.Order.Ideal A,
        _root_.Order.Ideal.principal u ⊔ W = ⊤ ∧ _root_.Order.Ideal.principal v ⊔ W ≠ ⊤

@[grind =] theorem isIdeallySubfit_iff {A : Type*} [SemilatticeSup A] [OrderBot A] :
    IsIdeallySubfit A ↔
      ∀ ⦃u v : A⦄, ¬ u ≤ v →
        ∃ W : _root_.Order.Ideal A,
          _root_.Order.Ideal.principal u ⊔ W = ⊤ ∧ _root_.Order.Ideal.principal v ⊔ W ≠ ⊤ :=
  ⟨fun h ↦ h.exists_ideal_sup_eq_top, fun h ↦ ⟨h⟩⟩

end IdealSubfitness

end Order

section IdealSubfitOrderIso
private lemma isIdeallySubfit_of_orderIso {A B : Type*} [SemilatticeSup A] [OrderBot A]
    [SemilatticeSup B] [OrderBot B] (e : A ≃o B) [Order.IsIdeallySubfit A] :
    Order.IsIdeallySubfit B where
  exists_ideal_sup_eq_top u v huv := by
    have huv' : ¬ e.symm u ≤ e.symm v := fun hle ↦ huv (by simpa using e.monotone hle)
    obtain ⟨W, huW, hvW⟩ := Order.IsIdeallySubfit.exists_ideal_sup_eq_top huv'
    refine ⟨Order.Ideal.mapOrderIso e W, ?_, ?_⟩
    · have hmap := congr_arg (Order.Ideal.mapOrderIso e) huW
      rwa [map_sup, Order.Ideal.mapOrderIso_principal, e.apply_symm_apply, map_top] at hmap
    · intro htop
      refine hvW ((Order.Ideal.mapOrderIso e).injective ?_)
      rwa [map_sup, Order.Ideal.mapOrderIso_principal, e.apply_symm_apply, map_top]

/-- Order isomorphisms preserve `PaperLib.Order.IsIdeallySubfit`. -/
theorem OrderIso.isIdeallySubfit_iff {A B : Type*} [SemilatticeSup A] [OrderBot A]
    [SemilatticeSup B] [OrderBot B] (e : A ≃o B) :
    Order.IsIdeallySubfit A ↔ Order.IsIdeallySubfit B :=
  ⟨fun h ↦ @isIdeallySubfit_of_orderIso A B _ _ _ _ e h,
    fun h ↦ @isIdeallySubfit_of_orderIso B A _ _ _ _ e.symm h⟩
end IdealSubfitOrderIso

namespace Order

section IdealSubfitness
/-- Every subsingleton join-semilattice with bottom is ideally subfit. -/
instance instIsIdeallySubfitOfSubsingleton {A : Type*} [SemilatticeSup A] [OrderBot A]
    [Subsingleton A] : IsIdeallySubfit A where
  exists_ideal_sup_eq_top u v huv := False.elim (huv (Subsingleton.elim u v ▸ le_rfl))

/-- Every bounded join-subfit semilattice is ideally subfit. -/
instance IsJoinSubfit.toIsIdeallySubfit {A : Type*} [SemilatticeSup A] [BoundedOrder A]
    [IsJoinSubfit A] : IsIdeallySubfit A where
  exists_ideal_sup_eq_top u v huv := by
    obtain ⟨c, huc, hvc⟩ := IsJoinSubfit.exists_sup_eq_top_and_ne_top huv
    refine ⟨_root_.Order.Ideal.principal c, ?_, ?_⟩
    · rw [Ideal.principal_sup_principal, huc, _root_.Order.Ideal.principal_top]
    · rw [Ideal.principal_sup_principal]
      intro htop
      have hmem : (⊤ : A) ∈ _root_.Order.Ideal.principal (v ⊔ c) :=
        htop ▸ _root_.Order.Ideal.top_mem_iff_eq_top.mpr rfl
      exact hvc (top_unique (_root_.Order.Ideal.mem_principal.mp hmem))

/-- Every ideally subfit bounded join-semilattice is join-subfit (stated as a theorem rather than
an instance to avoid a typeclass cycle with `PaperLib.Order.IsJoinSubfit.toIsIdeallySubfit`). -/
theorem IsIdeallySubfit.isJoinSubfit {A : Type*} [SemilatticeSup A] [BoundedOrder A]
    [IsIdeallySubfit A] : IsJoinSubfit A := by
  rw [isJoinSubfit_iff_exists_sup_eq_top_and_ne_top]
  intro u v huv
  obtain ⟨W, huW, hvW⟩ := IsIdeallySubfit.exists_ideal_sup_eq_top huv
  have htop_mem : (⊤ : A) ∈ _root_.Order.Ideal.principal u ⊔ W :=
    huW ▸ _root_.Order.Ideal.top_mem_iff_eq_top.mpr rfl
  obtain ⟨a, hau, w, hwW, htop_le⟩ := _root_.Order.Ideal.mem_sup.mp htop_mem
  refine ⟨w,
    top_unique (htop_le.trans (sup_le_sup_right (_root_.Order.Ideal.mem_principal.mp hau) w)),
    fun hvw ↦ hvW (_root_.Order.Ideal.top_mem_iff_eq_top.mp ?_)⟩
  exact _root_.Order.Ideal.mem_sup.mpr
    ⟨v, _root_.Order.Ideal.mem_principal_self, w, hwW, hvw.symm.le⟩

/-- On a bounded join-semilattice, ideal subfitness coincides with join-subfitness. -/
theorem isIdeallySubfit_iff_isJoinSubfit {A : Type*} [SemilatticeSup A] [BoundedOrder A] :
    IsIdeallySubfit A ↔ IsJoinSubfit A :=
  ⟨fun _ ↦ IsIdeallySubfit.isJoinSubfit, fun _ ↦ inferInstance⟩

/-- The three-element chain `Fin 3` is not ideally subfit. -/
theorem not_isIdeallySubfit_fin_three : ¬ IsIdeallySubfit (Fin 3) := by
  rw [isIdeallySubfit_iff_isJoinSubfit]
  exact not_isJoinSubfit_fin_three
end IdealSubfitness

end Order

section CompactElementOrderIso
/-- Order isomorphisms transport compact elements to compact elements. -/
theorem IsCompactElement.map_orderIso {A B : Type*} [Preorder A] [Preorder B]
    {k : A} (hk : _root_.IsCompactElement k) (e : A ≃o B) :
    _root_.IsCompactElement (e k) := by
  intro S u hne hdir hlub hle
  let S' : Set A := e.symm '' S
  have hne' : S'.Nonempty := hne.image _
  have hdir' : DirectedOn (· ≤ ·) S' := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    obtain ⟨s, hs, h₁, h₂⟩ := hdir s₁ hs₁ s₂ hs₂
    exact ⟨e.symm s, ⟨s, hs, rfl⟩, e.symm.monotone h₁, e.symm.monotone h₂⟩
  have hlub' : IsLUB S' (e.symm u) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact e.symm.monotone (hlub.1 hs)
    · intro b hb
      exact e.symm_apply_le.mpr (hlub.2 fun s hs ↦ e.symm_apply_le.mp (hb ⟨s, hs, rfl⟩))
  obtain ⟨_, ⟨s, hsS, rfl⟩, hks⟩ := hk S' (e.symm u) hne' hdir' hlub' (e.le_symm_apply.mpr hle)
  exact ⟨s, hsS, e.le_symm_apply.mp hks⟩
end CompactElementOrderIso

namespace Order

namespace CompactElements
/-- `OrderBot` structure on `Order.CompactElements A` induced by `A`. -/
instance instOrderBot {A : Type*} [Preorder A] [OrderBot A] :
    OrderBot (_root_.Order.CompactElements A) where
  bot_le a := bot_le (a := (a : A))

/-- `SemilatticeSup` structure on `Order.CompactElements A` induced by `A`. -/
instance instSemilatticeSup {A : Type*} [SemilatticeSup A] :
    SemilatticeSup (_root_.Order.CompactElements A) :=
  _root_.Order.CompactElements.coe_injective.semilatticeSup
    ((↑) : _root_.Order.CompactElements A → A) .rfl .rfl _root_.Order.CompactElements.coe_sup

/-- `OrderTop` structure on `Order.CompactElements L` induced by compactness of `⊤`. -/
@[expose, instance_reducible] def orderTopOfIsCompactElement
    {L : Type*} [Preorder L] [OrderTop L] (htop : _root_.IsCompactElement (⊤ : L)) :
    OrderTop (_root_.Order.CompactElements L) where
  top := _root_.Order.CompactElements.ofIsCompactElement ⊤ htop
  le_top a := le_top (a := (a : L))

/-- Coercion of the top element of `PaperLib.Order.CompactElements.orderTopOfIsCompactElement` is
`⊤`. -/
@[norm_cast] theorem orderTopOfIsCompactElement_top {L : Type*} [Preorder L] [OrderTop L]
    (htop : _root_.IsCompactElement (⊤ : L)) :
    ((orderTopOfIsCompactElement htop).top : L) = ⊤ := rfl

/-- Order isomorphism `Order.CompactElements A ≃o Order.CompactElements B` induced by an order
isomorphism `e : A ≃o B`. -/
@[expose] def mapOrderIso {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B) :
    _root_.Order.CompactElements A ≃o _root_.Order.CompactElements B where
  toFun k := _root_.Order.CompactElements.ofIsCompactElement (e k)
    (PaperLib.IsCompactElement.map_orderIso k.isCompactElement e)
  invFun m := _root_.Order.CompactElements.ofIsCompactElement (e.symm m)
    (PaperLib.IsCompactElement.map_orderIso m.isCompactElement e.symm)
  left_inv k := _root_.Order.CompactElements.ext (by simp)
  right_inv m := _root_.Order.CompactElements.ext (by simp)
  map_rel_iff' {k₁ k₂} := by
    change (_root_.Order.CompactElements.ofIsCompactElement (e k₁) _ :
        _root_.Order.CompactElements B) ≤
      _root_.Order.CompactElements.ofIsCompactElement (e k₂) _ ↔ k₁ ≤ k₂
    rw [← _root_.Order.CompactElements.coe_le_coe,
      _root_.Order.CompactElements.coe_ofIsCompactElement,
      _root_.Order.CompactElements.coe_ofIsCompactElement, e.le_iff_le,
      _root_.Order.CompactElements.coe_le_coe]

/-- Unfolding equation for `PaperLib.Order.CompactElements.mapOrderIso`. -/
theorem mapOrderIso_def {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B) :
    ⇑(mapOrderIso e) =
      fun k : _root_.Order.CompactElements A ↦
        _root_.Order.CompactElements.ofIsCompactElement (e k)
          (PaperLib.IsCompactElement.map_orderIso k.isCompactElement e) :=
  rfl

@[simp, norm_cast, grind =] theorem coe_mapOrderIso_apply {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) (k : _root_.Order.CompactElements A) :
    ((mapOrderIso e k : _root_.Order.CompactElements B) : B) = e k := rfl

@[simp, norm_cast, grind =] theorem coe_mapOrderIso_symm_apply {A B : Type*}
    [Preorder A] [Preorder B] (e : A ≃o B) (m : _root_.Order.CompactElements B) :
    (((mapOrderIso e).symm m : _root_.Order.CompactElements A) : A) = e.symm m := rfl
end CompactElements

section YosidaFrames
/-- A frame `L` is a *Yosida frame* if `L` is compactly generated (algebraic) and its
join-semilattice `Order.CompactElements L` of compact elements is ideally subfit. -/
class IsYosidaFrame (L : Type*) [_root_.Order.Frame L] : Prop extends IsCompactlyGenerated L where
  /-- The join-semilattice of compact elements of `L` is ideally subfit. -/
  isIdeallySubfit_compactElements : IsIdeallySubfit (_root_.Order.CompactElements L)

attribute [instance] IsYosidaFrame.isIdeallySubfit_compactElements

@[grind =] theorem isYosidaFrame_iff {L : Type*} [_root_.Order.Frame L] :
    IsYosidaFrame L ↔ IsCompactlyGenerated L ∧ IsIdeallySubfit (_root_.Order.CompactElements L) :=
  ⟨fun h ↦ ⟨h.toIsCompactlyGenerated, h.isIdeallySubfit_compactElements⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsYosidaFrame.mk L _ h₁ h₂⟩

end YosidaFrames

end Order

section YosidaFrameOrderIso
private lemma isCompactlyGenerated_of_orderIso {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) [IsCompactlyGenerated A] : IsCompactlyGenerated B where
  exists_isLUB b := by
    obtain ⟨s, hs, hlub⟩ := IsCompactlyGenerated.exists_isLUB (e.symm b)
    refine ⟨e '' s, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact PaperLib.IsCompactElement.map_orderIso (hs a ha) e
    · rintro _ ⟨a, ha, rfl⟩
      exact e.le_symm_apply.mp (hlub.1 ha)
    · intro c hc
      exact e.symm.le_iff_le.mp (hlub.2 fun a ha ↦ e.le_symm_apply.mpr (hc ⟨a, ha, rfl⟩))

/-- Order isomorphisms between frames preserve `PaperLib.Order.IsYosidaFrame`. -/
theorem OrderIso.isYosidaFrame_iff {L M : Type*} [_root_.Order.Frame L] [_root_.Order.Frame M]
    (e : L ≃o M) :
    Order.IsYosidaFrame L ↔ Order.IsYosidaFrame M := by
  rw [Order.isYosidaFrame_iff, Order.isYosidaFrame_iff]
  exact ⟨fun ⟨hcg, his⟩ ↦ ⟨@isCompactlyGenerated_of_orderIso L M _ _ e hcg,
      (PaperLib.OrderIso.isIdeallySubfit_iff (Order.CompactElements.mapOrderIso e)).mp his⟩,
    fun ⟨hcg, his⟩ ↦ ⟨@isCompactlyGenerated_of_orderIso M L _ _ e.symm hcg,
      (PaperLib.OrderIso.isIdeallySubfit_iff (Order.CompactElements.mapOrderIso e)).mpr his⟩⟩
end YosidaFrameOrderIso

namespace Order

section YosidaFrames
/-- A compact algebraic frame `L` (compactly generated with compact `⊤`) is a Yosida frame if
and only if its bounded join-semilattice `Order.CompactElements L` of compact elements
(equipped with `PaperLib.Order.CompactElements.orderTopOfIsCompactElement htop`) is
join-subfit. -/
theorem isYosidaFrame_iff_isJoinSubfit_compactElements_of_isCompactElement_top
    {L : Type*} [_root_.Order.Frame L] [IsCompactlyGenerated L]
    (htop : _root_.IsCompactElement (⊤ : L)) :
    IsYosidaFrame L ↔
      @IsJoinSubfit (_root_.Order.CompactElements L) _
        (CompactElements.orderTopOfIsCompactElement htop) := by
  let instTop := CompactElements.orderTopOfIsCompactElement htop
  let instBnd : BoundedOrder (_root_.Order.CompactElements L) :=
    { CompactElements.instOrderBot, instTop with }
  rw [isYosidaFrame_iff, ← @isIdeallySubfit_iff_isJoinSubfit _ _ instBnd]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- A coherent frame `L` is a Yosida frame if and only if its bounded distributive lattice
`Order.CompactElements L` of compact elements is join-subfit. -/
theorem isYosidaFrame_iff_isJoinSubfit_compactElements {L : Type*} [_root_.Order.Frame L]
    [_root_.Order.IsCoherentFrame L] :
    IsYosidaFrame L ↔ IsJoinSubfit (_root_.Order.CompactElements L) :=
  isYosidaFrame_iff_isJoinSubfit_compactElements_of_isCompactElement_top
    _root_.Order.IsCoherentFrame.isCompactElement_top

/-- For any bounded distributive lattice `D`, its ideal frame `Order.Ideal D` is a Yosida frame if
and only if `D` is join-subfit. -/
@[grind =] theorem Ideal.isYosidaFrame_iff_isJoinSubfit {D : Type*} [DistribLattice D]
    [BoundedOrder D] :
    IsYosidaFrame (_root_.Order.Ideal D) ↔ IsJoinSubfit D := by
  rw [isYosidaFrame_iff_isJoinSubfit_compactElements]
  exact (PaperLib.OrderIso.isJoinSubfit_iff (_root_.Order.Ideal.principalOrderIsoCompact D)).symm

/-- Every compactly generated regular frame is a Yosida frame (stated as a theorem rather than an
instance so typeclass synthesis for `IsCompactlyGenerated` does not loop through
`PaperLib.Order.IsYosidaFrame.toIsCompactlyGenerated`). -/
theorem IsRegularFrame.isYosidaFrame {L : Type*} [_root_.Order.Frame L] [IsCompactlyGenerated L]
    [_root_.Order.IsRegularFrame L] : IsYosidaFrame L where
  isIdeallySubfit_compactElements :=
    { exists_ideal_sup_eq_top := fun u v huv ↦ by
        let W : _root_.Order.Ideal (_root_.Order.CompactElements L) :=
          { carrier := {w : _root_.Order.CompactElements L | (w : L) ≤ (u : L)ᶜ}
            lower' := fun _ _ hle hw ↦ le_trans hle hw
            nonempty' := ⟨⊥, bot_le⟩
            directed' := fun x hx y hy ↦ ⟨x ⊔ y, sup_le hx hy,
              le_sup_left (a := (x : L)) (b := (y : L)),
              le_sup_right (a := (x : L)) (b := (y : L))⟩ }
        refine ⟨W, top_unique fun k _ ↦ _root_.Order.Ideal.mem_sup.mpr ?_, fun htop ↦ huv ?_⟩
        · let D : Set L := Set.range fun w : W ↦ (u : L) ⊔ (w.val : L)
          have hne : D.Nonempty :=
            ⟨(u : L) ⊔ ((⊥ : _root_.Order.CompactElements L) : L), ⟨⊥, W.bot_mem⟩, rfl⟩
          have hdir : DirectedOn (· ≤ ·) D := by
            rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩
            refine ⟨(u : L) ⊔ ((w₁.val ⊔ w₂.val : _root_.Order.CompactElements L) : L),
              ⟨⟨w₁.val ⊔ w₂.val, W.sup_mem w₁.property w₂.property⟩, rfl⟩, ?_, ?_⟩
            exacts [sup_le_sup_left (le_sup_left (a := (w₁.val : L)) (b := (w₂.val : L))) _,
              sup_le_sup_left (le_sup_right (a := (w₁.val : L)) (b := (w₂.val : L))) _]
          have htop_le : (⊤ : L) ≤ sSup D := by
            have hu_compl : (u : L) ⊔ (u : L)ᶜ = ⊤ :=
              sup_comm (u : L)ᶜ (u : L) ▸ u.isCompactElement.compl_sup_eq_top
            calc (⊤ : L) = (u : L) ⊔ (u : L)ᶜ := hu_compl.symm
              _ = (u : L) ⊔ sSup {x : L | _root_.IsCompactElement x ∧ x ≤ (u : L)ᶜ} := by
                rw [sSup_compact_le_eq]
              _ ≤ sSup D := sup_le
                ((le_sup_left (a := (u : L))
                    (b := ((⊥ : _root_.Order.CompactElements L) : L))).trans
                  (le_sSup ⟨⟨⊥, W.bot_mem⟩, rfl⟩))
                (sSup_le fun x ⟨hx, hxu⟩ ↦
                  (le_sup_right (a := (u : L)) (b := x)).trans
                    (le_sSup ⟨⟨.ofIsCompactElement x hx, hxu⟩, rfl⟩))
          obtain ⟨_, ⟨w, rfl⟩, hkw⟩ :=
            k.isCompactElement D (sSup D) hne hdir (isLUB_sSup D) (le_top.trans htop_le)
          exact ⟨u, _root_.Order.Ideal.mem_principal_self, w.val, w.property, hkw⟩
        · have hu_mem : u ∈ (⊤ : _root_.Order.Ideal (_root_.Order.CompactElements L)) :=
            Set.mem_univ u
          rw [← htop] at hu_mem
          obtain ⟨x, hxv, w, hwW, huxw⟩ := _root_.Order.Ideal.mem_sup.mp hu_mem
          have hu_le : (u : L) ≤ (v : L) ⊔ (u : L)ᶜ :=
            (_root_.Order.CompactElements.coe_le_coe.mpr huxw).trans
              (sup_le_sup (_root_.Order.Ideal.mem_principal.mp hxv) hwW)
          calc (u : L) = (u : L) ⊓ ((v : L) ⊔ (u : L)ᶜ) := (inf_eq_left.mpr hu_le).symm
            _ = ((u : L) ⊓ (v : L)) ⊔ ((u : L) ⊓ (u : L)ᶜ) := inf_sup_left _ _ _
            _ = ((u : L) ⊓ (v : L)) ⊔ ⊥ := by rw [inf_compl_eq_bot]
            _ = (u : L) ⊓ (v : L) := sup_bot_eq _
            _ ≤ (v : L) := inf_le_right }

/-- For any type `α`, the powerset frame `Set α` is a Yosida frame. -/
instance instIsYosidaFrameSet {α : Type*} : IsYosidaFrame (Set α) :=
  IsRegularFrame.isYosidaFrame

private def compactElementsFinThreeOrderIso :
    _root_.Order.CompactElements (Fin 3) ≃o Fin 3 where
  toFun k := (k : Fin 3)
  invFun x := _root_.Order.CompactElements.ofIsCompactElement x (.of_wellFoundedGT x)
  left_inv _ := _root_.Order.CompactElements.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

open scoped _root_.Order in
/-- The finite linear frame `Fin 3` is not a Yosida frame. -/
theorem not_isYosidaFrame_fin_three : ¬ IsYosidaFrame (Fin 3) := by
  rw [isYosidaFrame_iff_isJoinSubfit_compactElements,
    PaperLib.OrderIso.isJoinSubfit_iff compactElementsFinThreeOrderIso]
  exact not_isJoinSubfit_fin_three
end YosidaFrames

end Order

end PaperLib
