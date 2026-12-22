module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Order.GroupWithZero.WithZero
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-!
# Foundations of Ordered Semigroups, Regularity Classes, Green's Relations, and Morphisms

This module develops the foundational theory of partially ordered semigroups: downward closures,
ordered regularity and regularity subclasses (intra-regular, group-like, completely regular,
Clifford, and inverse ordered semigroups), ordered ideals, Green's relations (`ℒ`, `ℛ`, `𝒥`, `ℋ`,
`𝒟`) and their characterizations in regular ordered semigroups, and bundled ordered semigroup
homomorphisms together with bridges to Mathlib's `OrderMonoidIso`.

## Main definitions

- `PaperLib.OrderedSemigroup.downClosure`: the downward closure `(A] = {x | ∃ a ∈ A, x ≤ a}`.
- `PaperLib.OrderedSemigroup.IsOrderedRegular`, `PaperLib.OrderedSemigroup.IsOrderedInverse`,
  `PaperLib.OrderedSemigroup.orderedInverses`, `PaperLib.OrderedSemigroup.IsOrderedIdempotent`,
  `PaperLib.OrderedSemigroup.orderedIdempotents`.
- `PaperLib.OrderedSemigroup.IsRegularOrderedSemigroup`,
  `PaperLib.OrderedSemigroup.IsIntraRegularOrderedSemigroup`,
  `PaperLib.OrderedSemigroup.IsGroupLikeOrderedSemigroup`,
  `PaperLib.OrderedSemigroup.IsCompletelyRegularOrderedSemigroup`,
  `PaperLib.OrderedSemigroup.IsCliffordOrderedSemigroup`,
  `PaperLib.OrderedSemigroup.IsInverseOrderedSemigroup`.
- `PaperLib.OrderedSemigroup.IsLeftSemigroupIdeal`,
  `PaperLib.OrderedSemigroup.IsRightSemigroupIdeal`, `PaperLib.OrderedSemigroup.IsSemigroupIdeal`,
  `PaperLib.OrderedSemigroup.principalLeftIdeal`, `PaperLib.OrderedSemigroup.principalRightIdeal`,
  `PaperLib.OrderedSemigroup.principalIdeal`.
- `PaperLib.OrderedSemigroup.greenL`, `PaperLib.OrderedSemigroup.greenR`,
  `PaperLib.OrderedSemigroup.greenJ`, `PaperLib.OrderedSemigroup.greenH`,
  `PaperLib.OrderedSemigroup.greenD`.
- `PaperLib.OrderedSemigroup.OrderSemigroupHom`,
  `PaperLib.OrderedSemigroup.toOrderSemigroupHom`,
  `PaperLib.OrderedSemigroup.isoOfBijective`.

## Main results

- `PaperLib.OrderedSemigroup.downClosure_idem`,
  `PaperLib.OrderedSemigroup.downClosure_eq_self_iff_isLowerSet`,
  `PaperLib.OrderedSemigroup.IsOrderedRegular.exists_isOrderedInverse`,
  `PaperLib.OrderedSemigroup.IsOrderedInverse.mul_mem_orderedIdempotents_left`,
  `PaperLib.OrderedSemigroup.isLeftSemigroupIdeal_principalLeftIdeal`,
  `PaperLib.OrderedSemigroup.isRightSemigroupIdeal_principalRightIdeal`,
  `PaperLib.OrderedSemigroup.isSemigroupIdeal_principalIdeal`,
  `PaperLib.OrderedSemigroup.greenL_iff_exists_le`,
  `PaperLib.OrderedSemigroup.greenR_iff_exists_le`,
  `PaperLib.OrderedSemigroup.exists_orderMonoidIso_toOrderSemigroupHom_eq_iff`.

## References

- L. Fuchs, *Partially Ordered Algebraic Systems*, Pergamon Press, Oxford, 1963.
- T. S. Blyth, *Lattices and Ordered Algebraic Structures*, Springer, London, 2005,
  DOI `10.1007/b139095`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198511946.001.0001`.
- T. Saitô, *Regular elements in an ordered semigroup*, Pacific J. Math. 13 (1963), 263–295,
  DOI `10.2140/pjm.1963.13.263`.
- N. Kehayopulu, *On prime, weakly prime ideals in ordered semigroups*, Semigroup Forum 44 (1992),
  341–346, DOI `10.1007/bf02574353`.
- N. Kehayopulu, *On intra-regular ordered semigroups*, Semigroup Forum 46 (1993), 271–278,
  DOI `10.1007/bf02573571`.
* P. K. Minnumol, P. G. Romeo, *Ordered semigroups and ideal categories of principal ideal
  rings*, arXiv:2605.25184 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.OrderedSemigroup

section DownClosure

/-- The downward closure `(A] = {x | ∃ a ∈ A, x ≤ a}` of a subset `A` of a preordered type. -/
@[expose] def downClosure {S : Type*} [LE S] (A : Set S) : Set S :=
  {x | ∃ a ∈ A, x ≤ a}

/-- Definitional unfolding of `downClosure`. -/
theorem downClosure_def {S : Type*} [LE S] (A : Set S) :
    downClosure A = {x | ∃ a ∈ A, x ≤ a} :=
  rfl

/-- Membership in `downClosure A` means lying below at least one element of `A`. -/
@[grind =]
theorem mem_downClosure_iff {S : Type*} [LE S] {A : Set S} {x : S} :
    x ∈ downClosure A ↔ ∃ a ∈ A, x ≤ a :=
  Iff.rfl

/-- The downward closure of any subset of a preordered type is a lower set. -/
theorem isLowerSet_downClosure {S : Type*} [Preorder S] (A : Set S) :
    IsLowerSet (downClosure A) :=
  fun _ _ hxy ⟨a, haA, hya⟩ ↦ ⟨a, haA, hxy.trans hya⟩

/-- Every subset is contained in its downward closure. -/
theorem subset_downClosure {S : Type*} [Preorder S] (A : Set S) :
    A ⊆ downClosure A :=
  fun a ha ↦ ⟨a, ha, le_rfl⟩

/-- Downward closure is monotone with respect to set inclusion. -/
theorem downClosure_mono {S : Type*} [LE S] {A B : Set S} (h : A ⊆ B) :
    downClosure A ⊆ downClosure B :=
  fun _ ⟨a, haA, hxa⟩ ↦ ⟨a, h haA, hxa⟩

/-- Downward closure is idempotent on any preordered type. -/
theorem downClosure_idem {S : Type*} [Preorder S] (A : Set S) :
    downClosure (downClosure A) = downClosure A :=
  Set.Subset.antisymm
    (fun _ ⟨_, ⟨a, haA, hya⟩, hxy⟩ ↦ ⟨a, haA, hxy.trans hya⟩)
    (subset_downClosure (downClosure A))

/-- The downward closure of a lower set equals the set itself. -/
theorem IsLowerSet.downClosure_eq {S : Type*} [Preorder S] {A : Set S} (hA : IsLowerSet A) :
    downClosure A = A :=
  Set.Subset.antisymm (fun _ ⟨_, haA, hxa⟩ ↦ hA hxa haA) (subset_downClosure A)

/-- A subset of a preordered type equals its downward closure if and only if it is a lower set. -/
theorem downClosure_eq_self_iff_isLowerSet {S : Type*} [Preorder S] (A : Set S) :
    downClosure A = A ↔ IsLowerSet A :=
  ⟨fun h ↦ h ▸ isLowerSet_downClosure A, IsLowerSet.downClosure_eq⟩

/-- For a lower set `B`, `downClosure A ⊆ B` holds if and only if `A ⊆ B`. -/
theorem downClosure_subset_iff {S : Type*} [Preorder S] {A B : Set S} (hB : IsLowerSet B) :
    downClosure A ⊆ B ↔ A ⊆ B :=
  ⟨(subset_downClosure A).trans, fun h _ ⟨_, haA, hxa⟩ ↦ hB hxa (h haA)⟩

/-- Downward closure distributes over binary unions. -/
theorem downClosure_union {S : Type*} [LE S] (A B : Set S) :
    downClosure (A ∪ B) = downClosure A ∪ downClosure B :=
  Set.Subset.antisymm
    (fun _ ⟨a, h, hxa⟩ ↦ h.elim (fun ha ↦ Or.inl ⟨a, ha, hxa⟩) (fun hb ↦ Or.inr ⟨a, hb, hxa⟩))
    (Set.union_subset (downClosure_mono Set.subset_union_left)
      (downClosure_mono Set.subset_union_right))

end DownClosure

section Regularity

/-- An element `a` in an ordered magma is *ordered regular* if `a ≤ a * x * a` for some `x`. -/
@[expose] def IsOrderedRegular {S : Type*} [Mul S] [LE S] (a : S) : Prop :=
  ∃ x : S, a ≤ a * x * a

/-- Characterization of `IsOrderedRegular a` as existential inequality `∃ x, a ≤ a * x * a`. -/
theorem isOrderedRegular_iff {S : Type*} [Mul S] [LE S] {a : S} :
    IsOrderedRegular a ↔ ∃ x : S, a ≤ a * x * a :=
  Iff.rfl

/-- An ordered regular element `a` belongs to the downward closure `(aSa]`. -/
theorem IsOrderedRegular.mem_downClosure_mul {S : Type*} [Mul S] [LE S] {a : S}
    (ha : IsOrderedRegular a) :
    a ∈ downClosure {y | ∃ x : S, y = a * x * a} :=
  let ⟨x, hx⟩ := ha
  ⟨a * x * a, ⟨x, rfl⟩, hx⟩

/-- Every von Neumann regular semigroup element (`∃ x, a * x * a = a`) is ordered regular. -/
theorem IsOrderedRegular.of_isSemigroupRegular {S : Type*} [Mul S] [Preorder S] {a : S}
    (h : ∃ x : S, a * x * a = a) :
    IsOrderedRegular a :=
  let ⟨x, hx⟩ := h
  ⟨x, hx.ge⟩

/-- A *regular ordered semigroup* is a partially ordered semigroup with monotone multiplication in
which every element is ordered regular (`∀ a, ∃ x, a ≤ a * x * a`). -/
class IsRegularOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] : Prop where
  /-- Every element `a` admits a witness `x` satisfying `a ≤ a * x * a`. -/
  orderedRegular : ∀ a : S, IsOrderedRegular a

/-- An *intra-regular ordered semigroup* is a partially ordered semigroup with monotone
multiplication in which every element `a` satisfies `a ≤ x * a^2 * y` for some `x, y`. -/
class IsIntraRegularOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] : Prop where
  /-- Every element `a` admits witnesses `x, y` satisfying `a ≤ x * (a * a) * y`. -/
  intraRegular : ∀ a : S, ∃ x y : S, a ≤ x * (a * a) * y

/-- `a'` is an *ordered inverse* of `a` if `a ≤ a * a' * a` and `a' ≤ a' * a * a'`. -/
@[expose] def IsOrderedInverse {S : Type*} [Mul S] [LE S] (a a' : S) : Prop :=
  a ≤ a * a' * a ∧ a' ≤ a' * a * a'

/-- Definitional characterization of `IsOrderedInverse a a'`. -/
theorem isOrderedInverse_iff {S : Type*} [Mul S] [LE S] {a a' : S} :
    IsOrderedInverse a a' ↔ a ≤ a * a' * a ∧ a' ≤ a' * a * a' :=
  Iff.rfl

/-- The ordered inverse relation is symmetric. -/
theorem IsOrderedInverse.symm {S : Type*} [Mul S] [LE S] {a a' : S}
    (h : IsOrderedInverse a a') :
    IsOrderedInverse a' a :=
  ⟨h.2, h.1⟩

/-- If `a'` is an ordered inverse of `a`, then `a` is ordered regular. -/
theorem IsOrderedInverse.isOrderedRegular_left {S : Type*} [Mul S] [LE S] {a a' : S}
    (h : IsOrderedInverse a a') :
    IsOrderedRegular a :=
  ⟨a', h.1⟩

/-- If `a'` is an ordered inverse of `a`, then `a'` is ordered regular. -/
theorem IsOrderedInverse.isOrderedRegular_right {S : Type*} [Mul S] [LE S] {a a' : S}
    (h : IsOrderedInverse a a') :
    IsOrderedRegular a' :=
  ⟨a, h.2⟩

/-- In an ordered semigroup with monotone multiplication, every ordered regular element `a`
admits at least one ordered inverse (`x * a * x` whenever `a ≤ a * x * a`). -/
theorem IsOrderedRegular.exists_isOrderedInverse {S : Type*} [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] {a : S} (ha : IsOrderedRegular a) :
    ∃ a' : S, IsOrderedInverse a a' := by
  obtain ⟨x, hx⟩ := ha
  have h1 : a ≤ a * (x * a * x) * a := by
    calc
      a ≤ a * x * a := hx
      _ ≤ a * x * (a * x * a) := mul_le_mul_right hx (a * x)
      _ = a * (x * a * x) * a := by simp only [mul_assoc]
  refine ⟨x * a * x, h1, ?_⟩
  calc
    x * a * x ≤ x * (a * (x * a * x) * a) * x :=
      mul_le_mul_left (mul_le_mul_right h1 x) x
    _ = (x * a * x) * a * (x * a * x) := by simp only [mul_assoc]

/-- The set `V(a)` of ordered inverses of `a`. -/
@[expose] def orderedInverses {S : Type*} [Mul S] [LE S] (a : S) : Set S :=
  {a' | IsOrderedInverse a a'}

/-- Definitional unfolding of `orderedInverses`. -/
theorem orderedInverses_def {S : Type*} [Mul S] [LE S] (a : S) :
    orderedInverses a = {a' | IsOrderedInverse a a'} :=
  rfl

/-- Membership in `orderedInverses a` is equivalent to `IsOrderedInverse a a'`. -/
@[simp, grind =]
theorem mem_orderedInverses_iff {S : Type*} [Mul S] [LE S] {a a' : S} :
    a' ∈ orderedInverses a ↔ IsOrderedInverse a a' :=
  Iff.rfl

/-- In a regular ordered semigroup, every element has a nonempty set of ordered inverses. -/
theorem orderedInverses_nonempty {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] [IsRegularOrderedSemigroup S] (a : S) :
    (orderedInverses a).Nonempty :=
  (IsRegularOrderedSemigroup.orderedRegular a).exists_isOrderedInverse

/-- An element `e` is an *ordered idempotent* if `e ≤ e * e`. -/
@[expose] def IsOrderedIdempotent {S : Type*} [Mul S] [LE S] (e : S) : Prop :=
  e ≤ e * e

/-- Definitional characterization of `IsOrderedIdempotent e`. -/
theorem isOrderedIdempotent_iff {S : Type*} [Mul S] [LE S] {e : S} :
    IsOrderedIdempotent e ↔ e ≤ e * e :=
  Iff.rfl

/-- Every strict idempotent (`e * e = e`) in a preordered magma is an ordered idempotent. -/
theorem IsOrderedIdempotent.of_mul_self_eq {S : Type*} [Mul S] [Preorder S] {e : S}
    (h : e * e = e) :
    IsOrderedIdempotent e :=
  h.ge

/-- The set `E(S)` of ordered idempotents of `S`. -/
@[expose] def orderedIdempotents (S : Type*) [Mul S] [LE S] : Set S :=
  {e | IsOrderedIdempotent e}

/-- Definitional unfolding of `orderedIdempotents`. -/
theorem orderedIdempotents_def (S : Type*) [Mul S] [LE S] :
    orderedIdempotents S = {e | IsOrderedIdempotent e} :=
  rfl

/-- Membership in `orderedIdempotents S` is equivalent to `IsOrderedIdempotent e`. -/
@[simp, grind =]
theorem mem_orderedIdempotents_iff {S : Type*} [Mul S] [LE S] {e : S} :
    e ∈ orderedIdempotents S ↔ IsOrderedIdempotent e :=
  Iff.rfl

/-- If `a'` is an ordered inverse of `a`, then `a * a'` is an ordered idempotent. -/
theorem IsOrderedInverse.mul_mem_orderedIdempotents_left {S : Type*} [Semigroup S] [PartialOrder S]
    [MulRightMono S] {a a' : S} (h : IsOrderedInverse a a') :
    a * a' ∈ orderedIdempotents S := by
  calc
    a * a' ≤ (a * a' * a) * a' := mul_le_mul_left h.1 a'
    _ = (a * a') * (a * a') := by simp only [mul_assoc]

/-- If `a'` is an ordered inverse of `a`, then `a' * a` is an ordered idempotent. -/
theorem IsOrderedInverse.mul_mem_orderedIdempotents_right {S : Type*} [Semigroup S]
    [PartialOrder S] [MulRightMono S] {a a' : S} (h : IsOrderedInverse a a') :
    a' * a ∈ orderedIdempotents S := by
  calc
    a' * a ≤ (a' * a * a') * a := mul_le_mul_left h.2 a
    _ = (a' * a) * (a' * a) := by simp only [mul_assoc]

/-- A *group-like ordered semigroup* is a partially ordered semigroup with monotone multiplication
in which for all `a, b` there exist `x, y` with `a ≤ x * b` and `a ≤ b * y`. -/
class IsGroupLikeOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] : Prop where
  /-- Every `a` is bounded above by both a left multiple and a right multiple of any `b`. -/
  exists_le_mul : ∀ a b : S, ∃ x y : S, a ≤ x * b ∧ a ≤ b * y

/-- A *completely regular ordered semigroup* is a partially ordered semigroup with monotone
multiplication in which every `a` satisfies `a ≤ a^2 * x * a^2` for some `x`. -/
class IsCompletelyRegularOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] : Prop where
  /-- Every element `a` admits a witness `x` satisfying `a ≤ a * a * x * (a * a)`. -/
  completelyRegular : ∀ a : S, ∃ x : S, a ≤ a * a * x * (a * a)

/-- Every completely regular ordered semigroup is a regular ordered semigroup. -/
instance (priority := 100) IsCompletelyRegularOrderedSemigroup.toIsRegularOrderedSemigroup
    (S : Type*) [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]
    [IsCompletelyRegularOrderedSemigroup S] : IsRegularOrderedSemigroup S where
  orderedRegular a := by
    obtain ⟨x, hx⟩ := IsCompletelyRegularOrderedSemigroup.completelyRegular a
    refine ⟨a * x * a, ?_⟩
    calc
      a ≤ a * a * x * (a * a) := hx
      _ = a * (a * x * a) * a := by simp only [mul_assoc]

/-- A *Clifford ordered semigroup* is a regular ordered semigroup in which ordered idempotents
quasi-commute with every element (`a * e ≤ e * u * a` and `e * a ≤ a * v * e`). -/
class IsCliffordOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] : Prop extends IsRegularOrderedSemigroup S where
  /-- For every `a` and every ordered idempotent `e`, there exist `u, v` with
  `a * e ≤ e * u * a` and `e * a ≤ a * v * e`. -/
  clifford : ∀ a : S, ∀ e ∈ orderedIdempotents S,
    ∃ u v : S, a * e ≤ e * u * a ∧ e * a ≤ a * v * e

end Regularity

section IdealsAndGreens

/-- A *left semigroup ideal* of an ordered magma is a nonempty lower set closed under left
multiplication. -/
@[expose] def IsLeftSemigroupIdeal {S : Type*} [Mul S] [LE S] (A : Set S) : Prop :=
  A.Nonempty ∧ (∀ s : S, ∀ a ∈ A, s * a ∈ A) ∧ IsLowerSet A

/-- A *right semigroup ideal* of an ordered magma is a nonempty lower set closed under right
multiplication. -/
@[expose] def IsRightSemigroupIdeal {S : Type*} [Mul S] [LE S] (A : Set S) : Prop :=
  A.Nonempty ∧ (∀ a ∈ A, ∀ s : S, a * s ∈ A) ∧ IsLowerSet A

/-- A *(two-sided) semigroup ideal* of an ordered magma is a nonempty lower set closed under both
left and right multiplication. -/
@[expose] def IsSemigroupIdeal {S : Type*} [Mul S] [LE S] (A : Set S) : Prop :=
  A.Nonempty ∧ (∀ s : S, ∀ a ∈ A, s * a ∈ A) ∧ (∀ a ∈ A, ∀ s : S, a * s ∈ A) ∧ IsLowerSet A

/-- A two-sided semigroup ideal is simultaneously a left and a right semigroup ideal. -/
theorem isSemigroupIdeal_iff_isLeft_and_isRight {S : Type*} [Mul S] [LE S] {A : Set S} :
    IsSemigroupIdeal A ↔ IsLeftSemigroupIdeal A ∧ IsRightSemigroupIdeal A where
  mp h := ⟨⟨h.1, h.2.1, h.2.2.2⟩, ⟨h.1, h.2.2.1, h.2.2.2⟩⟩
  mpr h := ⟨h.1.1, h.1.2.1, h.2.2.1, h.1.2.2⟩

/-- The principal left ideal `L(a) = (a ∪ Sa]` generated by `a`. -/
@[expose] def principalLeftIdeal {S : Type*} [Mul S] [LE S] (a : S) : Set S :=
  downClosure ({a} ∪ {x | ∃ s : S, x = s * a})

/-- The principal right ideal `R(a) = (a ∪ aS]` generated by `a`. -/
@[expose] def principalRightIdeal {S : Type*} [Mul S] [LE S] (a : S) : Set S :=
  downClosure ({a} ∪ {x | ∃ s : S, x = a * s})

/-- The principal two-sided ideal `J(a) = (a ∪ Sa ∪ aS ∪ SaS]` generated by `a`. -/
@[expose] def principalIdeal {S : Type*} [Mul S] [LE S] (a : S) : Set S :=
  downClosure
    ({a} ∪ {x | ∃ s : S, x = s * a} ∪ {x | ∃ s : S, x = a * s} ∪ {x | ∃ s t : S, x = s * a * t})

/-- Membership characterization for `principalLeftIdeal a` in a preordered magma. -/
theorem mem_principalLeftIdeal_iff {S : Type*} [Mul S] [Preorder S] {x a : S} :
    x ∈ principalLeftIdeal a ↔ x ≤ a ∨ ∃ s : S, x ≤ s * a := by
  simp only [principalLeftIdeal, mem_downClosure_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl | ⟨s, rfl⟩, hxy⟩
    · exact Or.inl hxy
    · exact Or.inr ⟨s, hxy⟩
  · rintro (hxa | ⟨s, hxs⟩)
    · exact ⟨a, Or.inl rfl, hxa⟩
    · exact ⟨s * a, Or.inr ⟨s, rfl⟩, hxs⟩

/-- Membership characterization for `principalRightIdeal a` in a preordered magma. -/
theorem mem_principalRightIdeal_iff {S : Type*} [Mul S] [Preorder S] {x a : S} :
    x ∈ principalRightIdeal a ↔ x ≤ a ∨ ∃ s : S, x ≤ a * s := by
  simp only [principalRightIdeal, mem_downClosure_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl | ⟨s, rfl⟩, hxy⟩
    · exact Or.inl hxy
    · exact Or.inr ⟨s, hxy⟩
  · rintro (hxa | ⟨s, hxs⟩)
    · exact ⟨a, Or.inl rfl, hxa⟩
    · exact ⟨a * s, Or.inr ⟨s, rfl⟩, hxs⟩

/-- Membership characterization for `principalIdeal a` in a preordered magma. -/
theorem mem_principalIdeal_iff {S : Type*} [Mul S] [Preorder S] {x a : S} :
    x ∈ principalIdeal a ↔
      x ≤ a ∨ (∃ s : S, x ≤ s * a) ∨ (∃ s : S, x ≤ a * s) ∨ (∃ s t : S, x ≤ s * a * t) := by
  simp only [principalIdeal, mem_downClosure_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ((rfl | ⟨s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, t, rfl⟩, hxy⟩
    · exact Or.inl hxy
    · exact Or.inr (Or.inl ⟨s, hxy⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, hxy⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hxy⟩))
  · rintro (hxa | ⟨s, hxs⟩ | ⟨s, hxs⟩ | ⟨s, t, hxst⟩)
    · exact ⟨a, Or.inl (Or.inl (Or.inl rfl)), hxa⟩
    · exact ⟨s * a, Or.inl (Or.inl (Or.inr ⟨s, rfl⟩)), hxs⟩
    · exact ⟨a * s, Or.inl (Or.inr ⟨s, rfl⟩), hxs⟩
    · exact ⟨s * a * t, Or.inr ⟨s, t, rfl⟩, hxst⟩

/-- Every element belongs to its own principal left ideal. -/
theorem self_mem_principalLeftIdeal {S : Type*} [Mul S] [Preorder S] (a : S) :
    a ∈ principalLeftIdeal a :=
  mem_principalLeftIdeal_iff.mpr (Or.inl le_rfl)

/-- Every element belongs to its own principal right ideal. -/
theorem self_mem_principalRightIdeal {S : Type*} [Mul S] [Preorder S] (a : S) :
    a ∈ principalRightIdeal a :=
  mem_principalRightIdeal_iff.mpr (Or.inl le_rfl)

/-- Every element belongs to its own principal two-sided ideal. -/
theorem self_mem_principalIdeal {S : Type*} [Mul S] [Preorder S] (a : S) :
    a ∈ principalIdeal a :=
  mem_principalIdeal_iff.mpr (Or.inl le_rfl)

/-- In an ordered semigroup with left-monotone multiplication, `principalLeftIdeal a` is a left
semigroup ideal. -/
theorem isLeftSemigroupIdeal_principalLeftIdeal {S : Type*} [Semigroup S] [Preorder S]
    [MulLeftMono S] (a : S) :
    IsLeftSemigroupIdeal (principalLeftIdeal a) := by
  refine ⟨⟨a, self_mem_principalLeftIdeal a⟩, ?_, isLowerSet_downClosure _⟩
  intro s x hx
  rw [mem_principalLeftIdeal_iff] at hx ⊢
  rcases hx with hxa | ⟨t, hxt⟩
  · exact Or.inr ⟨s, mul_le_mul_right hxa s⟩
  · refine Or.inr ⟨s * t, ?_⟩
    calc
      s * x ≤ s * (t * a) := mul_le_mul_right hxt s
      _ = (s * t) * a := (mul_assoc s t a).symm

/-- In an ordered semigroup with right-monotone multiplication, `principalRightIdeal a` is a right
semigroup ideal. -/
theorem isRightSemigroupIdeal_principalRightIdeal {S : Type*} [Semigroup S] [Preorder S]
    [MulRightMono S] (a : S) :
    IsRightSemigroupIdeal (principalRightIdeal a) := by
  refine ⟨⟨a, self_mem_principalRightIdeal a⟩, ?_, isLowerSet_downClosure _⟩
  intro x hx s
  rw [mem_principalRightIdeal_iff] at hx ⊢
  rcases hx with hxa | ⟨t, hxt⟩
  · exact Or.inr ⟨s, mul_le_mul_left hxa s⟩
  · refine Or.inr ⟨t * s, ?_⟩
    calc
      x * s ≤ (a * t) * s := mul_le_mul_left hxt s
      _ = a * (t * s) := mul_assoc a t s

/-- In an ordered semigroup with monotone multiplication, `principalIdeal a` is a two-sided
semigroup ideal. -/
theorem isSemigroupIdeal_principalIdeal {S : Type*} [Semigroup S] [Preorder S]
    [MulLeftMono S] [MulRightMono S] (a : S) :
    IsSemigroupIdeal (principalIdeal a) := by
  refine ⟨⟨a, self_mem_principalIdeal a⟩, ?_, ?_, isLowerSet_downClosure _⟩
  · intro u x hx
    rw [mem_principalIdeal_iff] at hx ⊢
    rcases hx with hxa | ⟨s, hxs⟩ | ⟨t, hxt⟩ | ⟨s, t, hxst⟩
    · exact Or.inr (Or.inl ⟨u, mul_le_mul_right hxa u⟩)
    · refine Or.inr (Or.inl ⟨u * s, ?_⟩)
      calc
        u * x ≤ u * (s * a) := mul_le_mul_right hxs u
        _ = (u * s) * a := (mul_assoc u s a).symm
    · refine Or.inr (Or.inr (Or.inr ⟨u, t, ?_⟩))
      calc
        u * x ≤ u * (a * t) := mul_le_mul_right hxt u
        _ = u * a * t := (mul_assoc u a t).symm
    · refine Or.inr (Or.inr (Or.inr ⟨u * s, t, ?_⟩))
      calc
        u * x ≤ u * (s * a * t) := mul_le_mul_right hxst u
        _ = (u * s) * a * t := by simp only [mul_assoc]
  · intro x hx v
    rw [mem_principalIdeal_iff] at hx ⊢
    rcases hx with hxa | ⟨s, hxs⟩ | ⟨t, hxt⟩ | ⟨s, t, hxst⟩
    · exact Or.inr (Or.inr (Or.inl ⟨v, mul_le_mul_left hxa v⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨s, v, mul_le_mul_left hxs v⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨t * v, ?_⟩))
      calc
        x * v ≤ (a * t) * v := mul_le_mul_left hxt v
        _ = a * (t * v) := mul_assoc a t v
    · refine Or.inr (Or.inr (Or.inr ⟨s, t * v, ?_⟩))
      calc
        x * v ≤ (s * a * t) * v := mul_le_mul_left hxst v
        _ = s * a * (t * v) := by simp only [mul_assoc]

/-- `principalLeftIdeal a` is the least left semigroup ideal containing `a`. -/
theorem principalLeftIdeal_subset_iff {S : Type*} [Mul S] [Preorder S] {A : Set S}
    (hA : IsLeftSemigroupIdeal A) (a : S) :
    principalLeftIdeal a ⊆ A ↔ a ∈ A := by
  refine ⟨fun h ↦ h (self_mem_principalLeftIdeal a), fun ha x hx ↦ ?_⟩
  rw [mem_principalLeftIdeal_iff] at hx
  rcases hx with hxa | ⟨s, hxs⟩
  · exact hA.2.2 hxa ha
  · exact hA.2.2 hxs (hA.2.1 s a ha)

/-- `principalRightIdeal a` is the least right semigroup ideal containing `a`. -/
theorem principalRightIdeal_subset_iff {S : Type*} [Mul S] [Preorder S] {A : Set S}
    (hA : IsRightSemigroupIdeal A) (a : S) :
    principalRightIdeal a ⊆ A ↔ a ∈ A := by
  refine ⟨fun h ↦ h (self_mem_principalRightIdeal a), fun ha x hx ↦ ?_⟩
  rw [mem_principalRightIdeal_iff] at hx
  rcases hx with hxa | ⟨s, hxs⟩
  · exact hA.2.2 hxa ha
  · exact hA.2.2 hxs (hA.2.1 a ha s)

/-- `principalIdeal a` is the least two-sided semigroup ideal containing `a`. -/
theorem principalIdeal_subset_iff {S : Type*} [Mul S] [Preorder S] {A : Set S}
    (hA : IsSemigroupIdeal A) (a : S) :
    principalIdeal a ⊆ A ↔ a ∈ A := by
  refine ⟨fun h ↦ h (self_mem_principalIdeal a), fun ha x hx ↦ ?_⟩
  rw [mem_principalIdeal_iff] at hx
  rcases hx with hxa | ⟨s, hxs⟩ | ⟨t, hxt⟩ | ⟨s, t, hxst⟩
  · exact hA.2.2.2 hxa ha
  · exact hA.2.2.2 hxs (hA.2.1 s a ha)
  · exact hA.2.2.2 hxt (hA.2.2.1 a ha t)
  · exact hA.2.2.2 hxst (hA.2.2.1 (s * a) (hA.2.1 s a ha) t)

/-- Green's `ℒ`-relation on an ordered magma: `a ℒ b` iff
`principalLeftIdeal a = principalLeftIdeal b`. -/
@[expose] def greenL {S : Type*} [Mul S] [LE S] (a b : S) : Prop :=
  principalLeftIdeal a = principalLeftIdeal b

/-- Green's `ℛ`-relation on an ordered magma: `a ℛ b` iff
`principalRightIdeal a = principalRightIdeal b`. -/
@[expose] def greenR {S : Type*} [Mul S] [LE S] (a b : S) : Prop :=
  principalRightIdeal a = principalRightIdeal b

/-- Green's `𝒥`-relation on an ordered magma: `a 𝒥 b` iff `principalIdeal a = principalIdeal b`. -/
@[expose] def greenJ {S : Type*} [Mul S] [LE S] (a b : S) : Prop :=
  principalIdeal a = principalIdeal b

/-- Green's `ℋ`-relation on an ordered magma: `ℋ = ℒ ∩ ℛ`. -/
@[expose] def greenH {S : Type*} [Mul S] [LE S] (a b : S) : Prop :=
  greenL a b ∧ greenR a b

/-- Green's `𝒟`-relation on an ordered magma: the join `ℒ ∨ ℛ` in the lattice of equivalence
relations (`Relation.EqvGen (fun x y ↦ greenL x y ∨ greenR x y)`). -/
@[expose] def greenD {S : Type*} [Mul S] [LE S] (a b : S) : Prop :=
  Relation.EqvGen (fun x y ↦ greenL x y ∨ greenR x y) a b

/-- Definitional characterization of `greenL`. -/
theorem greenL_iff {S : Type*} [Mul S] [LE S] {a b : S} :
    greenL a b ↔ principalLeftIdeal a = principalLeftIdeal b :=
  Iff.rfl

/-- Definitional characterization of `greenR`. -/
theorem greenR_iff {S : Type*} [Mul S] [LE S] {a b : S} :
    greenR a b ↔ principalRightIdeal a = principalRightIdeal b :=
  Iff.rfl

/-- Definitional characterization of `greenJ`. -/
theorem greenJ_iff {S : Type*} [Mul S] [LE S] {a b : S} :
    greenJ a b ↔ principalIdeal a = principalIdeal b :=
  Iff.rfl

/-- Definitional characterization of `greenH`. -/
theorem greenH_iff {S : Type*} [Mul S] [LE S] {a b : S} :
    greenH a b ↔ greenL a b ∧ greenR a b :=
  Iff.rfl

/-- Definitional unfolding of `greenD`. -/
theorem greenD_def {S : Type*} [Mul S] [LE S] (a b : S) :
    greenD a b = Relation.EqvGen (fun x y ↦ greenL x y ∨ greenR x y) a b :=
  rfl

/-- Reflexivity of `greenL`. -/
theorem greenL_refl {S : Type*} [Mul S] [LE S] (a : S) : greenL a a :=
  rfl

/-- Symmetry of `greenL`. -/
theorem greenL_symm {S : Type*} [Mul S] [LE S] {a b : S} (h : greenL a b) : greenL b a :=
  h.symm

/-- Transitivity of `greenL`. -/
theorem greenL_trans {S : Type*} [Mul S] [LE S] {a b c : S} (h₁ : greenL a b)
    (h₂ : greenL b c) :
    greenL a c :=
  h₁.trans h₂

/-- `greenL` is an equivalence relation. -/
theorem equivalence_greenL {S : Type*} [Mul S] [LE S] : Equivalence (greenL (S := S)) :=
  ⟨greenL_refl, fun h ↦ greenL_symm h, fun h₁ h₂ ↦ greenL_trans h₁ h₂⟩

/-- Reflexivity of `greenR`. -/
theorem greenR_refl {S : Type*} [Mul S] [LE S] (a : S) : greenR a a :=
  rfl

/-- Symmetry of `greenR`. -/
theorem greenR_symm {S : Type*} [Mul S] [LE S] {a b : S} (h : greenR a b) : greenR b a :=
  h.symm

/-- Transitivity of `greenR`. -/
theorem greenR_trans {S : Type*} [Mul S] [LE S] {a b c : S} (h₁ : greenR a b)
    (h₂ : greenR b c) :
    greenR a c :=
  h₁.trans h₂

/-- `greenR` is an equivalence relation. -/
theorem equivalence_greenR {S : Type*} [Mul S] [LE S] : Equivalence (greenR (S := S)) :=
  ⟨greenR_refl, fun h ↦ greenR_symm h, fun h₁ h₂ ↦ greenR_trans h₁ h₂⟩

/-- Reflexivity of `greenJ`. -/
theorem greenJ_refl {S : Type*} [Mul S] [LE S] (a : S) : greenJ a a :=
  rfl

/-- Symmetry of `greenJ`. -/
theorem greenJ_symm {S : Type*} [Mul S] [LE S] {a b : S} (h : greenJ a b) : greenJ b a :=
  h.symm

/-- Transitivity of `greenJ`. -/
theorem greenJ_trans {S : Type*} [Mul S] [LE S] {a b c : S} (h₁ : greenJ a b)
    (h₂ : greenJ b c) :
    greenJ a c :=
  h₁.trans h₂

/-- `greenJ` is an equivalence relation. -/
theorem equivalence_greenJ {S : Type*} [Mul S] [LE S] : Equivalence (greenJ (S := S)) :=
  ⟨greenJ_refl, fun h ↦ greenJ_symm h, fun h₁ h₂ ↦ greenJ_trans h₁ h₂⟩

/-- Reflexivity of `greenH`. -/
theorem greenH_refl {S : Type*} [Mul S] [LE S] (a : S) : greenH a a :=
  ⟨rfl, rfl⟩

/-- Symmetry of `greenH`. -/
theorem greenH_symm {S : Type*} [Mul S] [LE S] {a b : S} (h : greenH a b) : greenH b a :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `greenH`. -/
theorem greenH_trans {S : Type*} [Mul S] [LE S] {a b c : S} (h₁ : greenH a b)
    (h₂ : greenH b c) :
    greenH a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- `greenH` is an equivalence relation. -/
theorem equivalence_greenH {S : Type*} [Mul S] [LE S] : Equivalence (greenH (S := S)) :=
  ⟨greenH_refl, fun h ↦ greenH_symm h, fun h₁ h₂ ↦ greenH_trans h₁ h₂⟩

/-- Reflexivity of `greenD`. -/
theorem greenD_refl {S : Type*} [Mul S] [LE S] (a : S) : greenD a a :=
  Relation.EqvGen.refl a

/-- Symmetry of `greenD`. -/
theorem greenD_symm {S : Type*} [Mul S] [LE S] {a b : S} (h : greenD a b) : greenD b a :=
  Relation.EqvGen.symm a b h

/-- Transitivity of `greenD`. -/
theorem greenD_trans {S : Type*} [Mul S] [LE S] {a b c : S} (h₁ : greenD a b)
    (h₂ : greenD b c) :
    greenD a c :=
  Relation.EqvGen.trans a b c h₁ h₂

/-- `greenD` is an equivalence relation. -/
theorem equivalence_greenD {S : Type*} [Mul S] [LE S] : Equivalence (greenD (S := S)) :=
  ⟨greenD_refl, fun h ↦ greenD_symm h, fun h₁ h₂ ↦ greenD_trans h₁ h₂⟩

/-- Green's `ℒ`-relation implies Green's `𝒟`-relation (`ℒ ⊆ 𝒟`). -/
theorem greenL_le_greenD {S : Type*} [Mul S] [LE S] {a b : S} (h : greenL a b) : greenD a b :=
  Relation.EqvGen.rel a b (Or.inl h)

/-- Green's `ℛ`-relation implies Green's `𝒟`-relation (`ℛ ⊆ 𝒟`). -/
theorem greenR_le_greenD {S : Type*} [Mul S] [LE S] {a b : S} (h : greenR a b) : greenD a b :=
  Relation.EqvGen.rel a b (Or.inr h)

/-- Green's `ℋ`-relation implies Green's `ℒ`-relation (`ℋ ⊆ ℒ`). -/
theorem greenH_le_greenL {S : Type*} [Mul S] [LE S] {a b : S} (h : greenH a b) : greenL a b :=
  h.1

/-- Green's `ℋ`-relation implies Green's `ℛ`-relation (`ℋ ⊆ ℛ`). -/
theorem greenH_le_greenR {S : Type*} [Mul S] [LE S] {a b : S} (h : greenH a b) : greenR a b :=
  h.2

/-- In an ordered semigroup with monotone multiplication, `greenL a b` implies `greenJ a b`. -/
theorem greenL_le_greenJ {S : Type*} [Semigroup S] [Preorder S] [MulLeftMono S] [MulRightMono S]
    {a b : S} (h : greenL a b) :
    greenJ a b := by
  have ha : a ∈ principalIdeal b := by
    have haL : a ∈ principalLeftIdeal b := h ▸ self_mem_principalLeftIdeal a
    rw [mem_principalLeftIdeal_iff] at haL
    rw [mem_principalIdeal_iff]
    rcases haL with h1 | ⟨s, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨s, h2⟩)
  have hb : b ∈ principalIdeal a := by
    have hbL : b ∈ principalLeftIdeal a := h.symm ▸ self_mem_principalLeftIdeal b
    rw [mem_principalLeftIdeal_iff] at hbL
    rw [mem_principalIdeal_iff]
    rcases hbL with h1 | ⟨s, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨s, h2⟩)
  exact Set.Subset.antisymm
    ((principalIdeal_subset_iff (isSemigroupIdeal_principalIdeal b) a).mpr ha)
    ((principalIdeal_subset_iff (isSemigroupIdeal_principalIdeal a) b).mpr hb)

/-- In an ordered semigroup with monotone multiplication, `greenR a b` implies `greenJ a b`. -/
theorem greenR_le_greenJ {S : Type*} [Semigroup S] [Preorder S] [MulLeftMono S] [MulRightMono S]
    {a b : S} (h : greenR a b) :
    greenJ a b := by
  have ha : a ∈ principalIdeal b := by
    have haR : a ∈ principalRightIdeal b := h ▸ self_mem_principalRightIdeal a
    rw [mem_principalRightIdeal_iff] at haR
    rw [mem_principalIdeal_iff]
    rcases haR with h1 | ⟨s, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl ⟨s, h2⟩))
  have hb : b ∈ principalIdeal a := by
    have hbR : b ∈ principalRightIdeal a := h.symm ▸ self_mem_principalRightIdeal b
    rw [mem_principalRightIdeal_iff] at hbR
    rw [mem_principalIdeal_iff]
    rcases hbR with h1 | ⟨s, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl ⟨s, h2⟩))
  exact Set.Subset.antisymm
    ((principalIdeal_subset_iff (isSemigroupIdeal_principalIdeal b) a).mpr ha)
    ((principalIdeal_subset_iff (isSemigroupIdeal_principalIdeal a) b).mpr hb)

/-- In an ordered semigroup with monotone multiplication, `greenD` is contained in `greenJ`
(`𝒟 ⊆ 𝒥`). -/
theorem greenD_le_greenJ {S : Type*} [Semigroup S] [Preorder S] [MulLeftMono S] [MulRightMono S]
    {a b : S} (h : greenD a b) :
    greenJ a b := by
  induction h with
  | rel _ _ hLR =>
    rcases hLR with hL | hR
    · exact greenL_le_greenJ hL
    · exact greenR_le_greenJ hR
  | refl _ => exact greenJ_refl _
  | symm _ _ _ ih => exact greenJ_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact greenJ_trans ih₁ ih₂

/-- An *inverse ordered semigroup* is a regular ordered semigroup in which any two ordered inverses
of the same element are `ℋ`-related (`greenH a' a''`). -/
class IsInverseOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] : Prop extends IsRegularOrderedSemigroup S where
  /-- Any two ordered inverses `a', a''` of `a` lie in the same `ℋ`-class. -/
  greenH_of_mem_orderedInverses :
    ∀ {a a' a'' : S}, a' ∈ orderedInverses a → a'' ∈ orderedInverses a → greenH a' a''

section RegularGreens

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]
  [IsRegularOrderedSemigroup S]

/-- In a regular ordered semigroup, `principalLeftIdeal a` simplifies to `(Sa]`. -/
theorem principalLeftIdeal_eq_downClosure_mul (a : S) :
    principalLeftIdeal a = downClosure {y | ∃ s : S, y = s * a} := by
  ext x
  rw [mem_principalLeftIdeal_iff, mem_downClosure_iff]
  constructor
  · rintro (hxa | ⟨s, hxs⟩)
    · obtain ⟨u, hu⟩ := IsRegularOrderedSemigroup.orderedRegular a
      refine ⟨(a * u) * a, ⟨a * u, rfl⟩, ?_⟩
      calc
        x ≤ a := hxa
        _ ≤ a * u * a := hu
    · exact ⟨s * a, ⟨s, rfl⟩, hxs⟩
  · rintro ⟨_, ⟨s, rfl⟩, hxs⟩
    exact Or.inr ⟨s, hxs⟩

/-- In a regular ordered semigroup, `principalRightIdeal a` simplifies to `(aS]`. -/
theorem principalRightIdeal_eq_downClosure_mul (a : S) :
    principalRightIdeal a = downClosure {y | ∃ s : S, y = a * s} := by
  ext x
  rw [mem_principalRightIdeal_iff, mem_downClosure_iff]
  constructor
  · rintro (hxa | ⟨s, hxs⟩)
    · obtain ⟨u, hu⟩ := IsRegularOrderedSemigroup.orderedRegular a
      refine ⟨a * (u * a), ⟨u * a, rfl⟩, ?_⟩
      calc
        x ≤ a := hxa
        _ ≤ a * u * a := hu
        _ = a * (u * a) := mul_assoc a u a
    · exact ⟨a * s, ⟨s, rfl⟩, hxs⟩
  · rintro ⟨_, ⟨s, rfl⟩, hxs⟩
    exact Or.inr ⟨s, hxs⟩

/-- In a regular ordered semigroup, `a ℒ b` holds if and only if `(Sa] = (Sb]`. -/
theorem greenL_iff_downClosure_mul (a b : S) :
    greenL a b ↔
      downClosure {y | ∃ s : S, y = s * a} = downClosure {y | ∃ s : S, y = s * b} := by
  simp only [greenL, principalLeftIdeal_eq_downClosure_mul]

/-- In a regular ordered semigroup, `a ℛ b` holds if and only if `(aS] = (bS]`. -/
theorem greenR_iff_downClosure_mul (a b : S) :
    greenR a b ↔
      downClosure {y | ∃ s : S, y = a * s} = downClosure {y | ∃ s : S, y = b * s} := by
  simp only [greenR, principalRightIdeal_eq_downClosure_mul]

/-- In a regular ordered semigroup, `a ℒ b` holds if and only if there exist `x, y` such that
`a ≤ x * b` and `b ≤ y * a`. -/
theorem greenL_iff_exists_le (a b : S) :
    greenL a b ↔ (∃ x : S, a ≤ x * b) ∧ (∃ y : S, b ≤ y * a) := by
  constructor
  · intro h
    have ha : a ∈ downClosure {z | ∃ s : S, z = s * b} := by
      rw [← principalLeftIdeal_eq_downClosure_mul b, ← h]
      exact self_mem_principalLeftIdeal a
    have hb : b ∈ downClosure {z | ∃ s : S, z = s * a} := by
      rw [← principalLeftIdeal_eq_downClosure_mul a, h]
      exact self_mem_principalLeftIdeal b
    rcases ha with ⟨_, ⟨x, rfl⟩, hx⟩
    rcases hb with ⟨_, ⟨y, rfl⟩, hy⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have ha : a ∈ principalLeftIdeal b := mem_principalLeftIdeal_iff.mpr (Or.inr ⟨x, hx⟩)
    have hb : b ∈ principalLeftIdeal a := mem_principalLeftIdeal_iff.mpr (Or.inr ⟨y, hy⟩)
    exact Set.Subset.antisymm
      ((principalLeftIdeal_subset_iff (isLeftSemigroupIdeal_principalLeftIdeal b) a).mpr ha)
      ((principalLeftIdeal_subset_iff (isLeftSemigroupIdeal_principalLeftIdeal a) b).mpr hb)

/-- In a regular ordered semigroup, `a ℛ b` holds if and only if there exist `x, y` such that
`a ≤ b * x` and `b ≤ a * y`. -/
theorem greenR_iff_exists_le (a b : S) :
    greenR a b ↔ (∃ x : S, a ≤ b * x) ∧ (∃ y : S, b ≤ a * y) := by
  constructor
  · intro h
    have ha : a ∈ downClosure {z | ∃ s : S, z = b * s} := by
      rw [← principalRightIdeal_eq_downClosure_mul b, ← h]
      exact self_mem_principalRightIdeal a
    have hb : b ∈ downClosure {z | ∃ s : S, z = a * s} := by
      rw [← principalRightIdeal_eq_downClosure_mul a, h]
      exact self_mem_principalRightIdeal b
    rcases ha with ⟨_, ⟨x, rfl⟩, hx⟩
    rcases hb with ⟨_, ⟨y, rfl⟩, hy⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have ha : a ∈ principalRightIdeal b := mem_principalRightIdeal_iff.mpr (Or.inr ⟨x, hx⟩)
    have hb : b ∈ principalRightIdeal a := mem_principalRightIdeal_iff.mpr (Or.inr ⟨y, hy⟩)
    exact Set.Subset.antisymm
      ((principalRightIdeal_subset_iff (isRightSemigroupIdeal_principalRightIdeal b) a).mpr ha)
      ((principalRightIdeal_subset_iff (isRightSemigroupIdeal_principalRightIdeal a) b).mpr hb)

end RegularGreens

section BenchmarkInstances

/-- Any partially ordered group with monotone multiplication is a group-like ordered semigroup. -/
instance (priority := 100) Group.toIsGroupLikeOrderedSemigroup (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] :
    IsGroupLikeOrderedSemigroup G where
  exists_le_mul a b := ⟨a * b⁻¹, b⁻¹ * a, by simp, by simp⟩

/-- Any partially ordered group with monotone multiplication is a regular ordered semigroup. -/
instance (priority := 100) Group.toIsRegularOrderedSemigroup (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] :
    IsRegularOrderedSemigroup G where
  orderedRegular a := ⟨a⁻¹, by simp⟩

/-- Any partially ordered group with monotone multiplication is an intra-regular ordered
semigroup. -/
instance (priority := 100) Group.toIsIntraRegularOrderedSemigroup (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] :
    IsIntraRegularOrderedSemigroup G where
  intraRegular a := ⟨a⁻¹, 1, by simp⟩

/-- Any partially ordered group with monotone multiplication is a completely regular ordered
semigroup. -/
instance (priority := 100) Group.toIsCompletelyRegularOrderedSemigroup (G : Type*) [Group G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] :
    IsCompletelyRegularOrderedSemigroup G where
  completelyRegular a := ⟨a⁻¹ * a⁻¹ * a⁻¹, by simp [mul_assoc]⟩

/-- Any partially ordered commutative group with monotone multiplication is a Clifford ordered
semigroup. -/
instance (priority := 100) CommGroup.toIsCliffordOrderedSemigroup (G : Type*) [CommGroup G]
    [PartialOrder G] [MulLeftMono G] [MulRightMono G] :
    IsCliffordOrderedSemigroup G where
  clifford a e _ := ⟨1, 1, by simp [mul_comm], by simp [mul_comm]⟩

/-- Left multiplication in `PUnit.{u + 1}` is monotone. -/
scoped instance PUnit.instMulLeftMono.{u} : MulLeftMono PUnit.{u + 1} where
  elim _ _ _ _ := le_rfl

/-- Right multiplication in `PUnit.{u + 1}` is monotone. -/
scoped instance PUnit.instMulRightMono.{u} : MulRightMono PUnit.{u + 1} where
  elim _ _ _ _ := le_rfl

/-- The trivial ordered semigroup `PUnit.{u + 1}` is an inverse ordered semigroup. -/
scoped instance PUnit.instIsInverseOrderedSemigroup.{u} :
    IsInverseOrderedSemigroup PUnit.{u + 1} where
  greenH_of_mem_orderedInverses _ _ := greenH_refl PUnit.unit

/-- Right multiplication in `WithZero S` is monotone whenever right multiplication in `S` is
monotone. -/
scoped instance WithZero.instMulRightMono (S : Type*) [Mul S] [Preorder S] [MulRightMono S] :
    MulRightMono (WithZero S) where
  elim _ _ _ h := mul_le_mul_of_nonneg_right h zero_le

/-- Adjoining an absorbing bottom element `0` preserves regular ordered semigroups. -/
scoped instance WithZero.instIsRegularOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] [IsRegularOrderedSemigroup S] :
    IsRegularOrderedSemigroup (WithZero S) where
  orderedRegular
    | 0 => ⟨0, by simp⟩
    | (a : S) =>
      let ⟨x, hx⟩ := IsRegularOrderedSemigroup.orderedRegular a
      ⟨(x : WithZero S), by exact_mod_cast hx⟩

/-- Adjoining an absorbing bottom element `0` preserves the structure of an inverse ordered
semigroup, yielding finite chains `WithZero PUnit`, `WithZero (WithZero PUnit)`, etc. -/
scoped instance WithZero.instIsInverseOrderedSemigroup (S : Type*) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] [IsInverseOrderedSemigroup S] :
    IsInverseOrderedSemigroup (WithZero S) where
  greenH_of_mem_orderedInverses {a a' a''} ha' ha'' := by
    cases a with
    | zero =>
      have eq_zero : ∀ b : WithZero S, b ∈ orderedInverses (0 : WithZero S) → b = 0 := by
        intro b hb
        have h := hb.2
        simp only [mul_zero, zero_mul] at h
        exact nonpos_iff_eq_zero.mp h
      rw [eq_zero a' ha', eq_zero a'' ha'']
      exact greenH_refl 0
    | coe x =>
      obtain ⟨y', rfl⟩ : ∃ y' : S, a' = (y' : WithZero S) := by
        cases a' with
        | zero =>
          have h := ha'.1
          simp at h
        | coe y' => exact ⟨y', rfl⟩
      obtain ⟨y'', rfl⟩ : ∃ y'' : S, a'' = (y'' : WithZero S) := by
        cases a'' with
        | zero =>
          have h := ha''.1
          simp at h
        | coe y'' => exact ⟨y'', rfl⟩
      have hy' : y' ∈ orderedInverses x :=
        ⟨WithZero.coe_le_coe.mp ha'.1, WithZero.coe_le_coe.mp ha'.2⟩
      have hy'' : y'' ∈ orderedInverses x :=
        ⟨WithZero.coe_le_coe.mp ha''.1, WithZero.coe_le_coe.mp ha''.2⟩
      have hH : greenH y' y'' :=
        IsInverseOrderedSemigroup.greenH_of_mem_orderedInverses hy' hy''
      rw [greenH, greenL_iff_exists_le, greenR_iff_exists_le] at hH ⊢
      rcases hH with ⟨⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩, ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩⟩
      exact ⟨⟨⟨(u₁ : WithZero S), WithZero.coe_le_coe.mpr hu₁⟩,
        ⟨(v₁ : WithZero S), WithZero.coe_le_coe.mpr hv₁⟩⟩,
        ⟨⟨(u₂ : WithZero S), WithZero.coe_le_coe.mpr hu₂⟩,
        ⟨(v₂ : WithZero S), WithZero.coe_le_coe.mpr hv₂⟩⟩⟩

end BenchmarkInstances

end IdealsAndGreens

section Morphisms

/-- Bundled monotone multiplicative homomorphisms `α → β` between preordered magmas. -/
structure OrderSemigroupHom (α β : Type*) [Mul α] [Preorder α] [Mul β] [Preorder β]
    extends α →ₙ* β where
  /-- An `OrderSemigroupHom` is monotone. -/
  monotone' : Monotone toFun

namespace OrderSemigroupHom

section Preorder

variable {α β γ : Type*} [Mul α] [Preorder α] [Mul β] [Preorder β] [Mul γ] [Preorder γ]

instance : FunLike (OrderSemigroupHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

instance : MulHomClass (OrderSemigroupHom α β) α β where
  map_mul f := f.map_mul'

instance : OrderHomClass (OrderSemigroupHom α β) α β where
  map_rel f _ _ h := f.monotone' h

/-- Extensionality for `OrderSemigroupHom`: two homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : OrderSemigroupHom α β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `OrderSemigroupHom.mk` on an element. -/
@[simp]
theorem coe_mk (f : α →ₙ* β) (h : Monotone f) :
    (OrderSemigroupHom.mk f h : α → β) = f :=
  rfl

/-- Reconstructing an `OrderSemigroupHom` from its underlying `MulHom`. -/
@[simp]
theorem mk_coe (f : OrderSemigroupHom α β) (h : Monotone (f : α →ₙ* β)) :
    OrderSemigroupHom.mk (f : α →ₙ* β) h = f := by
  ext
  rfl

/-- Coercion from `OrderSemigroupHom` to `MulHom` agrees with function coercion. -/
@[simp]
theorem coe_toMulHom (f : OrderSemigroupHom α β) : ((f : α →ₙ* β) : α → β) = f :=
  rfl

/-- Reinterpret an `OrderSemigroupHom` as a monotone map `α →o β`. -/
@[expose] def toOrderHom (f : OrderSemigroupHom α β) : α →o β where
  toFun := f
  monotone' := f.monotone'

/-- Coercion from `OrderSemigroupHom.toOrderHom` agrees with function coercion. -/
@[simp]
theorem coe_toOrderHom (f : OrderSemigroupHom α β) : (f.toOrderHom : α → β) = f :=
  rfl

section

variable (α)

/-- The identity ordered semigroup homomorphism. -/
@[expose] protected def id : OrderSemigroupHom α α where
  toFun := id
  map_mul' _ _ := rfl
  monotone' := monotone_id

end

/-- Application of the identity `OrderSemigroupHom`. -/
@[simp]
theorem id_apply (a : α) : OrderSemigroupHom.id α a = a :=
  rfl

/-- Composition of two ordered semigroup homomorphisms. -/
@[expose] def comp (g : OrderSemigroupHom β γ) (f : OrderSemigroupHom α β) :
    OrderSemigroupHom α γ where
  toFun := g ∘ f
  map_mul' x y := by simp [map_mul]
  monotone' := g.monotone'.comp f.monotone'

/-- Application of a composed `OrderSemigroupHom`. -/
@[simp]
theorem comp_apply (g : OrderSemigroupHom β γ) (f : OrderSemigroupHom α β) (a : α) :
    (g.comp f) a = g (f a) :=
  rfl

end Preorder

end OrderSemigroupHom

section IsoOfBijective

variable {α β : Type*} [Mul α] [Preorder α] [Mul β] [Preorder β]

/-- Reinterpret a Mathlib `OrderMonoidIso` (`α ≃*o β`) as an `OrderSemigroupHom`. -/
@[expose] def toOrderSemigroupHom (f : α ≃*o β) : OrderSemigroupHom α β where
  toFun := f
  map_mul' := map_mul f
  monotone' := OrderHomClass.monotone f

/-- Coercion from `toOrderSemigroupHom` agrees with function coercion. -/
@[simp]
theorem coe_toOrderSemigroupHom (f : α ≃*o β) : (toOrderSemigroupHom f : α → β) = f :=
  rfl

/-- Construct an `OrderMonoidIso` (`α ≃*o β`) from a bijective order-reflecting
`OrderSemigroupHom`. -/
@[expose] noncomputable def isoOfBijective (f : OrderSemigroupHom α β) (hf : Function.Bijective f)
    (hord : ∀ {a b : α}, f a ≤ f b ↔ a ≤ b) :
    α ≃*o β where
  toMulEquiv := MulEquiv.ofBijective f hf
  map_le_map_iff' := hord

/-- Forward application of `PaperLib.OrderedSemigroup.isoOfBijective` agrees with `f`. -/
@[simp]
theorem isoOfBijective_apply (f : OrderSemigroupHom α β) (hf : Function.Bijective f)
    (hord : ∀ {a b : α}, f a ≤ f b ↔ a ≤ b) (a : α) :
    isoOfBijective f hf hord a = f a :=
  rfl

/-- Inverse application of `PaperLib.OrderedSemigroup.isoOfBijective` satisfies
`f ((isoOfBijective ...).symm b) = b`. -/
@[simp]
theorem apply_isoOfBijective_symm_apply (f : OrderSemigroupHom α β) (hf : Function.Bijective f)
    (hord : ∀ {a b : α}, f a ≤ f b ↔ a ≤ b) (b : β) :
    f ((isoOfBijective f hf hord).symm b) = b :=
  (isoOfBijective f hf hord).apply_symm_apply b

/-- Left inverse cancellation for `PaperLib.OrderedSemigroup.isoOfBijective`. -/
@[simp]
theorem isoOfBijective_symm_apply_apply (f : OrderSemigroupHom α β) (hf : Function.Bijective f)
    (hord : ∀ {a b : α}, f a ≤ f b ↔ a ≤ b) (a : α) :
    (isoOfBijective f hf hord).symm (f a) = a :=
  (isoOfBijective f hf hord).symm_apply_apply a

/-- The underlying `MulEquiv` of `PaperLib.OrderedSemigroup.isoOfBijective` is
`MulEquiv.ofBijective`. -/
@[simp]
theorem toMulEquiv_isoOfBijective (f : OrderSemigroupHom α β) (hf : Function.Bijective f)
    (hord : ∀ {a b : α}, f a ≤ f b ↔ a ≤ b) :
    (isoOfBijective f hf hord).toMulEquiv = MulEquiv.ofBijective f hf :=
  rfl

/-- Forgetting invertibility of `PaperLib.OrderedSemigroup.isoOfBijective f hf hord` recovers `f`.
-/
@[simp]
theorem toOrderSemigroupHom_isoOfBijective (f : OrderSemigroupHom α β) (hf : Function.Bijective f)
    (hord : ∀ {a b : α}, f a ≤ f b ↔ a ≤ b) :
    toOrderSemigroupHom (isoOfBijective f hf hord) = f := by
  ext a
  rfl

/-- Promoting the underlying homomorphism of an `OrderMonoidIso` via `isoOfBijective`
recovers the original isomorphism. -/
@[simp]
theorem isoOfBijective_toOrderSemigroupHom (e : α ≃*o β) :
    isoOfBijective (toOrderSemigroupHom e) (EquivLike.bijective e)
      (fun {a b} ↦ OrderIsoClass.map_le_map_iff e (a := a) (b := b)) = e := by
  ext a
  rfl

/-- An `OrderSemigroupHom` underlies an `OrderMonoidIso` (`α ≃*o β`) if and only if it is bijective
and both order-preserving and order-reflecting. -/
theorem exists_orderMonoidIso_toOrderSemigroupHom_eq_iff (f : OrderSemigroupHom α β) :
    (∃ e : α ≃*o β, toOrderSemigroupHom e = f) ↔
      Function.Bijective f ∧ ∀ {a b : α}, f a ≤ f b ↔ a ≤ b := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨EquivLike.bijective e, fun {a b} ↦ OrderIsoClass.map_le_map_iff e⟩
  · rintro ⟨hf, hord⟩
    exact ⟨isoOfBijective f hf hord, toOrderSemigroupHom_isoOfBijective f hf hord⟩

end IsoOfBijective

end Morphisms

end PaperLib.OrderedSemigroup
