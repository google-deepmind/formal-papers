module

public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Ring.Associator
public import TauCeti.Algebra.CayleyDickson.Basic
public import TauCeti.Algebra.Octonion.Basic

import TauCeti.Algebra.CayleyDickson.Quaternion
import TauCeti.Algebra.Ring.Associator

/-!
# Flexible Rings, Alternative Algebras, Moufang Identities, and Nuclei

Over arbitrary nonassociative rings without characteristic or unitality assumptions, flexibility
and the left and right alternative laws linearize to skew-symmetry of the associator, imply that
every alternative ring is flexible with a completely alternating associator, yield Bruck's
associator-multiplication formulas and the three Moufang identities via Teichmüller's four-term
cocycle identity, and carve out canonical associative subrings (and non-unital subalgebras) given
by the three nuclei and the commutative-associative center.

## Main declarations

- `IsFlexible`, `IsLeftAlternative`, `IsRightAlternative`, `IsAlternative`: magma-level typeclasses
  for the flexible law `(x * y) * x = x * (y * x)`, the left alternative law
  `(x * x) * y = x * (x * y)`, the right alternative law `(x * y) * y = x * (y * y)`, and their
  conjunction, with instances from `Semigroup`, `IsJordan`, `CommMagma`, `MulOpposite`,
  `TauCeti.Octonion R`, and `TauCeti.CayleyDickson ℍ[R]`.
- `associator_swap_outer`, `associator_swap_left`, `associator_swap_right`,
  `IsAlternative.toIsFlexible`, `associator_cycle_left`, `associator_cycle_right`: characteristic-
  free polarized associator identities and complete alternatingness on alternative rings.
- `associator_mul_middle_left`, `associator_mul_right_eq_mul_middle`,
  `associator_mul_middle_right`, `associator_mul_left_eq_mul_middle`, `moufang_left`,
  `moufang_right`, `associator_mul_right_self`, `associator_mul_left_self`, `moufang_middle`,
  `moufang_middle_right`: Bruck's associator formulas and the three Moufang identities over
  arbitrary non-unital alternative rings.
- `NonAssocRing.leftNucleus`, `NonAssocRing.middleNucleus`, `NonAssocRing.rightNucleus`,
  `NonAssocRing.nucleus`, `NonAssocRing.assocCenter` (and `*Subalgebra` counterparts): the three
  nuclei, total nucleus, and commutative-associative center as associative (respectively
  commutative associative) `NonUnitalSubring`s, coinciding when `A` is alternative.
- `TauCeti.Octonion.not_associative`, `NonAssocRing.NonAltRing`: separation witnesses over any
  nontrivial commutative ring showing that split octonions are alternative yet nonassociative,
  whereas the truncated product `(a₁, a₂) * (b₁, b₂) = (a₁ * b₂, 0)` on `R × R` is neither
  flexible nor left or right alternative.
-/

public section

open scoped Quaternion

/-! ### Flexible and alternative magmas -/

section Magma

/-- A magma `A` is *flexible* if `(x * y) * x = x * (y * x)` for all `x, y : A`. -/
class IsFlexible (A : Type*) [Mul A] : Prop where
  /-- In a flexible magma, the two parenthesizations of `x * y * x` agree. -/
  flexible : ∀ x y : A, x * y * x = x * (y * x)

/-- A magma `A` is *left alternative* if `(x * x) * y = x * (x * y)` for all `x, y : A`. -/
class IsLeftAlternative (A : Type*) [Mul A] : Prop where
  /-- In a left alternative magma, repeated left factors associate: `(x * x) * y = x * (x * y)`. -/
  left_alt : ∀ x y : A, x * x * y = x * (x * y)

/-- A magma `A` is *right alternative* if `(x * y) * y = x * (y * y)` for all `x, y : A`. -/
class IsRightAlternative (A : Type*) [Mul A] : Prop where
  /-- In a right alternative magma, repeated right factors associate:
  `(x * y) * y = x * (y * y)`. -/
  right_alt : ∀ x y : A, x * y * y = x * (y * y)

/-- A magma `A` is *alternative* if it is both left alternative and right alternative. -/
class IsAlternative (A : Type*) [Mul A] : Prop extends IsLeftAlternative A, IsRightAlternative A

/-- Characterization of flexibility of a magma by `(x * y) * x = x * (y * x)`. -/
theorem isFlexible_iff (A : Type*) [Mul A] : IsFlexible A ↔ ∀ x y : A, x * y * x = x * (y * x) :=
  ⟨fun h ↦ h.flexible, fun h ↦ ⟨h⟩⟩

/-- Characterization of left alternativity of a magma by `(x * x) * y = x * (x * y)`. -/
theorem isLeftAlternative_iff (A : Type*) [Mul A] :
    IsLeftAlternative A ↔ ∀ x y : A, x * x * y = x * (x * y) :=
  ⟨fun h ↦ h.left_alt, fun h ↦ ⟨h⟩⟩

/-- Characterization of right alternativity of a magma by `(x * y) * y = x * (y * y)`. -/
theorem isRightAlternative_iff (A : Type*) [Mul A] :
    IsRightAlternative A ↔ ∀ x y : A, x * y * y = x * (y * y) :=
  ⟨fun h ↦ h.right_alt, fun h ↦ ⟨h⟩⟩

/-- Characterization of alternativity as the conjunction of left and right alternativity. -/
theorem isAlternative_iff (A : Type*) [Mul A] :
    IsAlternative A ↔ IsLeftAlternative A ∧ IsRightAlternative A :=
  ⟨fun h ↦ ⟨h.toIsLeftAlternative, h.toIsRightAlternative⟩, fun ⟨hl, hr⟩ ↦ { hl, hr with }⟩

namespace Semigroup

/-- Every semigroup is alternative. -/
instance (priority := 100) toIsAlternative {A : Type*} [Semigroup A] :
    IsAlternative A where
  left_alt x y := mul_assoc x x y
  right_alt x y := mul_assoc x y y

/-- Every semigroup is flexible. -/
instance (priority := 100) toIsFlexible {A : Type*} [Semigroup A] :
    IsFlexible A where
  flexible x y := mul_assoc x y x

end Semigroup

namespace IsJordan

/-- Every (not necessarily commutative) Jordan magma is flexible. -/
instance (priority := 100) toIsFlexible {A : Type*} [Mul A] [IsJordan A] :
    IsFlexible A where
  flexible := IsJordan.lmul_comm_rmul

end IsJordan

namespace CommMagma

/-- Every commutative magma is flexible. -/
instance (priority := 100) toIsFlexible {A : Type*} [CommMagma A] :
    IsFlexible A where
  flexible x y := by rw [mul_comm (x * y) x, mul_comm y x]

end CommMagma

end Magma

section MulEquiv

variable {A B : Type*} [Mul A] [Mul B]

/-- Flexibility transfers across multiplicative equivalences. -/
theorem MulEquiv.isFlexible_iff (e : A ≃* B) : IsFlexible A ↔ IsFlexible B := by
  simp only [_root_.isFlexible_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ e.injective (by simp only [map_mul, h])⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  simp only [← map_mul, h]

/-- Left alternativity transfers across multiplicative equivalences. -/
theorem MulEquiv.isLeftAlternative_iff (e : A ≃* B) :
    IsLeftAlternative A ↔ IsLeftAlternative B := by
  simp only [_root_.isLeftAlternative_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ e.injective (by simp only [map_mul, h])⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  simp only [← map_mul, h]

/-- Right alternativity transfers across multiplicative equivalences. -/
theorem MulEquiv.isRightAlternative_iff (e : A ≃* B) :
    IsRightAlternative A ↔ IsRightAlternative B := by
  simp only [_root_.isRightAlternative_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ e.injective (by simp only [map_mul, h])⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  simp only [← map_mul, h]

/-- Alternativity transfers across multiplicative equivalences. -/
theorem MulEquiv.isAlternative_iff (e : A ≃* B) : IsAlternative A ↔ IsAlternative B := by
  rw [_root_.isAlternative_iff, _root_.isAlternative_iff, e.isLeftAlternative_iff,
    e.isRightAlternative_iff]

end MulEquiv

namespace MulOpposite

variable {A : Type*} [Mul A]

/-- The opposite magma of a flexible magma is flexible. -/
instance instIsFlexible [IsFlexible A] : IsFlexible Aᵐᵒᵖ where
  flexible x y := unop_injective (IsFlexible.flexible (unop x) (unop y)).symm

/-- The opposite magma of a right alternative magma is left alternative. -/
instance instIsLeftAlternative [IsRightAlternative A] : IsLeftAlternative Aᵐᵒᵖ where
  left_alt x y := unop_injective (IsRightAlternative.right_alt (unop y) (unop x)).symm

/-- The opposite magma of a left alternative magma is right alternative. -/
instance instIsRightAlternative [IsLeftAlternative A] : IsRightAlternative Aᵐᵒᵖ where
  right_alt x y := unop_injective (IsLeftAlternative.left_alt (unop y) (unop x)).symm

/-- The opposite magma of an alternative magma is alternative. -/
instance instIsAlternative [IsAlternative A] : IsAlternative Aᵐᵒᵖ where

/-- `Aᵐᵒᵖ` is flexible if and only if `A` is flexible. -/
@[simp] theorem isFlexible_iff : IsFlexible Aᵐᵒᵖ ↔ IsFlexible A :=
  ⟨fun h ↦ ⟨fun x y ↦ op_injective (h.flexible (op x) (op y)).symm⟩, fun _ ↦ inferInstance⟩

/-- `Aᵐᵒᵖ` is left alternative if and only if `A` is right alternative. -/
@[simp] theorem isLeftAlternative_iff : IsLeftAlternative Aᵐᵒᵖ ↔ IsRightAlternative A :=
  ⟨fun h ↦ ⟨fun x y ↦ op_injective (h.left_alt (op y) (op x)).symm⟩, fun _ ↦ inferInstance⟩

/-- `Aᵐᵒᵖ` is right alternative if and only if `A` is left alternative. -/
@[simp] theorem isRightAlternative_iff : IsRightAlternative Aᵐᵒᵖ ↔ IsLeftAlternative A :=
  ⟨fun h ↦ ⟨fun x y ↦ op_injective (h.right_alt (op y) (op x)).symm⟩, fun _ ↦ inferInstance⟩

/-- `Aᵐᵒᵖ` is alternative if and only if `A` is alternative. -/
@[simp]
theorem isAlternative_iff : IsAlternative Aᵐᵒᵖ ↔ IsAlternative A := by
  rw [_root_.isAlternative_iff, _root_.isAlternative_iff, isLeftAlternative_iff,
    isRightAlternative_iff, and_comm]

end MulOpposite

section OctonionInstances

variable {R : Type*} [CommRing R]

/-- Zorn's split octonion algebra `TauCeti.Octonion R` over any commutative ring `R` is
alternative. -/
instance instIsAlternativeOctonion : IsAlternative (TauCeti.Octonion R) where
  left_alt := TauCeti.Octonion.left_alternative
  right_alt := TauCeti.Octonion.right_alternative

/-- The Cayley–Dickson double `TauCeti.CayleyDickson ℍ[R]` of the quaternions over any
commutative ring `R` is alternative. -/
instance instIsAlternativeCayleyDicksonQuaternion :
    IsAlternative (TauCeti.CayleyDickson ℍ[R]) where
  left_alt := TauCeti.CayleyDickson.left_alternative
  right_alt := TauCeti.CayleyDickson.right_alternative

end OctonionInstances

/-! ### Polarized associator identities and complete alternatingness -/

section PolarizedAssociator

variable {A : Type*} [NonUnitalNonAssocRing A]

private lemma associator_neg_left (x y z : A) :
    associator (-x) y z = -associator x y z := by
  simp only [associator_apply, neg_mul]
  abel

private lemma associator_neg_middle (x y z : A) :
    associator x (-y) z = -associator x y z := by
  simp only [associator_apply, neg_mul, mul_neg]
  abel

private lemma associator_neg_right (x y z : A) :
    associator x y (-z) = -associator x y z := by
  simp only [associator_apply, mul_neg]
  abel

/-- A nonassociative ring `A` is flexible if and only if `[x, y, x] = 0` for all `x, y : A`. -/
theorem isFlexible_iff_associator_eq_zero :
    IsFlexible A ↔ ∀ x y : A, associator x y x = 0 := by
  simp only [isFlexible_iff, associator_apply, sub_eq_zero]

/-- A nonassociative ring `A` is left alternative if and only if `[x, x, y] = 0` for all
`x, y : A`. -/
theorem isLeftAlternative_iff_associator_eq_zero :
    IsLeftAlternative A ↔ ∀ x y : A, associator x x y = 0 := by
  simp only [isLeftAlternative_iff, associator_apply, sub_eq_zero]

/-- A nonassociative ring `A` is right alternative if and only if `[x, y, y] = 0` for all
`x, y : A`. -/
theorem isRightAlternative_iff_associator_eq_zero :
    IsRightAlternative A ↔ ∀ x y : A, associator x y y = 0 := by
  simp only [isRightAlternative_iff, associator_apply, sub_eq_zero]

/-- A nonassociative ring `A` is alternative if and only if `[x, x, y] = 0` and `[x, y, y] = 0`
for all `x, y : A`. -/
theorem isAlternative_iff_associator_eq_zero :
    IsAlternative A ↔
      (∀ x y : A, associator x x y = 0) ∧ (∀ x y : A, associator x y y = 0) := by
  rw [isAlternative_iff, isLeftAlternative_iff_associator_eq_zero,
    isRightAlternative_iff_associator_eq_zero]

/-- In a flexible ring, the associator vanishes when its first and third arguments coincide. -/
@[simp, grind =]
theorem associator_self_outer [IsFlexible A] (x y : A) : associator x y x = 0 := by
  rw [associator_apply, IsFlexible.flexible, sub_self]

/-- In a left alternative ring, the associator vanishes when its first two arguments coincide. -/
@[simp, grind =]
theorem associator_self_left [IsLeftAlternative A] (x y : A) : associator x x y = 0 := by
  rw [associator_apply, IsLeftAlternative.left_alt, sub_self]

/-- In a right alternative ring, the associator vanishes when its last two arguments coincide. -/
@[simp, grind =]
theorem associator_self_right [IsRightAlternative A] (x y : A) : associator x y y = 0 := by
  rw [associator_apply, IsRightAlternative.right_alt, sub_self]

/-- Polarized flexible law: `[x, y, z] + [z, y, x] = 0` in any flexible ring (without
characteristic assumptions). -/
theorem associator_add_swap_outer [IsFlexible A] (x y z : A) :
    associator x y z + associator z y x = 0 := by
  have h := associator_self_outer (x + z) y
  rw [TauCeti.associator_add_left, TauCeti.associator_add_right, TauCeti.associator_add_right,
    associator_self_outer, associator_self_outer, zero_add, add_zero] at h
  exact h

/-- In a flexible ring, swapping the outer arguments of the associator negates it:
`[z, y, x] = -[x, y, z]`. -/
theorem associator_swap_outer [IsFlexible A] (x y z : A) :
    associator z y x = -associator x y z :=
  eq_neg_of_add_eq_zero_left (associator_add_swap_outer z y x)

/-- Polarized left alternative law: `[x, y, z] + [y, x, z] = 0` in any left alternative ring
(without characteristic assumptions). -/
theorem associator_add_swap_left [IsLeftAlternative A] (x y z : A) :
    associator x y z + associator y x z = 0 := by
  have h := associator_self_left (x + y) z
  rw [TauCeti.associator_add_left, TauCeti.associator_add_middle, TauCeti.associator_add_middle,
    associator_self_left, associator_self_left, zero_add, add_zero] at h
  exact h

/-- In a left alternative ring, swapping the first two arguments of the associator negates it:
`[y, x, z] = -[x, y, z]`. -/
theorem associator_swap_left [IsLeftAlternative A] (x y z : A) :
    associator y x z = -associator x y z :=
  eq_neg_of_add_eq_zero_left (associator_add_swap_left y x z)

/-- Polarized right alternative law: `[x, y, z] + [x, z, y] = 0` in any right alternative ring
(without characteristic assumptions). -/
theorem associator_add_swap_right [IsRightAlternative A] (x y z : A) :
    associator x y z + associator x z y = 0 := by
  have h := associator_self_right x (y + z)
  rw [TauCeti.associator_add_middle, TauCeti.associator_add_right, TauCeti.associator_add_right,
    associator_self_right, associator_self_right, zero_add, add_zero] at h
  exact h

/-- In a right alternative ring, swapping the last two arguments of the associator negates it:
`[x, z, y] = -[x, y, z]`. -/
theorem associator_swap_right [IsRightAlternative A] (x y z : A) :
    associator x z y = -associator x y z :=
  eq_neg_of_add_eq_zero_left (associator_add_swap_right x z y)

namespace IsAlternative

/-- Every alternative ring (of arbitrary characteristic, not necessarily unital) is flexible. -/
instance (priority := 100) toIsFlexible [IsAlternative A] : IsFlexible A where
  flexible x y := sub_eq_zero.mp <| by
    rw [← associator_apply, associator_swap_right, associator_self_left, neg_zero]

end IsAlternative

/-- Cyclic invariance of the associator in an alternative ring: `[y, z, x] = [x, y, z]`. -/
theorem associator_cycle_left [IsAlternative A] (x y z : A) :
    associator y z x = associator x y z := by
  rw [associator_swap_right y x z, associator_swap_left x y z, neg_neg]

/-- Cyclic invariance of the associator in an alternative ring: `[z, x, y] = [x, y, z]`. -/
theorem associator_cycle_right [IsAlternative A] (x y z : A) :
    associator z x y = associator x y z :=
  (associator_cycle_left z x y).symm

end PolarizedAssociator

/-! ### Bruck associator formulas and the three Moufang identities -/

section MoufangBruck

variable {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]

/-- Bruck's left middle-product associator identity in an alternative ring:
`[x, x * y, z] = [x * x, y, z] - x * [x, y, z]`. -/
theorem associator_mul_middle_left (x y z : A) :
    associator x (x * y) z = associator (x * x) y z - x * associator x y z := by
  have h := associator_cocycle x x y z
  rw [associator_self_left, associator_self_left, sub_zero, zero_mul, add_zero] at h
  rw [← add_zero (associator (x * x) y z - x * associator x y z), ← h]
  abel

/-- In an alternative ring, `[x, y, x * z] = [x, x * y, z]`. -/
theorem associator_mul_right_eq_mul_middle (x y z : A) :
    associator x y (x * z) = associator x (x * y) z := by
  rw [associator_swap_right x (x * z) y, associator_mul_middle_left x z y,
    associator_swap_right (x * x) y z, associator_swap_right x y z, mul_neg,
    associator_mul_middle_left x y z]
  abel

/-- Bruck's right middle-product associator identity in an alternative ring:
`[y, z * x, x] = [y, z, x * x] - [y, z, x] * x`. -/
theorem associator_mul_middle_right (x y z : A) :
    associator y (z * x) x = associator y z (x * x) - associator y z x * x := by
  have h := associator_cocycle y z x x
  rw [associator_self_right, associator_self_right, mul_zero, zero_sub, neg_zero, zero_add] at h
  rw [← add_zero (associator y z (x * x) - associator y z x * x), ← h]
  abel

/-- In an alternative ring, `[y * x, z, x] = [y, z * x, x]`. -/
theorem associator_mul_left_eq_mul_middle (x y z : A) :
    associator (y * x) z x = associator y (z * x) x := by
  rw [associator_swap_left z (y * x) x, associator_mul_middle_right x z y,
    associator_swap_left y z (x * x), associator_swap_left y z x, neg_mul,
    associator_mul_middle_right x y z]
  abel

/-- **Left Moufang identity** in any non-unital alternative ring:
`((x * y) * x) * z = x * (y * (x * z))`. -/
theorem moufang_left (x y z : A) : x * y * x * z = x * (y * (x * z)) := by
  have h : associator (x * y) x z + associator x y (x * z) = 0 := by
    rw [associator_swap_left x (x * y) z, associator_mul_right_eq_mul_middle x y z, neg_add_cancel]
  simp only [associator_apply] at h
  rw [← add_zero (x * (y * (x * z))), ← h]
  abel

/-- **Right Moufang identity** in any non-unital alternative ring:
`y * (x * (z * x)) = ((y * x) * z) * x`. -/
theorem moufang_right (x y z : A) : y * (x * (z * x)) = y * x * z * x := by
  have h : associator y x (z * x) + associator (y * x) z x = 0 := by
    rw [associator_swap_right y (z * x) x, associator_mul_left_eq_mul_middle x y z, neg_add_cancel]
  simp only [associator_apply] at h
  rw [← sub_zero (y * x * z * x), ← h]
  abel

/-- **Bruck's outer-factor associator identity** on the right in an alternative ring:
`[x, y, z * x] = x * [x, y, z]`. -/
theorem associator_mul_right_self (x y z : A) :
    associator x y (z * x) = x * associator x y z := by
  have hpol := sub_eq_zero.mpr (moufang_right (x + y) x z)
  simp only [mul_add, add_mul] at hpol
  rw [moufang_right x x z, moufang_right y x z, ← IsLeftAlternative.left_alt x (z * y)] at hpol
  have hxyzx : x * (y * (z * x)) = x * y * z * x - associator (x * x) y z := by
    rw [sub_eq_add_neg, ← associator_swap_right (x * x) y z, associator_apply,
      ← add_zero (x * y * z * x + (x * x * z * y - x * x * (z * y))), ← hpol]
    abel
  calc
    associator x y (z * x) = (x * y) * (z * x) - x * (y * (z * x)) := associator_apply x y (z * x)
    _ = -associator (x * y) z x + associator (x * x) y z := by
      rw [hxyzx, associator_apply (x * y) z x]
      abel
    _ = -associator x (x * y) z + associator (x * x) y z := by
      rw [associator_cycle_left x (x * y) z]
    _ = x * associator x y z := by
      rw [associator_mul_middle_left x y z]
      abel

/-- **Bruck's outer-factor associator identity** on the left in an alternative ring:
`[x * y, z, x] = [x, y, z] * x`. -/
theorem associator_mul_left_self (x y z : A) :
    associator (x * y) z x = associator x y z * x := by
  have h := associator_mul_right_self (MulOpposite.op x) (MulOpposite.op z) (MulOpposite.op y)
  simp only [← MulOpposite.op_mul, associator_op, MulOpposite.unop_op, mul_neg,
    associator_cycle_left x y z] at h
  exact MulOpposite.op_injective (neg_inj.mp h)

/-- **Middle Moufang identity** (right-associated form) in any non-unital alternative ring:
`(x * y) * (z * x) = x * ((y * z) * x)`. -/
theorem moufang_middle_right (x y z : A) : (x * y) * (z * x) = x * (y * z * x) := by
  have h := associator_mul_right_self x y z
  rw [← associator_cycle_left x y z, associator_apply, associator_apply, mul_sub] at h
  exact sub_left_inj.mp h

/-- **Middle Moufang identity** (left-associated form) in any non-unital alternative ring:
`(x * y) * (z * x) = (x * (y * z)) * x`. -/
theorem moufang_middle (x y z : A) : (x * y) * (z * x) = x * (y * z) * x := by
  rw [moufang_middle_right, IsFlexible.flexible x (y * z)]

end MoufangBruck

/-! ### Nuclei and the commutative-associative center -/

namespace NonAssocRing

section NonUnitalNonAssocRing

variable (A : Type*) [NonUnitalNonAssocRing A]

/-- The *left nucleus* `N_ℓ(A)` of a nonassociative ring `A`, consisting of all `a : A` such that
`[a, x, y] = 0` for all `x, y : A`. -/
def leftNucleus : NonUnitalSubring A where
  carrier := {a : A | ∀ x y : A, associator a x y = 0}
  mul_mem' {a b} ha hb x y := by
    simpa only [hb x y, ha (b * x) y, ha b (x * y), ha b x, mul_zero, zero_mul,
      zero_sub, add_zero, sub_zero, neg_eq_zero] using associator_cocycle a b x y
  zero_mem' x y := TauCeti.associator_zero_left x y
  add_mem' {a b} ha hb x y := by rw [TauCeti.associator_add_left, ha x y, hb x y, add_zero]
  neg_mem' {a} ha x y := by rw [associator_neg_left, ha x y, neg_zero]

/-- The *middle nucleus* `N_m(A)` of a nonassociative ring `A`, consisting of all `a : A` such
that `[x, a, y] = 0` for all `x, y : A`. -/
def middleNucleus : NonUnitalSubring A where
  carrier := {a : A | ∀ x y : A, associator x a y = 0}
  mul_mem' {a b} ha hb x y := by
    simpa only [hb a y, hb (x * a) y, ha x (b * y), ha x b, mul_zero, zero_mul,
      sub_zero, zero_add, add_zero] using associator_cocycle x a b y
  zero_mem' x y := TauCeti.associator_zero_middle x y
  add_mem' {a b} ha hb x y := by rw [TauCeti.associator_add_middle, ha x y, hb x y, add_zero]
  neg_mem' {a} ha x y := by rw [associator_neg_middle, ha x y, neg_zero]

/-- The *right nucleus* `N_r(A)` of a nonassociative ring `A`, consisting of all `a : A` such that
`[x, y, a] = 0` for all `x, y : A`. -/
def rightNucleus : NonUnitalSubring A where
  carrier := {a : A | ∀ x y : A, associator x y a = 0}
  mul_mem' {a b} ha hb x y := by
    simpa only [hb y a, hb (x * y) a, hb x (y * a), ha x y, mul_zero, zero_mul,
      sub_zero, add_zero, zero_sub, neg_eq_zero] using associator_cocycle x y a b
  zero_mem' x y := TauCeti.associator_zero_right x y
  add_mem' {a b} ha hb x y := by rw [TauCeti.associator_add_right, ha x y, hb x y, add_zero]
  neg_mem' {a} ha x y := by rw [associator_neg_right, ha x y, neg_zero]

/-- The *nucleus* `N(A) = N_ℓ(A) ⊓ N_m(A) ⊓ N_r(A)` of a nonassociative ring `A`. -/
def nucleus : NonUnitalSubring A := leftNucleus A ⊓ middleNucleus A ⊓ rightNucleus A

/-- The *commutative-associative center* `Z(A)` of a nonassociative ring `A`, consisting of all
nuclear elements `c ∈ N(A)` that commute with every element of `A`. -/
def assocCenter : NonUnitalSubring A where
  carrier := {c : A | c ∈ nucleus A ∧ ∀ x : A, c * x = x * c}
  mul_mem' {c d} hc hd := by
    refine ⟨mul_mem hc.1 hd.1, fun x ↦ ?_⟩
    have hc_left : ∀ u v : A, c * u * v = c * (u * v) := fun u v ↦ sub_eq_zero.mp (hc.1.1.1 u v)
    have hc_mid : ∀ u v : A, u * c * v = u * (c * v) := fun u v ↦ sub_eq_zero.mp (hc.1.1.2 u v)
    rw [hc_left d x, hd.2 x, ← hc_left x d, hc.2 x, hc_mid x d]
  zero_mem' := ⟨zero_mem _, fun x ↦ by rw [zero_mul, mul_zero]⟩
  add_mem' {c d} hc hd := ⟨add_mem hc.1 hd.1, fun x ↦ by rw [add_mul, mul_add, hc.2 x, hd.2 x]⟩
  neg_mem' {c} hc := ⟨neg_mem hc.1, fun x ↦ by rw [neg_mul, mul_neg, hc.2 x]⟩

variable {A}

/-- Carrier set definition of `NonAssocRing.leftNucleus`. -/
theorem leftNucleus_def : (leftNucleus A : Set A) = {a : A | ∀ x y : A, associator a x y = 0} :=
  (rfl)

/-- Carrier set definition of `NonAssocRing.middleNucleus`. -/
theorem middleNucleus_def :
    (middleNucleus A : Set A) = {a : A | ∀ x y : A, associator x a y = 0} := (rfl)

/-- Carrier set definition of `NonAssocRing.rightNucleus`. -/
theorem rightNucleus_def :
    (rightNucleus A : Set A) = {a : A | ∀ x y : A, associator x y a = 0} := (rfl)

/-- Intersection definition of `NonAssocRing.nucleus`. -/
theorem nucleus_def : nucleus A = leftNucleus A ⊓ middleNucleus A ⊓ rightNucleus A := (rfl)

/-- Carrier set definition of `NonAssocRing.assocCenter`. -/
theorem assocCenter_def :
    (assocCenter A : Set A) = {c : A | c ∈ nucleus A ∧ ∀ x : A, c * x = x * c} := (rfl)

/-- Membership characterization for `NonAssocRing.leftNucleus`. -/
@[simp, grind =]
theorem mem_leftNucleus_iff {a : A} : a ∈ leftNucleus A ↔ ∀ x y : A, associator a x y = 0 := Iff.rfl

/-- Membership in `leftNucleus A` expressed directly as left associativity
`(a * x) * y = a * (x * y)`. -/
theorem mem_leftNucleus_iff_mul_assoc {a : A} :
    a ∈ leftNucleus A ↔ ∀ x y : A, a * x * y = a * (x * y) := by
  simp only [mem_leftNucleus_iff, associator_apply, sub_eq_zero]

/-- Membership characterization for `NonAssocRing.middleNucleus`. -/
@[simp, grind =]
theorem mem_middleNucleus_iff {a : A} : a ∈ middleNucleus A ↔ ∀ x y : A, associator x a y = 0 :=
  Iff.rfl

/-- Membership in `middleNucleus A` expressed directly as middle associativity
`(x * a) * y = x * (a * y)`. -/
theorem mem_middleNucleus_iff_mul_assoc {a : A} :
    a ∈ middleNucleus A ↔ ∀ x y : A, x * a * y = x * (a * y) := by
  simp only [mem_middleNucleus_iff, associator_apply, sub_eq_zero]

/-- Membership characterization for `NonAssocRing.rightNucleus`. -/
@[simp, grind =]
theorem mem_rightNucleus_iff {a : A} : a ∈ rightNucleus A ↔ ∀ x y : A, associator x y a = 0 :=
  Iff.rfl

/-- Membership in `rightNucleus A` expressed directly as right associativity
`(x * y) * a = x * (y * a)`. -/
theorem mem_rightNucleus_iff_mul_assoc {a : A} :
    a ∈ rightNucleus A ↔ ∀ x y : A, x * y * a = x * (y * a) := by
  simp only [mem_rightNucleus_iff, associator_apply, sub_eq_zero]

/-- Membership characterization for `NonAssocRing.nucleus`. -/
@[simp, grind =]
theorem mem_nucleus_iff {a : A} :
    a ∈ nucleus A ↔ a ∈ leftNucleus A ∧ a ∈ middleNucleus A ∧ a ∈ rightNucleus A :=
  and_assoc

/-- Membership characterization for `NonAssocRing.assocCenter`. -/
@[simp, grind =]
theorem mem_assocCenter_iff {c : A} : c ∈ assocCenter A ↔ c ∈ nucleus A ∧ ∀ x : A, c * x = x * c :=
  Iff.rfl

/-- The nucleus is contained in the left nucleus. -/
theorem nucleus_le_leftNucleus : nucleus A ≤ leftNucleus A := inf_le_left.trans inf_le_left

/-- The nucleus is contained in the middle nucleus. -/
theorem nucleus_le_middleNucleus : nucleus A ≤ middleNucleus A := inf_le_left.trans inf_le_right

/-- The nucleus is contained in the right nucleus. -/
theorem nucleus_le_rightNucleus : nucleus A ≤ rightNucleus A := inf_le_right

/-- The commutative-associative center is contained in the nucleus. -/
theorem assocCenter_le_nucleus : assocCenter A ≤ nucleus A :=
  fun _ hc ↦ (mem_assocCenter_iff.mp hc).1

variable (A) in
/-- The commutative-associative center `assocCenter A` coincides with Mathlib's magma-central
`NonUnitalSubring.center A`. -/
theorem assocCenter_eq_center : assocCenter A = NonUnitalSubring.center A := by
  ext c
  rw [mem_assocCenter_iff, mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc,
    mem_middleNucleus_iff_mul_assoc, mem_rightNucleus_iff_mul_assoc,
    ← SetLike.mem_coe, NonUnitalSubring.coe_center, Set.mem_center_iff]
  refine ⟨fun ⟨⟨hl, _, hr⟩, hc⟩ ↦ ⟨fun x ↦ hc x, fun x y ↦ (hl x y).symm, hr⟩, fun h ↦ ?_⟩
  exact ⟨⟨fun x y ↦ (h.left_assoc x y).symm, h.mid_assoc, h.right_assoc⟩, fun x ↦ h.comm x⟩

/-- The left nucleus of a nonassociative ring is an associative non-unital ring. -/
instance instNonUnitalRingLeftNucleus : NonUnitalRing (leftNucleus A) where
  __ := (inferInstance : NonUnitalNonAssocRing (leftNucleus A))
  mul_assoc a b c := Subtype.ext <| sub_eq_zero.mp (mem_leftNucleus_iff.mp a.property b.val c.val)

/-- The middle nucleus of a nonassociative ring is an associative non-unital ring. -/
instance instNonUnitalRingMiddleNucleus : NonUnitalRing (middleNucleus A) where
  __ := (inferInstance : NonUnitalNonAssocRing (middleNucleus A))
  mul_assoc a b c := Subtype.ext <| sub_eq_zero.mp (mem_middleNucleus_iff.mp b.property a.val c.val)

/-- The right nucleus of a nonassociative ring is an associative non-unital ring. -/
instance instNonUnitalRingRightNucleus : NonUnitalRing (rightNucleus A) where
  __ := (inferInstance : NonUnitalNonAssocRing (rightNucleus A))
  mul_assoc a b c := Subtype.ext <| sub_eq_zero.mp (mem_rightNucleus_iff.mp c.property a.val b.val)

/-- The total nucleus of a nonassociative ring is an associative non-unital ring. -/
instance instNonUnitalRingNucleus : NonUnitalRing (nucleus A) where
  __ := (inferInstance : NonUnitalNonAssocRing (nucleus A))
  mul_assoc a b c :=
    Subtype.ext <|
      sub_eq_zero.mp (mem_leftNucleus_iff.mp (mem_nucleus_iff.mp a.property).1 b.val c.val)

/-- The commutative-associative center of a nonassociative ring is a commutative associative
non-unital ring. -/
instance instNonUnitalCommRingAssocCenter : NonUnitalCommRing (assocCenter A) where
  __ := (inferInstance : NonUnitalNonAssocRing (assocCenter A))
  mul_assoc a b c := Subtype.ext <| sub_eq_zero.mp
    (mem_leftNucleus_iff.mp (mem_nucleus_iff.mp
      (mem_assocCenter_iff.mp a.property).1).1 b.val c.val)
  mul_comm a b := Subtype.ext ((mem_assocCenter_iff.mp a.property).2 b.val)

end NonUnitalNonAssocRing

section NonAssocRing

variable {A : Type*} [NonAssocRing A]

/-- In a unital nonassociative ring, `1` belongs to the left nucleus. -/
theorem one_mem_leftNucleus : (1 : A) ∈ leftNucleus A :=
  mem_leftNucleus_iff.mpr fun x y ↦ TauCeti.associator_one_left x y

/-- In a unital nonassociative ring, `1` belongs to the middle nucleus. -/
theorem one_mem_middleNucleus : (1 : A) ∈ middleNucleus A :=
  mem_middleNucleus_iff.mpr fun x y ↦ TauCeti.associator_one_middle x y

/-- In a unital nonassociative ring, `1` belongs to the right nucleus. -/
theorem one_mem_rightNucleus : (1 : A) ∈ rightNucleus A :=
  mem_rightNucleus_iff.mpr fun x y ↦ TauCeti.associator_one_right x y

/-- In a unital nonassociative ring, `1` belongs to the total nucleus. -/
theorem one_mem_nucleus : (1 : A) ∈ nucleus A :=
  mem_nucleus_iff.mpr ⟨one_mem_leftNucleus, one_mem_middleNucleus, one_mem_rightNucleus⟩

/-- In a unital nonassociative ring, `1` belongs to the commutative-associative center. -/
theorem one_mem_assocCenter : (1 : A) ∈ assocCenter A :=
  mem_assocCenter_iff.mpr ⟨one_mem_nucleus, fun x ↦ by rw [one_mul, mul_one]⟩

end NonAssocRing

section Subalgebra

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Scalar multiples preserve the left nucleus under `[IsScalarTower R A A]`. -/
theorem smul_mem_leftNucleus [IsScalarTower R A A] (r : R) {a : A} (ha : a ∈ leftNucleus A) :
    r • a ∈ leftNucleus A :=
  mem_leftNucleus_iff.mpr fun x y ↦ by
    rw [TauCeti.associator_smul_left, mem_leftNucleus_iff.mp ha x y, smul_zero]

/-- Scalar multiples preserve the middle nucleus under `[IsScalarTower R A A]` and
`[SMulCommClass R A A]`. -/
theorem smul_mem_middleNucleus [IsScalarTower R A A] [SMulCommClass R A A] (r : R) {a : A}
    (ha : a ∈ middleNucleus A) : r • a ∈ middleNucleus A :=
  mem_middleNucleus_iff.mpr fun x y ↦ by
    rw [TauCeti.associator_smul_middle, mem_middleNucleus_iff.mp ha x y, smul_zero]

/-- Scalar multiples preserve the right nucleus under `[SMulCommClass R A A]`. -/
theorem smul_mem_rightNucleus [SMulCommClass R A A] (r : R) {a : A} (ha : a ∈ rightNucleus A) :
    r • a ∈ rightNucleus A :=
  mem_rightNucleus_iff.mpr fun x y ↦ by
    rw [TauCeti.associator_smul_right, mem_rightNucleus_iff.mp ha x y, smul_zero]

/-- Scalar multiples preserve the nucleus under `[IsScalarTower R A A]` and
`[SMulCommClass R A A]`. -/
theorem smul_mem_nucleus [IsScalarTower R A A] [SMulCommClass R A A] (r : R) {a : A}
    (ha : a ∈ nucleus A) : r • a ∈ nucleus A := by
  rw [mem_nucleus_iff] at ha ⊢
  exact ⟨smul_mem_leftNucleus r ha.1, smul_mem_middleNucleus r ha.2.1,
    smul_mem_rightNucleus r ha.2.2⟩

/-- Scalar multiples preserve the commutative-associative center under `[IsScalarTower R A A]` and
`[SMulCommClass R A A]`. -/
theorem smul_mem_assocCenter [IsScalarTower R A A] [SMulCommClass R A A] (r : R) {c : A}
    (hc : c ∈ assocCenter A) : r • c ∈ assocCenter A := by
  rw [mem_assocCenter_iff] at hc ⊢
  refine ⟨smul_mem_nucleus r hc.1, fun x ↦ ?_⟩
  rw [smul_mul_assoc, hc.2 x, mul_smul_comm]

variable (R A)

/-- The left nucleus of a nonassociative `R`-algebra as an associative `NonUnitalSubalgebra R A`. -/
def leftNucleusSubalgebra [IsScalarTower R A A] : NonUnitalSubalgebra R A where
  __ := (leftNucleus A).toNonUnitalSubsemiring
  smul_mem' r _ ha := smul_mem_leftNucleus r ha

/-- The middle nucleus of a nonassociative `R`-algebra as an associative
`NonUnitalSubalgebra R A`. -/
def middleNucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    NonUnitalSubalgebra R A where
  __ := (middleNucleus A).toNonUnitalSubsemiring
  smul_mem' r _ ha := smul_mem_middleNucleus r ha

/-- The right nucleus of a nonassociative `R`-algebra as an associative
`NonUnitalSubalgebra R A`. -/
def rightNucleusSubalgebra [SMulCommClass R A A] : NonUnitalSubalgebra R A where
  __ := (rightNucleus A).toNonUnitalSubsemiring
  smul_mem' r _ ha := smul_mem_rightNucleus r ha

/-- The total nucleus of a nonassociative `R`-algebra as an associative
`NonUnitalSubalgebra R A`. -/
def nucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    NonUnitalSubalgebra R A where
  __ := (nucleus A).toNonUnitalSubsemiring
  smul_mem' r _ ha := smul_mem_nucleus r ha

/-- The commutative-associative center of a nonassociative `R`-algebra as a commutative
associative `NonUnitalSubalgebra R A`. -/
def assocCenterSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    NonUnitalSubalgebra R A where
  __ := (assocCenter A).toNonUnitalSubsemiring
  smul_mem' r _ hc := smul_mem_assocCenter r hc

variable {R A}

/-- The underlying non-unital subring of `leftNucleusSubalgebra R A` is `leftNucleus A`. -/
@[simp]
theorem toNonUnitalSubring_leftNucleusSubalgebra [IsScalarTower R A A] :
    (leftNucleusSubalgebra R A).toNonUnitalSubring = leftNucleus A := (rfl)

/-- The underlying non-unital subring of `middleNucleusSubalgebra R A` is `middleNucleus A`. -/
@[simp]
theorem toNonUnitalSubring_middleNucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    (middleNucleusSubalgebra R A).toNonUnitalSubring = middleNucleus A := (rfl)

/-- The underlying non-unital subring of `rightNucleusSubalgebra R A` is `rightNucleus A`. -/
@[simp]
theorem toNonUnitalSubring_rightNucleusSubalgebra [SMulCommClass R A A] :
    (rightNucleusSubalgebra R A).toNonUnitalSubring = rightNucleus A := (rfl)

/-- The underlying non-unital subring of `nucleusSubalgebra R A` is `nucleus A`. -/
@[simp]
theorem toNonUnitalSubring_nucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    (nucleusSubalgebra R A).toNonUnitalSubring = nucleus A := (rfl)

/-- The underlying non-unital subring of `assocCenterSubalgebra R A` is `assocCenter A`. -/
@[simp]
theorem toNonUnitalSubring_assocCenterSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    (assocCenterSubalgebra R A).toNonUnitalSubring = assocCenter A := (rfl)

/-- Membership in `leftNucleusSubalgebra R A` coincides with membership in `leftNucleus A`. -/
@[simp, grind =]
theorem mem_leftNucleusSubalgebra_iff [IsScalarTower R A A] {a : A} :
    a ∈ leftNucleusSubalgebra R A ↔ a ∈ leftNucleus A := Iff.rfl

/-- Membership in `middleNucleusSubalgebra R A` coincides with membership in `middleNucleus A`. -/
@[simp, grind =]
theorem mem_middleNucleusSubalgebra_iff [IsScalarTower R A A] [SMulCommClass R A A] {a : A} :
    a ∈ middleNucleusSubalgebra R A ↔ a ∈ middleNucleus A := Iff.rfl

/-- Membership in `rightNucleusSubalgebra R A` coincides with membership in `rightNucleus A`. -/
@[simp, grind =]
theorem mem_rightNucleusSubalgebra_iff [SMulCommClass R A A] {a : A} :
    a ∈ rightNucleusSubalgebra R A ↔ a ∈ rightNucleus A := Iff.rfl

/-- Membership in `nucleusSubalgebra R A` coincides with membership in `nucleus A`. -/
@[simp, grind =]
theorem mem_nucleusSubalgebra_iff [IsScalarTower R A A] [SMulCommClass R A A] {a : A} :
    a ∈ nucleusSubalgebra R A ↔ a ∈ nucleus A := Iff.rfl

/-- Membership in `assocCenterSubalgebra R A` coincides with membership in `assocCenter A`. -/
@[simp, grind =]
theorem mem_assocCenterSubalgebra_iff [IsScalarTower R A A] [SMulCommClass R A A] {c : A} :
    c ∈ assocCenterSubalgebra R A ↔ c ∈ assocCenter A := Iff.rfl

/-- `leftNucleusSubalgebra R A` is an associative non-unital ring. -/
instance instNonUnitalRingLeftNucleusSubalgebra [IsScalarTower R A A] :
    NonUnitalRing (leftNucleusSubalgebra R A) where
  __ := (inferInstance : NonUnitalNonAssocRing (leftNucleusSubalgebra R A))
  mul_assoc a b c := Subtype.ext <|
    sub_eq_zero.mp (mem_leftNucleus_iff.mp
      (mem_leftNucleusSubalgebra_iff.mp a.property) b.val c.val)

/-- `middleNucleusSubalgebra R A` is an associative non-unital ring. -/
instance instNonUnitalRingMiddleNucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    NonUnitalRing (middleNucleusSubalgebra R A) where
  __ := (inferInstance : NonUnitalNonAssocRing (middleNucleusSubalgebra R A))
  mul_assoc a b c := Subtype.ext <|
    sub_eq_zero.mp (mem_middleNucleus_iff.mp
      (mem_middleNucleusSubalgebra_iff.mp b.property) a.val c.val)

/-- `rightNucleusSubalgebra R A` is an associative non-unital ring. -/
instance instNonUnitalRingRightNucleusSubalgebra [SMulCommClass R A A] :
    NonUnitalRing (rightNucleusSubalgebra R A) where
  __ := (inferInstance : NonUnitalNonAssocRing (rightNucleusSubalgebra R A))
  mul_assoc a b c := Subtype.ext <|
    sub_eq_zero.mp (mem_rightNucleus_iff.mp
      (mem_rightNucleusSubalgebra_iff.mp c.property) a.val b.val)

/-- `nucleusSubalgebra R A` is an associative non-unital ring. -/
instance instNonUnitalRingNucleusSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    NonUnitalRing (nucleusSubalgebra R A) where
  __ := (inferInstance : NonUnitalNonAssocRing (nucleusSubalgebra R A))
  mul_assoc a b c := Subtype.ext <| sub_eq_zero.mp
    (mem_leftNucleus_iff.mp (mem_nucleus_iff.mp
      (mem_nucleusSubalgebra_iff.mp a.property)).1 b.val c.val)

/-- `assocCenterSubalgebra R A` is a commutative associative non-unital ring. -/
instance instNonUnitalCommRingAssocCenterSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] :
    NonUnitalCommRing (assocCenterSubalgebra R A) where
  __ := (inferInstance : NonUnitalNonAssocRing (assocCenterSubalgebra R A))
  mul_assoc a b c := Subtype.ext <| sub_eq_zero.mp (mem_leftNucleus_iff.mp
    (mem_nucleus_iff.mp (mem_assocCenter_iff.mp (mem_assocCenterSubalgebra_iff.mp a.property)).1).1
    b.val c.val)
  mul_comm a b :=
    Subtype.ext ((mem_assocCenter_iff.mp (mem_assocCenterSubalgebra_iff.mp a.property)).2 b.val)

end Subalgebra

section AlternativeNuclei

variable (A : Type*) [NonUnitalNonAssocRing A] [IsAlternative A]

/-- In an alternative ring, the left nucleus equals the middle nucleus. -/
theorem leftNucleus_eq_middleNucleus : leftNucleus A = middleNucleus A := by
  ext a
  simp only [mem_leftNucleus_iff, mem_middleNucleus_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [associator_swap_left a x y, h x y, neg_zero]
  · rw [associator_swap_left x a y, h x y, neg_zero]

/-- In an alternative ring, the middle nucleus equals the right nucleus. -/
theorem middleNucleus_eq_rightNucleus : middleNucleus A = rightNucleus A := by
  ext a
  simp only [mem_middleNucleus_iff, mem_rightNucleus_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [associator_swap_right x a y, h x y, neg_zero]
  · rw [associator_swap_right x y a, h x y, neg_zero]

/-- In an alternative ring, the left nucleus equals the right nucleus. -/
theorem leftNucleus_eq_rightNucleus : leftNucleus A = rightNucleus A :=
  (leftNucleus_eq_middleNucleus A).trans (middleNucleus_eq_rightNucleus A)

/-- In an alternative ring, the left nucleus equals the total nucleus. -/
theorem leftNucleus_eq_nucleus : leftNucleus A = nucleus A := by
  rw [nucleus_def, ← leftNucleus_eq_middleNucleus A, ← leftNucleus_eq_rightNucleus A,
    inf_idem, inf_idem]

/-- In an alternative ring, the middle nucleus equals the total nucleus. -/
theorem middleNucleus_eq_nucleus : middleNucleus A = nucleus A :=
  (leftNucleus_eq_middleNucleus A).symm.trans (leftNucleus_eq_nucleus A)

/-- In an alternative ring, the right nucleus equals the total nucleus. -/
theorem rightNucleus_eq_nucleus : rightNucleus A = nucleus A :=
  (leftNucleus_eq_rightNucleus A).symm.trans (leftNucleus_eq_nucleus A)

end AlternativeNuclei

end NonAssocRing

/-! ### Non-vacuity and separation witnesses -/

/-- Over any nontrivial commutative ring `R`, Zorn's split octonion algebra `TauCeti.Octonion R`
is nonassociative (while alternative and flexible). -/
theorem TauCeti.Octonion.not_associative {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ Std.Associative (· * · : TauCeti.Octonion R → TauCeti.Octonion R → TauCeti.Octonion R) := by
  intro ⟨hassoc⟩
  let x : TauCeti.Octonion R := ⟨0, 0, ![1, 0, 0], 0⟩
  let y : TauCeti.Octonion R := ⟨0, 0, 0, ![1, 0, 0]⟩
  let z : TauCeti.Octonion R := ⟨0, 0, ![0, 1, 0], 0⟩
  have h := congrArg (fun w : TauCeti.Octonion R ↦ w.v 1) (hassoc x y z)
  simp only [x, y, z, TauCeti.Octonion.mul_v, TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b,
    TauCeti.Octonion.mul_w, mul_zero, Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons,
    Matrix.dotProduct_of_isEmpty, mul_one, add_zero, zero_add, one_smul, zero_smul, smul_zero,
    Pi.zero_apply, LinearMap.zero_apply, map_zero, sub_zero, Pi.sub_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h
  exact one_ne_zero h

namespace NonAssocRing

/-- Two-coordinate nonassociative ring `R × R` equipped with the truncated product
`⟨a₁, a₂⟩ * ⟨b₁, b₂⟩ = ⟨a₁ * b₂, 0⟩`, serving as a characteristic-free counterexample to
flexibility and left and right alternativity over any nontrivial unital ring. -/
@[ext]
structure NonAltRing (R : Type*) where
  /-- First coordinate of an element of `NonAltRing R`. -/
  fst : R
  /-- Second coordinate of an element of `NonAltRing R`. -/
  snd : R

namespace NonAltRing

section Additive

variable {S R : Type*}

/-- Zero element `⟨0, 0⟩` of `NonAltRing R`. -/
instance instZero [Zero R] : Zero (NonAltRing R) := ⟨⟨0, 0⟩⟩

/-- First coordinate of `0 : NonAltRing R` is `0`. -/
@[simp, grind =] theorem zero_fst [Zero R] : (0 : NonAltRing R).fst = (0 : R) := (rfl)

/-- Second coordinate of `0 : NonAltRing R` is `0`. -/
@[simp, grind =] theorem zero_snd [Zero R] : (0 : NonAltRing R).snd = (0 : R) := (rfl)

/-- Default inhabited witness `0` on `NonAltRing R`. -/
instance instInhabited [Zero R] : Inhabited (NonAltRing R) := ⟨0⟩

/-- Coordinatewise addition on `NonAltRing R`. -/
instance instAdd [Add R] : Add (NonAltRing R) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- First coordinate of a sum in `NonAltRing R`. -/
@[simp, grind =]
theorem add_fst [Add R] (x y : NonAltRing R) : (x + y).fst = x.fst + y.fst := (rfl)

/-- Second coordinate of a sum in `NonAltRing R`. -/
@[simp, grind =]
theorem add_snd [Add R] (x y : NonAltRing R) : (x + y).snd = x.snd + y.snd := (rfl)

/-- Coordinatewise negation on `NonAltRing R`. -/
instance instNeg [Neg R] : Neg (NonAltRing R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- First coordinate of a negation in `NonAltRing R`. -/
@[simp, grind =] theorem neg_fst [Neg R] (x : NonAltRing R) : (-x).fst = -x.fst := (rfl)

/-- Second coordinate of a negation in `NonAltRing R`. -/
@[simp, grind =] theorem neg_snd [Neg R] (x : NonAltRing R) : (-x).snd = -x.snd := (rfl)

/-- Coordinatewise subtraction on `NonAltRing R`. -/
instance instSub [Sub R] : Sub (NonAltRing R) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- First coordinate of a difference in `NonAltRing R`. -/
@[simp, grind =]
theorem sub_fst [Sub R] (x y : NonAltRing R) : (x - y).fst = x.fst - y.fst := (rfl)

/-- Second coordinate of a difference in `NonAltRing R`. -/
@[simp, grind =]
theorem sub_snd [Sub R] (x y : NonAltRing R) : (x - y).snd = x.snd - y.snd := (rfl)

/-- Coordinatewise scalar action on `NonAltRing R`. -/
instance instSMul [SMul S R] : SMul S (NonAltRing R) := ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩

/-- First coordinate of a scalar multiple in `NonAltRing R`. -/
@[simp, grind =]
theorem smul_fst [SMul S R] (s : S) (x : NonAltRing R) : (s • x).fst = s • x.fst := (rfl)

/-- Second coordinate of a scalar multiple in `NonAltRing R`. -/
@[simp, grind =]
theorem smul_snd [SMul S R] (s : S) (x : NonAltRing R) : (s • x).snd = s • x.snd := (rfl)

/-- Truncated multiplication `⟨a₁, a₂⟩ * ⟨b₁, b₂⟩ = ⟨a₁ * b₂, 0⟩` on `NonAltRing R`. -/
instance instMul [Zero R] [Mul R] : Mul (NonAltRing R) := ⟨fun x y ↦ ⟨x.fst * y.snd, 0⟩⟩

/-- First coordinate of a product in `NonAltRing R`. -/
@[simp, grind =]
theorem mul_fst [Zero R] [Mul R] (x y : NonAltRing R) : (x * y).fst = x.fst * y.snd := (rfl)

/-- Second coordinate of a product in `NonAltRing R` is `0`. -/
@[simp, grind =]
theorem mul_snd [Zero R] [Mul R] (x y : NonAltRing R) : (x * y).snd = 0 := (rfl)

/-- Coordinatewise `AddCommGroup` structure on `NonAltRing R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (NonAltRing R) :=
  Function.Injective.addCommGroup (fun x : NonAltRing R ↦ (x.fst, x.snd))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Coordinatewise `Module` structure on `NonAltRing R`. -/
instance instModule [Semiring S] [AddCommGroup R] [Module S R] : Module S (NonAltRing R) :=
  Function.Injective.module S
    ⟨⟨fun x : NonAltRing R ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) fun _ _ ↦ rfl

/-- `NonAltRing R` is a non-unital, nonassociative ring over any `NonUnitalNonAssocRing R`. -/
instance instNonUnitalNonAssocRing [NonUnitalNonAssocRing R] :
    NonUnitalNonAssocRing (NonAltRing R) where
  __ := (inferInstance : AddCommGroup (NonAltRing R))
  left_distrib x y z := by ext <;> simp [mul_add]
  right_distrib x y z := by ext <;> simp [add_mul]
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp

/-- Left scalar tower compatibility on `NonAltRing R`. -/
instance instIsScalarTower [CommRing R] : IsScalarTower R (NonAltRing R) (NonAltRing R) where
  smul_assoc r x y := by ext <;> simp [mul_assoc]

/-- Right scalar commutativity on `NonAltRing R`. -/
instance instSMulCommClass [CommRing R] : SMulCommClass R (NonAltRing R) (NonAltRing R) where
  smul_comm r x y := by ext <;> simp [mul_left_comm]

/-- Coordinate `R`-linear equivalence between `NonAltRing S` and `S × S`. -/
def linearEquivProd (R : Type*) [Semiring R] [AddCommGroup S] [Module R S] :
    NonAltRing S ≃ₗ[R] S × S where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `NonAltRing.linearEquivProd`. -/
@[simp, grind =]
theorem linearEquivProd_apply {R S : Type*} [Semiring R] [AddCommGroup S] [Module R S]
    (x : NonAltRing S) : linearEquivProd R x = (x.fst, x.snd) := (rfl)

/-- Inverse evaluation of `NonAltRing.linearEquivProd`. -/
@[simp, grind =]
theorem linearEquivProd_symm_apply {R S : Type*} [Semiring R] [AddCommGroup S] [Module R S]
    (p : S × S) : (linearEquivProd R).symm p = ⟨p.1, p.2⟩ := (rfl)

end Additive

section Separation

variable {R : Type*} [NonAssocRing R] [Nontrivial R]

/-- Over any nontrivial unital ring `R`, `NonAltRing R` is not flexible. -/
theorem not_isFlexible : ¬ IsFlexible (NonAltRing R) := by
  intro h
  have hxyx := congrArg fst (h.flexible ⟨1, 1⟩ ⟨0, 1⟩)
  simp only [mul_fst, mul_snd, mul_one, mul_zero] at hxyx
  exact one_ne_zero hxyx

/-- Over any nontrivial unital ring `R`, `NonAltRing R` is not left alternative. -/
theorem not_isLeftAlternative : ¬ IsLeftAlternative (NonAltRing R) := by
  intro h
  have hxxy := congrArg fst (h.left_alt ⟨1, 1⟩ ⟨0, 1⟩)
  simp only [mul_fst, mul_snd, mul_one, mul_zero] at hxxy
  exact one_ne_zero hxxy

/-- Over any nontrivial unital ring `R`, `NonAltRing R` is not right alternative. -/
theorem not_isRightAlternative : ¬ IsRightAlternative (NonAltRing R) := by
  intro h
  have hxyy := congrArg fst (h.right_alt ⟨1, 1⟩ ⟨0, 1⟩)
  simp only [mul_fst, mul_snd, mul_one, mul_zero] at hxyy
  exact one_ne_zero hxyy

/-- Over any nontrivial unital ring `R`, `NonAltRing R` is not alternative. -/
theorem not_isAlternative : ¬ IsAlternative (NonAltRing R) :=
  fun h ↦ not_isLeftAlternative h.toIsLeftAlternative

end Separation

end NonAltRing

end NonAssocRing

end
