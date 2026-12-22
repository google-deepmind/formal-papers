module

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.NonAssociative.Division

import Mathlib.Basic.Finite.Defs
import Mathlib.Tactic.Common

/-!
# Right Bol Magmas, Strongly Right Alternative Rings, and Two-Sided Unit Loops

Foundational theory of right Bol magmas (`((x * y) * z) * y = x * ((y * z) * y)`), strongly right
alternative rings, the equivalence `_root_.Loop.IsMoufang L ↔ _root_.Loop.IsRightBol L ∧
IsFlexible L`, left-associated magma powers `PaperLib.MulOneClass.magmaPow`, cancellation and
translation bijections in unital right Bol magmas, and promotion of multiplicatively closed subsets
of two-sided invertible elements `PaperLib.NonAssocRing.twoSidedUnits L` (under general closure,
torsion/finiteness, or flexibility) to right Bol and Moufang loops. All results are proved using
only standard Lean axioms.

## Main definitions

- `PaperLib.IsRightBolMagma`: magma satisfying the right Bol identity
  `((x * y) * z) * y = x * ((y * z) * y)`.
- `PaperLib.IsStronglyRightAlternative`: right alternative magma or nonassociative ring satisfying
  the right Bol identity.
- `PaperLib.MulOneClass.magmaPow`: left-associated natural-number powers in a unital magma.
- `PaperLib.MulOneClass.IsTorsion`: torsion (periodicity) predicate for unital magmas.
- `PaperLib.MulOneClass.subtype`: induced `MulOneClass` structure on a multiplicatively closed
  unital subset.
- `PaperLib.Loop.ofBijective`: construction of a `Loop` from bijective left and right translations.
- `PaperLib.NonAssocRing.twoSidedUnits`: the subset of elements admitting a two-sided inverse.
- `PaperLib.IsRightBolMagma.twoSidedUnitsLoop`: canonical `Loop` structure on a multiplicatively
  closed set of two-sided invertible elements in a unital right Bol magma.

## Main results

- `PaperLib.isRightBolMagma_iff`, `PaperLib.Semigroup.toIsRightBolMagma`,
  `PaperLib.MulEquiv.isRightBolMagma_iff`, `PaperLib.Loop.isRightBol_iff_isRightBolMagma`:
  characterizations and transfer of right Bol magmas.
- `PaperLib.isStronglyRightAlternative_iff`, `PaperLib.MulEquiv.isStronglyRightAlternative_iff`,
  `PaperLib.IsAlternative.toIsStronglyRightAlternative`: strong right alternativity and inclusion
  of all alternative rings.
- `PaperLib.MulOneClass.IsTorsion.of_finite`: every finite unital magma is torsion.
- `PaperLib.IsRightBolMagma.right_mul_iterate`, `PaperLib.IsRightBolMagma.mul_magmaPow`,
  `PaperLib.IsRightBolMagma.eq_of_mul_one_of_mul_one`,
  `PaperLib.IsRightBolMagma.twoSidedInverse_unique`,
  `PaperLib.IsRightBolMagma.bijective_mul_right`, `PaperLib.IsRightBolMagma.bijective_mul_left`,
  `PaperLib.IsRightBolMagma.bijective_mul_left_mul`,
  `PaperLib.IsRightBolMagma.existsUnique_mul_right_inv`,
  `PaperLib.IsRightBolMagma.mul_right_inv_formula`: translation calculus, uniqueness of inverses,
  and explicit inverse formulas in unital right Bol magmas.
- `PaperLib.IsRightBolMagma.isRightBol_twoSidedUnitsLoop`,
  `PaperLib.IsRightBolMagma.mul_one_eq_one_of_torsion`,
  `PaperLib.IsRightBolMagma.twoSidedUnits_mul_mem_of_isTorsion`,
  `PaperLib.IsRightBolMagma.twoSidedUnits_mul_mem_of_isFlexible`,
  `PaperLib.Loop.isMoufang_iff_isRightBol_and_isFlexible`,
  `PaperLib.IsRightBolMagma.isMoufang_twoSidedUnitsLoop`: Bol and Moufang loop structures on
  two-sided units and the flexible right Bol characterization of Moufang loops.

## References

- D. A. Robinson, *Bol loops*, Trans. Amer. Math. Soc. **123** (1966), 341–354.
  DOI: 10.1090/S0002-9947-1966-0194545-4.
- E. G. Goodaire, *Alternative loop rings*, Publ. Math. Debrecen **30** (1983), 31–38.
  DOI: 10.5486/pmd.1983.30.1-2.02.
- P. M. Cohn, *Basic Algebra: Groups, Rings and Fields*, Springer, London, 2003.
  ISBN 1-85233-587-4, DOI: 10.1007/978-0-85729-428-9.
- N. Jacobson, *Basic Algebra I*, W. H. Freeman and Co., San Francisco, 1974.
* arXiv:math_0508005 (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Right Bol Magmas and Strongly Right Alternative Rings -/

/-- A magma `(L, *)` is a *right Bol magma* if it satisfies the right Bol identity
`((x * y) * z) * y = x * ((y * z) * y)` for all `x, y, z : L`. -/
class IsRightBolMagma (L : Type*) [Mul L] : Prop where
  /-- Right Bol identity: `((x * y) * z) * y = x * ((y * z) * y)`. -/
  right_bol : ∀ x y z : L, ((x * y) * z) * y = x * ((y * z) * y)

/-- Characterization of `IsRightBolMagma` by the right Bol identity. -/
theorem isRightBolMagma_iff (L : Type*) [Mul L] :
    IsRightBolMagma L ↔ ∀ x y z : L, ((x * y) * z) * y = x * ((y * z) * y) :=
  ⟨fun h ↦ h.right_bol, fun h ↦ ⟨h⟩⟩

/-- Every semigroup is a right Bol magma. -/
instance (priority := 100) Semigroup.toIsRightBolMagma {A : Type*} [Semigroup A] :
    IsRightBolMagma A where
  right_bol x y z := by simp only [mul_assoc]

/-- The right Bol magma property transfers across multiplicative equivalences. -/
theorem MulEquiv.isRightBolMagma_iff {A B : Type*} [Mul A] [Mul B] (e : A ≃* B) :
    IsRightBolMagma A ↔ IsRightBolMagma B := by
  simp only [PaperLib.isRightBolMagma_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ e.injective (by simp only [map_mul, h])⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨z, rfl⟩ := e.surjective z
  simp only [← map_mul, h]

/-- A magma or nonassociative ring `R` is *strongly right alternative* if it is right alternative
and satisfies the right Bol identity. -/
class IsStronglyRightAlternative (R : Type*) [Mul R] : Prop extends
  IsRightAlternative R, IsRightBolMagma R

/-- Characterization of `IsStronglyRightAlternative` as right alternativity plus the right Bol
identity. -/
theorem isStronglyRightAlternative_iff (R : Type*) [Mul R] :
    IsStronglyRightAlternative R ↔ IsRightAlternative R ∧ IsRightBolMagma R :=
  ⟨fun h ↦ ⟨h.toIsRightAlternative, h.toIsRightBolMagma⟩, fun ⟨hr, hb⟩ ↦ { hr, hb with }⟩

/-- Strong right alternativity transfers across multiplicative equivalences. -/
theorem MulEquiv.isStronglyRightAlternative_iff {A B : Type*} [Mul A] [Mul B] (e : A ≃* B) :
    IsStronglyRightAlternative A ↔ IsStronglyRightAlternative B := by
  rw [PaperLib.isStronglyRightAlternative_iff, PaperLib.isStronglyRightAlternative_iff,
    e.isRightAlternative_iff, MulEquiv.isRightBolMagma_iff e]

/-- Every (not necessarily unital) alternative ring is strongly right alternative. -/
instance (priority := 100) IsAlternative.toIsStronglyRightAlternative {R : Type*}
    [NonUnitalNonAssocRing R] [IsAlternative R] : IsStronglyRightAlternative R where
  right_alt := IsRightAlternative.right_alt
  right_bol x y z := by rw [← moufang_right y x z, IsFlexible.flexible y z]

/-! ### Left-Associated Magma Powers, Torsion, and Closed Submagmas -/

namespace MulOneClass

section MagmaPow

variable {L : Type*} [_root_.MulOneClass L]

/-- Left-associated natural-number power in a unital magma: `magmaPow a 0 = 1` and
`magmaPow a (n + 1) = magmaPow a n * a`. -/
def magmaPow (a : L) : ℕ → L
  | 0 => 1
  | n + 1 => magmaPow a n * a

@[simp, grind =]
theorem magmaPow_zero (a : L) : magmaPow a 0 = 1 := by rfl

@[simp, grind =]
theorem magmaPow_succ (a : L) (n : ℕ) : magmaPow a (n + 1) = magmaPow a n * a := by rfl

/-- First magma power equals the base element: `magmaPow a 1 = a`. -/
theorem magmaPow_one (a : L) : magmaPow a 1 = a := by
  rw [magmaPow_succ, magmaPow_zero, one_mul]

end MagmaPow

/-- A unital magma `L` is *torsion* (periodic) if for every `a : L` there exist distinct positive
integers `m, n` with `magmaPow a m = magmaPow a n`. -/
def IsTorsion (L : Type*) [_root_.MulOneClass L] : Prop :=
  ∀ a : L, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ magmaPow a m = magmaPow a n

@[grind =]
theorem isTorsion_iff {L : Type*} [_root_.MulOneClass L] :
    IsTorsion L ↔ ∀ a : L, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ magmaPow a m = magmaPow a n :=
  Iff.rfl

/-- Every finite unital magma is torsion. -/
theorem IsTorsion.of_finite {L : Type*} [_root_.MulOneClass L] [Finite L] : IsTorsion L :=
  fun a ↦ by
    obtain ⟨m, n, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ magmaPow a (k + 1))
    exact ⟨m + 1, n + 1, Nat.succ_pos m, Nat.succ_pos n, by omega, heq⟩

section Subtype

/-- Induced `MulOneClass` structure on a subset `S : Set L` containing `1` and closed under
multiplication. -/
@[instance_reducible]
def subtype {L : Type*} [_root_.MulOneClass L] (S : Set L) (h1 : (1 : L) ∈ S)
    (hmul : ∀ ⦃x y : L⦄, x ∈ S → y ∈ S → x * y ∈ S) : _root_.MulOneClass S where
  one := ⟨1, h1⟩
  mul x y := ⟨x.val * y.val, hmul x.property y.property⟩
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)

/-- Coercion of `1` from the induced `MulOneClass.subtype` structure to `L`. -/
theorem coe_subtype_one {L : Type*} [_root_.MulOneClass L] {S : Set L} (h1 : (1 : L) ∈ S)
    (hmul : ∀ ⦃x y : L⦄, x ∈ S → y ∈ S → x * y ∈ S) :
    ((@One.one S (subtype S h1 hmul).toOne : S) : L) = 1 := by rfl

/-- Coercion of multiplication from the induced `MulOneClass.subtype` structure to `L`. -/
theorem coe_subtype_mul {L : Type*} [_root_.MulOneClass L] {S : Set L} (h1 : (1 : L) ∈ S)
    (hmul : ∀ ⦃x y : L⦄, x ∈ S → y ∈ S → x * y ∈ S) (x y : S) :
    ((@Mul.mul S (subtype S h1 hmul).toMul x y : S) : L) = x.val * y.val := by rfl

/-- A multiplicative closed subset of a right Bol magma inherits `IsRightBolMagma`. -/
theorem isRightBolMagma_subtype {L : Type*} [_root_.MulOneClass L] [IsRightBolMagma L] {S : Set L}
    (h1 : (1 : L) ∈ S) (hmul : ∀ ⦃x y : L⦄, x ∈ S → y ∈ S → x * y ∈ S) :
    @IsRightBolMagma S (subtype S h1 hmul).toMul :=
  @IsRightBolMagma.mk S (subtype S h1 hmul).toMul fun x y z ↦
    Subtype.ext (IsRightBolMagma.right_bol x.val y.val z.val)

/-- A multiplicative closed subset of a flexible magma inherits `IsFlexible`. -/
theorem isFlexible_subtype {L : Type*} [_root_.MulOneClass L] [IsFlexible L] {S : Set L}
    (h1 : (1 : L) ∈ S) (hmul : ∀ ⦃x y : L⦄, x ∈ S → y ∈ S → x * y ∈ S) :
    @IsFlexible S (subtype S h1 hmul).toMul :=
  @IsFlexible.mk S (subtype S h1 hmul).toMul fun x y ↦
    Subtype.ext (IsFlexible.flexible x.val y.val)

end Subtype

end MulOneClass

/-! ### Loop Constructor from Bijective Translations -/

namespace Loop

/-- Construct a `Loop L` sharing the given `MulOneClass L` when every left and right translation
is bijective. -/
@[instance_reducible]
noncomputable def ofBijective {L : Type*} [_root_.MulOneClass L]
    (hL : ∀ a : L, Function.Bijective (a * ·))
    (hR : ∀ a : L, Function.Bijective (· * a)) : _root_.Loop L where
  ldiv a b := (Equiv.ofBijective (a * ·) (hL a)).symm b
  rdiv b a := (Equiv.ofBijective (· * a) (hR a)).symm b
  mul_ldiv_cancel a b := (Equiv.ofBijective (a * ·) (hL a)).apply_symm_apply b
  ldiv_mul_cancel a b := (Equiv.ofBijective (a * ·) (hL a)).symm_apply_apply b
  rdiv_mul_cancel b a := (Equiv.ofBijective (· * a) (hR a)).apply_symm_apply b
  mul_rdiv_cancel b a := (Equiv.ofBijective (· * a) (hR a)).symm_apply_apply b

/-- Equivalence between `Loop.IsRightBol` and `IsRightBolMagma` for any loop. -/
theorem isRightBol_iff_isRightBolMagma {L : Type*} [_root_.Loop L] :
    _root_.Loop.IsRightBol L ↔ IsRightBolMagma L := by
  rw [_root_.Loop.isRightBol_iff, isRightBolMagma_iff]
  exact ⟨fun h x y z ↦ h y z x, fun h x y z ↦ h z x y⟩

/-- Every right Bol loop satisfies `IsRightBolMagma`. -/
theorem IsRightBol.toIsRightBolMagma {L : Type*} [_root_.Loop L] (h : _root_.Loop.IsRightBol L) :
    IsRightBolMagma L :=
  isRightBol_iff_isRightBolMagma.mp h

/-- Every loop satisfying `IsRightBolMagma` is a right Bol loop. -/
theorem isRightBol_of_isRightBolMagma {L : Type*} [_root_.Loop L] [IsRightBolMagma L] :
    _root_.Loop.IsRightBol L :=
  isRightBol_iff_isRightBolMagma.mpr inferInstance

end Loop

/-! ### Two-Sided Invertible Elements -/

namespace NonAssocRing

/-- The set of elements of a unital magma `L` admitting a (not necessarily unique) two-sided
inverse. -/
def twoSidedUnits (L : Type*) [_root_.MulOneClass L] : Set L :=
  {a : L | ∃ b : L, _root_.NonAssocRing.IsTwoSidedInverse a b}

/-- Definitional unfolding of `NonAssocRing.twoSidedUnits`. -/
theorem twoSidedUnits_def (L : Type*) [_root_.MulOneClass L] :
    twoSidedUnits L = {a : L | ∃ b : L, _root_.NonAssocRing.IsTwoSidedInverse a b} := by rfl

@[grind =]
theorem mem_twoSidedUnits_iff {L : Type*} [_root_.MulOneClass L] {a : L} :
    a ∈ twoSidedUnits L ↔ ∃ b : L, b * a = 1 ∧ a * b = 1 := Iff.rfl

/-- `1` always belongs to `twoSidedUnits L`. -/
@[simp]
theorem one_mem_twoSidedUnits {L : Type*} [_root_.MulOneClass L] : (1 : L) ∈ twoSidedUnits L :=
  ⟨1, one_mul 1, mul_one 1⟩

end NonAssocRing

/-! ### Translation Calculus, Cancellation, and Inverses in Right Bol Magmas -/

namespace IsRightBolMagma

section Calculus

variable {L : Type*} [_root_.MulOneClass L] [IsRightBolMagma L]

/-- Iterated right translation by `a` equals right multiplication by `magmaPow a n`. -/
theorem right_mul_iterate (a : L) (n : ℕ) (x : L) :
    ((· * a)^[n]) x = x * MulOneClass.magmaPow a n := by
  suffices h : ∀ k : ℕ, (∀ x : L, ((· * a)^[k]) x = x * MulOneClass.magmaPow a k) ∧
      (∀ x : L, ((· * a)^[k + 1]) x = x * MulOneClass.magmaPow a (k + 1)) from
    (h n).1 x
  intro k
  induction k with
  | zero =>
    exact ⟨fun y ↦ by simp, fun y ↦ by simp⟩
  | succ k ih =>
    refine ⟨ih.2, fun y ↦ ?_⟩
    have h1 : ((· * a)^[k + 2]) 1 = MulOneClass.magmaPow a (k + 2) := by
      rw [Function.iterate_succ_apply', ih.2 1, one_mul]; rfl
    calc
      ((· * a)^[k + 2]) y = (((· * a)^[k]) (y * a)) * a := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      _ = ((y * a) * MulOneClass.magmaPow a k) * a := by rw [ih.1 (y * a)]
      _ = y * ((a * MulOneClass.magmaPow a k) * a) := right_bol y a (MulOneClass.magmaPow a k)
      _ = y * (((1 * a) * MulOneClass.magmaPow a k) * a) := by rw [one_mul]
      _ = y * (((· * a)^[k]) (1 * a) * a) := by rw [ih.1 (1 * a)]
      _ = y * (((· * a)^[k + 2]) 1) := by
            rw [← Function.iterate_succ_apply (· * a) k 1,
              ← Function.iterate_succ_apply' (· * a) (k + 1) 1]
      _ = y * MulOneClass.magmaPow a (k + 2) := by rw [h1]

/-- Power-associativity on the left factor: `a * magmaPow a n = magmaPow a (n + 1)`. -/
theorem mul_magmaPow (a : L) (n : ℕ) :
    a * MulOneClass.magmaPow a n = MulOneClass.magmaPow a (n + 1) := by
  calc
    a * MulOneClass.magmaPow a n = ((· * a)^[n]) a := (right_mul_iterate a n a).symm
    _ = ((· * a)^[n]) (1 * a) := by rw [one_mul]
    _ = ((· * a)^[n + 1]) 1 := (Function.iterate_succ_apply (· * a) n 1).symm
    _ = 1 * MulOneClass.magmaPow a (n + 1) := right_mul_iterate a (n + 1) 1
    _ = MulOneClass.magmaPow a (n + 1) := one_mul _

/-- If `a * b = 1` and `c * a = 1` in a unital right Bol magma, then `b = c`. -/
theorem eq_of_mul_one_of_mul_one {a b c : L} (hab : a * b = 1) (hca : c * a = 1) : b = c := by
  have key : ∀ x : L, c * ((a * x) * a) = x * a := fun x ↦ by
    rw [← right_bol c a x, hca, one_mul]
  have hba : b * a = 1 := by
    have hb := key b
    rw [hab, one_mul, hca] at hb
    exact hb.symm
  have hab2 : a * (b * b) = b := by
    have h2 := right_mul_iterate b 2 a
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, hab, one_mul,
      MulOneClass.magmaPow_succ, MulOneClass.magmaPow_zero] at h2
    exact h2.symm
  have hb2a : (b * b) * a = c := by
    have hb2 := key (b * b)
    rw [hab2, hba, mul_one] at hb2
    exact hb2.symm
  calc
    b = b * (b * a) := by rw [hba, mul_one]
    _ = b * ((a * (b * b)) * a) := by rw [hab2]
    _ = ((b * a) * (b * b)) * a := (right_bol b a (b * b)).symm
    _ = (b * b) * a := by rw [hba, one_mul]
    _ = c := hb2a

/-- In a unital right Bol magma, any two-sided inverse `a'` of `a` is both the unique left
inverse and the unique right inverse of `a`, and itself lies in `twoSidedUnits L`. -/
theorem twoSidedInverse_unique {a a' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a') :
    a' ∈ NonAssocRing.twoSidedUnits L ∧
      (∀ b : L, _root_.NonAssocRing.IsLeftInverse a b → b = a') ∧
      (∀ b : L, _root_.NonAssocRing.IsRightInverse a b → b = a') :=
  ⟨⟨a, ha'.2, ha'.1⟩,
    fun _ hb ↦ (eq_of_mul_one_of_mul_one ha'.2 hb).symm,
    fun _ hb ↦ eq_of_mul_one_of_mul_one hb ha'.1⟩

/-- If `a'` is a two-sided inverse of `a`, then `(x * a) * a' = x` for all `x : L`. -/
theorem mul_inv_cancel_right {a a' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a')
    (x : L) : (x * a) * a' = x := by
  have heq1 : ∀ y : L, ((y * a) * a') * a = y * a := fun y ↦ by
    rw [right_bol, ha'.2, one_mul]
  have hac : a * (a' * a') = a' := by
    have h2 := right_mul_iterate a' 2 a
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, ha'.2, one_mul,
      MulOneClass.magmaPow_succ, MulOneClass.magmaPow_zero] at h2
    exact h2.symm
  have heq2 : ∀ y : L, ((y * a) * (a' * a')) * a = y := fun y ↦ by
    rw [right_bol, hac, ha'.1, mul_one]
  calc
    (x * a) * a' = ((((x * a) * a') * a) * (a' * a')) * a := (heq2 ((x * a) * a')).symm
    _ = ((x * a) * (a' * a')) * a := by rw [heq1 x]
    _ = x := heq2 x

/-- If `a'` is a two-sided inverse of `a`, then `(x * a') * a = x` for all `x : L`. -/
theorem inv_mul_cancel_right {a a' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a')
    (x : L) : (x * a') * a = x :=
  mul_inv_cancel_right ha'.symm x

/-- For any element `a` with a two-sided inverse `a'`, right multiplication `(· * a)` is
bijective with inverse `(· * a')`. -/
theorem bijective_mul_right {a a' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a') :
    Function.Bijective (· * a) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨(· * a'), ?_, ?_⟩
  · exact mul_inv_cancel_right ha'
  · exact inv_mul_cancel_right ha'

/-- If `a'` is a two-sided inverse of `a`, then `a * ((a' * (x * a)) * a') = x`. -/
theorem mul_left_inv_right_apply {a a' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a')
    (x : L) : a * ((a' * (x * a)) * a') = x := by
  calc
    a * ((a' * (x * a)) * a') = ((a * a') * (x * a)) * a' := (right_bol a a' (x * a)).symm
    _ = (x * a) * a' := by rw [ha'.2, one_mul]
    _ = x := mul_inv_cancel_right ha' x

/-- If `a'` is a two-sided inverse of `a`, then `(a' * ((a * x) * a)) * a' = x`. -/
theorem left_inv_mul_apply {a a' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a')
    (x : L) : (a' * ((a * x) * a)) * a' = x := by
  calc
    (a' * ((a * x) * a)) * a' = (((a' * a) * x) * a) * a' := by rw [← right_bol a' a x]
    _ = (x * a) * a' := by rw [ha'.1, one_mul]
    _ = x := mul_inv_cancel_right ha' x

/-- For any element `a` with a two-sided inverse `a'`, left multiplication `(a * ·)` is
bijective with inverse `x ↦ (a' * (x * a)) * a'`. -/
theorem bijective_mul_left {a a' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a') :
    Function.Bijective (a * ·) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ (a' * (x * a)) * a', left_inv_mul_apply ha', mul_left_inv_right_apply ha'⟩

/-- For two-sided invertible elements `a, b` with inverses `a', b'`, left multiplication by
`a * b` is bijective with inverse `x ↦ (((b' * a') * ((x * b) * a)) * a') * b'`. -/
theorem bijective_mul_left_mul {a a' b b' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a')
    (hb' : _root_.NonAssocRing.IsTwoSidedInverse b b') :
    Function.Bijective ((a * b) * ·) := by
  let inv : L → L := fun x ↦ (((b' * a') * ((x * b) * a)) * a') * b'
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun y ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [inv]
    rw [right_bol b' a' (((((a * b) * y) * b) * a))]
    rw [right_bol a b y]
    rw [left_inv_mul_apply ha' ((b * y) * b)]
    exact left_inv_mul_apply hb' y
  · dsimp only [inv]
    have h1 : (((b' * a') * ((x * b) * a)) * a') =
        b' * ((a' * ((x * b) * a)) * a') := right_bol b' a' ((x * b) * a)
    let s : L := (a' * ((x * b) * a)) * a'
    have hs : a * s = x * b := mul_left_inv_right_apply ha' (x * b)
    have h2 : (b * ((b' * s) * b')) * b = s := by
      rw [← right_bol b b' s, hb'.2, one_mul, inv_mul_cancel_right hb' s]
    have h3 : ((a * b) * ((b' * s) * b')) * b = x * b := by
      rw [right_bol a b ((b' * s) * b'), h2, hs]
    have h4 := congrArg (· * b') h3
    simpa only [h1, mul_inv_cancel_right hb'] using h4

/-- For elements `a, b : L` with two-sided inverses `a', b' : L`, the product `a * b` admits a
unique right inverse in `L`. -/
theorem existsUnique_mul_right_inv {a a' b b' : L}
    (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a')
    (hb' : _root_.NonAssocRing.IsTwoSidedInverse b b') :
    ∃! c : L, (a * b) * c = 1 := by
  have hbij := bijective_mul_left_mul ha' hb'
  refine ⟨(Equiv.ofBijective ((a * b) * ·) hbij).symm 1,
    (Equiv.ofBijective ((a * b) * ·) hbij).apply_symm_apply 1, fun c hc ↦ ?_⟩
  exact hbij.injective
    (hc.trans ((Equiv.ofBijective ((a * b) * ·) hbij).apply_symm_apply 1).symm)

/-- Explicit right inverse of `a * b` for `a, b` with two-sided inverses `a', b'`. -/
theorem mul_right_inv_formula {a a' b b' : L} (ha' : _root_.NonAssocRing.IsTwoSidedInverse a a')
    (hb' : _root_.NonAssocRing.IsTwoSidedInverse b b') :
    (a * b) * ((((b' * a') * (b * a)) * a') * b') = 1 := by
  have h1 : (((b' * a') * (b * a)) * a') = b' * ((a' * (b * a)) * a') :=
    right_bol b' a' (b * a)
  let s : L := (a' * (b * a)) * a'
  have hs : a * s = b := mul_left_inv_right_apply ha' b
  have h2 : (b * ((b' * s) * b')) * b = s := by
    rw [← right_bol b b' s, hb'.2, one_mul, inv_mul_cancel_right hb' s]
  have h3 : ((a * b) * ((b' * s) * b')) * b = 1 * b := by
    rw [right_bol a b ((b' * s) * b'), h2, hs, one_mul]
  have h4 := congrArg (· * b') h3
  simpa only [h1, mul_inv_cancel_right hb'] using h4

end Calculus

/-! ### Promotion of `twoSidedUnits L` to a Right Bol or Moufang Loop -/

section Subloop

variable {L : Type*} [_root_.MulOneClass L] [IsRightBolMagma L]

/-- When `NonAssocRing.twoSidedUnits L` is closed under multiplication, it carries a canonical
`Loop` structure whose multiplication and `1` agree with `L`. -/
@[instance_reducible]
noncomputable def twoSidedUnitsLoop
    (hmul : ∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L) :
    _root_.Loop (NonAssocRing.twoSidedUnits L) := by
  let instMO : _root_.MulOneClass (NonAssocRing.twoSidedUnits L) :=
    MulOneClass.subtype (NonAssocRing.twoSidedUnits L) NonAssocRing.one_mem_twoSidedUnits hmul
  let _ := instMO
  refine Loop.ofBijective (L := NonAssocRing.twoSidedUnits L) (fun a ↦ ?_) (fun a ↦ ?_)
  · obtain ⟨a', ha'⟩ := a.property
    have ha'_mem : a' ∈ NonAssocRing.twoSidedUnits L := (twoSidedInverse_unique ha').1
    let f : NonAssocRing.twoSidedUnits L → NonAssocRing.twoSidedUnits L :=
      fun x ↦ ⟨(a' * (x.val * a.val)) * a', hmul (hmul ha'_mem
          (hmul x.property a.property)) ha'_mem⟩
    refine Function.bijective_iff_has_inverse.mpr
      ⟨f, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
    · exact left_inv_mul_apply ha' x.val
    · exact mul_left_inv_right_apply ha' x.val
  · obtain ⟨a', ha'⟩ := a.property
    have ha'_mem : a' ∈ NonAssocRing.twoSidedUnits L := (twoSidedInverse_unique ha').1
    let g : NonAssocRing.twoSidedUnits L → NonAssocRing.twoSidedUnits L :=
      fun x ↦ ⟨x.val * a', hmul x.property ha'_mem⟩
    refine Function.bijective_iff_has_inverse.mpr
      ⟨g, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
    · exact mul_inv_cancel_right ha' x.val
    · exact inv_mul_cancel_right ha' x.val

/-- Coercion of `1` from `twoSidedUnitsLoop hmul` to `L`. -/
theorem coe_twoSidedUnitsLoop_one
    (hmul : ∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L) :
    ((@One.one (NonAssocRing.twoSidedUnits L) (twoSidedUnitsLoop hmul).toOne :
      NonAssocRing.twoSidedUnits L) : L) = 1 := by rfl

/-- Coercion of multiplication from `twoSidedUnitsLoop hmul` to `L`. -/
theorem coe_twoSidedUnitsLoop_mul
    (hmul : ∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L)
    (x y : NonAssocRing.twoSidedUnits L) :
    ((@Mul.mul (NonAssocRing.twoSidedUnits L) (twoSidedUnitsLoop hmul).toMul x y :
      NonAssocRing.twoSidedUnits L) : L) = x.val * y.val := by rfl

/-- When `NonAssocRing.twoSidedUnits L` is closed under multiplication, `twoSidedUnitsLoop hmul`
is a right Bol loop. -/
theorem isRightBol_twoSidedUnitsLoop
    (hmul : ∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L) :
    @_root_.Loop.IsRightBol (NonAssocRing.twoSidedUnits L) (twoSidedUnitsLoop hmul) :=
  fun x y z ↦ Subtype.ext (right_bol z.val x.val y.val)

/-- If `a * b = 1` in a unital right Bol magma and `b` satisfies a nontrivial torsion relation
`b^m = b^n` (`0 < m, n`, `m ≠ n`), then `b * a = 1`. -/
theorem mul_one_eq_one_of_torsion {a b : L} (hab : a * b = 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hne : m ≠ n) (hpow : MulOneClass.magmaPow b m = MulOneClass.magmaPow b n) : b * a = 1 := by
  have step : ∀ u v : ℕ, MulOneClass.magmaPow b (u + 1) = MulOneClass.magmaPow b (v + 1) →
      MulOneClass.magmaPow b u = MulOneClass.magmaPow b v := fun u v huv ↦ by
    have h1 : ((· * b)^[u + 1]) a = ((· * b)^[v + 1]) a := by
      rw [right_mul_iterate, right_mul_iterate, huv]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hab] at h1
    simpa only [right_mul_iterate, one_mul] using h1
  have reduce : ∀ k u v : ℕ,
      MulOneClass.magmaPow b (u + k) = MulOneClass.magmaPow b (v + k) →
      MulOneClass.magmaPow b u = MulOneClass.magmaPow b v := by
    intro k
    induction k with
    | zero => intro u v huv; simpa using huv
    | succ k ih =>
      intro u v huv
      exact ih u v (step (u + k) (v + k) (by simpa [Nat.add_assoc] using huv))
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpred : MulOneClass.magmaPow b m' = MulOneClass.magmaPow b n' := step m' n' hpow
  have h1 : ∃ d : ℕ, 0 < d ∧ MulOneClass.magmaPow b d = 1 := by
    rcases lt_or_gt_of_ne (by omega : m' ≠ n') with hmn | hnm
    · refine ⟨n' - m', Nat.sub_pos_of_lt hmn, ?_⟩
      have hpow' :
          MulOneClass.magmaPow b (0 + m') = MulOneClass.magmaPow b ((n' - m') + m') := by
        simpa [zero_add, Nat.sub_add_cancel hmn.le] using hpred
      exact (reduce m' 0 (n' - m') hpow').symm
    · refine ⟨m' - n', Nat.sub_pos_of_lt hnm, ?_⟩
      have hpow' :
          MulOneClass.magmaPow b ((m' - n') + n') = MulOneClass.magmaPow b (0 + n') := by
        simpa [zero_add, Nat.sub_add_cancel hnm.le] using hpred
      exact reduce n' (m' - n') 0 hpow'
  obtain ⟨d, hd, hbd⟩ := h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hbk : b * MulOneClass.magmaPow b k = 1 := by
    rw [mul_magmaPow, hbd]
  have ha_eq : MulOneClass.magmaPow b k = a := eq_of_mul_one_of_mul_one hbk hab
  rw [← ha_eq, mul_magmaPow, hbd]

/-- In a torsion (in particular, finite) unital right Bol magma, `NonAssocRing.twoSidedUnits L` is
closed under multiplication. -/
theorem twoSidedUnits_mul_mem_of_isTorsion (htor : MulOneClass.IsTorsion L) ⦃a b : L⦄
    (ha : a ∈ NonAssocRing.twoSidedUnits L) (hb : b ∈ NonAssocRing.twoSidedUnits L) :
    a * b ∈ NonAssocRing.twoSidedUnits L := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨c, hc, _⟩ := existsUnique_mul_right_inv ha' hb'
  obtain ⟨m, n, hm, hn, hne, hpow⟩ := htor c
  exact ⟨c, mul_one_eq_one_of_torsion hc hm hn hne hpow, hc⟩

/-- In a flexible unital right Bol magma, `NonAssocRing.twoSidedUnits L` is closed under
multiplication. -/
theorem twoSidedUnits_mul_mem_of_isFlexible [IsFlexible L] ⦃a b : L⦄
    (ha : a ∈ NonAssocRing.twoSidedUnits L) (hb : b ∈ NonAssocRing.twoSidedUnits L) :
    a * b ∈ NonAssocRing.twoSidedUnits L := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨c, hc, _⟩ := existsUnique_mul_right_inv ha' hb'
  have hbij := bijective_mul_left_mul ha' hb'
  have hca : c * (a * b) = 1 := by
    apply hbij.injective
    calc
      (a * b) * (c * (a * b)) = ((a * b) * c) * (a * b) := (IsFlexible.flexible (a * b) c).symm
      _ = 1 * (a * b) := by rw [hc]
      _ = (a * b) * 1 := by rw [one_mul, mul_one]
  exact ⟨c, hca, hc⟩

end Subloop

end IsRightBolMagma

/-! ### Characterization of Moufang Loops -/

namespace Loop

/-- A loop `L` is a Moufang loop if and only if `L` is a flexible right Bol loop. -/
theorem isMoufang_iff_isRightBol_and_isFlexible {L : Type*} [_root_.Loop L] :
    _root_.Loop.IsMoufang L ↔ _root_.Loop.IsRightBol L ∧ IsFlexible L := by
  refine ⟨fun h ↦ ⟨h.isRightBol, ⟨h.flexible⟩⟩, fun ⟨hb, hf⟩ ↦ ?_⟩
  have hbm : IsRightBolMagma L := Loop.IsRightBol.toIsRightBolMagma hb
  have h2 : _root_.Loop.HasTwoSidedInverses L := fun a ↦
    (IsRightBolMagma.eq_of_mul_one_of_mul_one (_root_.Loop.mul_rightInv a)
      (_root_.Loop.leftInv_mul a)).symm
  have hrip : _root_.Loop.HasRightInverseProperty L := fun x y ↦ by
    rw [← h2 x]
    exact IsRightBolMagma.mul_inv_cancel_right
      ⟨_root_.Loop.leftInv_mul x, (h2 x) ▸ _root_.Loop.mul_rightInv x⟩ y
  have hrM : ∀ x y z : L, ((z * x) * y) * x = z * (x * (y * x)) := fun x y z ↦ by
    rw [hb x y z, hf.flexible x y]
  have hlip : _root_.Loop.HasLeftInverseProperty L := fun x w ↦ by
    have hwx : (w * _root_.Loop.leftInv x) * x = w := by
      have h := hrip (_root_.Loop.leftInv x) w
      rwa [_root_.Loop.rightInv_leftInv] at h
    have h1 := hrM x (w * _root_.Loop.leftInv x) (_root_.Loop.leftInv x)
    rw [_root_.Loop.leftInv_mul, one_mul, hwx] at h1
    exact h1.symm
  have hip : _root_.Loop.HasInverseProperty L := ⟨hlip, hrip⟩
  intro x y z
  have h1 := congrArg _root_.Loop.leftInv
    (hrM (_root_.Loop.leftInv x) (_root_.Loop.leftInv y) (_root_.Loop.leftInv z))
  simp only [hip.leftInv_mul_rev, hip.leftInv_leftInv] at h1
  rw [h1, hf.flexible x y]

end Loop

namespace IsRightBolMagma

/-- In a flexible unital right Bol magma `L`, `twoSidedUnitsLoop` is a Moufang loop. -/
theorem isMoufang_twoSidedUnitsLoop {L : Type*} [_root_.MulOneClass L] [IsRightBolMagma L]
    [IsFlexible L] :
    @_root_.Loop.IsMoufang (NonAssocRing.twoSidedUnits L)
      (twoSidedUnitsLoop (L := L) twoSidedUnits_mul_mem_of_isFlexible) := by
  let _ := twoSidedUnitsLoop (L := L) twoSidedUnits_mul_mem_of_isFlexible
  rw [Loop.isMoufang_iff_isRightBol_and_isFlexible]
  refine ⟨isRightBol_twoSidedUnitsLoop (L := L) twoSidedUnits_mul_mem_of_isFlexible,
    ⟨fun x y ↦ Subtype.ext (IsFlexible.flexible x.val y.val)⟩⟩

end IsRightBolMagma

end PaperLib
