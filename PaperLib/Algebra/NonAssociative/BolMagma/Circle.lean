module

public import PaperLib.Algebra.NonAssociative.BolMagma.Basic

import Mathlib.Tactic.Abel

/-!
# Circle Multiplication and Quasiregularity on Nonassociative Rings

Circle operation `x ∘ y = x + y + x * y` on `PaperLib.CircleMul R` for any non-unital
nonassociative ring `R`, nonassociative quasiregularity `PaperLib.NonAssocRing.IsQuasiregular`,
identification of `PaperLib.NonAssocRing.twoSidedUnits (PaperLib.CircleMul R)` with quasiregular
elements, and Goodaire's inheritance theorems showing that right alternativity, flexibility, the
right Bol identity, and strong right alternativity pass from `(R, +, ·)` to
`(PaperLib.CircleMul R, *)`. All results are proved using only standard Lean axioms.

## Main definitions

- `PaperLib.CircleMul`: type synonym for a non-unital nonassociative ring `R` carrying the circle
  multiplication `x ∘ y = x + y + x * y` with neutral element `0`.
- `PaperLib.CircleMul.equiv`: canonical equivalence between `R` and `PaperLib.CircleMul R`.
- `PaperLib.CircleMul.instMulOneClass`: unital magma structure on `PaperLib.CircleMul R` with
  neutral element `0` and product `x ∘ y = x + y + x * y`.
- `PaperLib.NonAssocRing.IsQuasiregular`: nonassociative quasiregularity predicate for elements of
  a non-unital nonassociative ring `R`.

## Main results

- `PaperLib.CircleMul.equiv_apply`, `PaperLib.CircleMul.equiv_symm_apply`,
  `PaperLib.CircleMul.val_one`, `PaperLib.CircleMul.val_mul`: evaluation lemmas for
  `PaperLib.CircleMul.equiv` and the circle operations.
- `PaperLib.CircleMul.instIsRightAlternative`, `PaperLib.CircleMul.instIsFlexible`,
  `PaperLib.CircleMul.instIsRightBolMagma`, `PaperLib.CircleMul.instIsStronglyRightAlternative`:
  inheritance of right alternativity, flexibility, the right Bol identity, and strong right
  alternativity under circle multiplication.
- `PaperLib.NonAssocRing.isQuasiregular_def`, `PaperLib.NonAssocRing.isQuasiregular_iff`,
  `PaperLib.NonAssocRing.zero_isQuasiregular`,
  `PaperLib.NonAssocRing.mem_twoSidedUnits_circleMul_iff`: characterization of quasiregularity
  and identification with two-sided invertibility in `PaperLib.CircleMul R`.

## References

- E. G. Goodaire, *Alternative loop rings*, Publ. Math. Debrecen **30** (1983), 31–38.
  DOI: 10.5486/pmd.1983.30.1-2.02.
- H. Myung, *A generalization of the prime radical in nonassociative rings*, Pacific J. Math. **42**
  (1972), 187–193. DOI: 10.2140/pjm.1972.42.187.
- K. McCrimmon, *Nonassociative algebras with scalar involution*, Pacific J. Math. **116** (1985),
  85–109. DOI: 10.2140/pjm.1985.116.85.
- N. Jacobson, *Basic Algebra. II*, 2nd ed., W. H. Freeman and Company, New York, 1989.
  ISBN 0-7167-1933-9.
- T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics, Springer,
  2001. DOI: 10.1007/978-1-4419-8616-0.
* arXiv:math_0508005 (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-- Type synonym for a non-unital nonassociative ring `R` equipped with the circle multiplication
`x ∘ y = x + y + x * y` and identity element `0`. -/
@[ext]
structure CircleMul (R : Type*) where
  /-- Underlying element of `R`. -/
  val : R
  deriving DecidableEq

namespace CircleMul

section Basic

variable {R : Type*}

/-- Canonical bijection between `R` and `CircleMul R`. -/
def equiv : R ≃ CircleMul R where
  toFun := CircleMul.mk
  invFun := CircleMul.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply (x : R) : (equiv x).val = x := by rfl

@[simp, grind =]
theorem equiv_symm_apply (x : CircleMul R) : equiv.symm x = x.val := by rfl

/-- `CircleMul R` is inhabited whenever `R` is inhabited. -/
instance instInhabited [Inhabited R] : Inhabited (CircleMul R) :=
  ⟨⟨default⟩⟩

/-- `CircleMul R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (CircleMul R) :=
  equiv.injective.nontrivial

/-- `CircleMul R` is finite whenever `R` is finite. -/
instance instFinite [Finite R] : Finite (CircleMul R) :=
  Finite.of_equiv R equiv

/-- `Fintype` instance on `CircleMul R` transported from `R`. -/
instance instFintype [Fintype R] : Fintype (CircleMul R) :=
  Fintype.ofEquiv R equiv

end Basic

section MulOneClass

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- Circle multiplication `x ∘ y = x + y + x * y` with neutral element `0` on `CircleMul R`. -/
instance instMulOneClass : _root_.MulOneClass (CircleMul R) where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val + x.val * y.val⟩
  one_mul x := CircleMul.ext (by change (0 : R) + x.val + 0 * x.val = x.val; simp)
  mul_one x := CircleMul.ext (by change x.val + 0 + x.val * 0 = x.val; simp)

@[simp, grind =]
theorem val_one : (1 : CircleMul R).val = 0 := by rfl

@[simp, grind =]
theorem val_mul (x y : CircleMul R) : (x * y).val = x.val + y.val + x.val * y.val := by rfl

/-- If `R` is right alternative, then `(CircleMul R, ∘)` is right alternative. -/
instance instIsRightAlternative [IsRightAlternative R] : IsRightAlternative (CircleMul R) where
  right_alt x y := by
    apply CircleMul.ext
    simp only [val_mul, add_mul, mul_add, IsRightAlternative.right_alt]
    abel

/-- If `R` is flexible, then `(CircleMul R, ∘)` is flexible. -/
instance instIsFlexible [IsFlexible R] : IsFlexible (CircleMul R) where
  flexible x y := by
    apply CircleMul.ext
    simp only [val_mul, add_mul, mul_add, IsFlexible.flexible]
    abel

/-- If `R` is strongly right alternative, then `(CircleMul R, ∘)` is a right Bol magma. -/
instance instIsRightBolMagma [IsStronglyRightAlternative R] : IsRightBolMagma (CircleMul R) where
  right_bol x y z := by
    apply CircleMul.ext
    simp only [val_mul, add_mul, mul_add]
    have hswap := associator_add_swap_right x.val y.val z.val
    simp only [associator_apply] at hswap
    have hbol := IsRightBolMagma.right_bol x.val y.val z.val
    have halt := IsRightAlternative.right_alt x.val y.val
    rw [← sub_eq_zero]
    calc
      _ = ((x.val * y.val * z.val - x.val * (y.val * z.val)) +
            (x.val * z.val * y.val - x.val * (z.val * y.val))) +
          ((x.val * y.val * y.val - x.val * (y.val * y.val)) +
            (((x.val * y.val) * z.val) * y.val - x.val * ((y.val * z.val) * y.val))) := by
            abel
      _ = 0 := by rw [hswap, halt, hbol, sub_self, sub_self, add_zero, zero_add]

/-- If `R` is strongly right alternative, then `(CircleMul R, ∘)` is strongly right
alternative. -/
instance instIsStronglyRightAlternative [IsStronglyRightAlternative R] :
    IsStronglyRightAlternative (CircleMul R) where

end MulOneClass

end CircleMul

namespace NonAssocRing

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- An element `x` of a non-unital nonassociative ring `R` is *quasiregular* if it admits a
two-sided quasi-inverse `y : R` satisfying `x + y + x * y = 0` and `y + x + y * x = 0`. -/
def IsQuasiregular (x : R) : Prop :=
  ∃ y : R, x + y + x * y = 0 ∧ y + x + y * x = 0

/-- Definitional unfolding of `NonAssocRing.IsQuasiregular`. -/
theorem isQuasiregular_def (x : R) :
    IsQuasiregular x = ∃ y : R, x + y + x * y = 0 ∧ y + x + y * x = 0 := by rfl

@[grind =]
theorem isQuasiregular_iff {x : R} :
    IsQuasiregular x ↔ ∃ y : R, x + y + x * y = 0 ∧ y + x + y * x = 0 := Iff.rfl

/-- `0` is always quasiregular in any non-unital nonassociative ring. -/
@[simp]
theorem zero_isQuasiregular : IsQuasiregular (0 : R) :=
  ⟨0, by simp, by simp⟩

/-- Membership in `NonAssocRing.twoSidedUnits (CircleMul R)` is equivalent to quasiregularity
of the underlying element in `R`. -/
@[simp, grind =]
theorem mem_twoSidedUnits_circleMul_iff {x : CircleMul R} :
    x ∈ twoSidedUnits (CircleMul R) ↔ IsQuasiregular x.val := by
  rw [mem_twoSidedUnits_iff, isQuasiregular_iff]
  constructor
  · rintro ⟨y, hyx, hxy⟩
    refine ⟨y.val, ?_, ?_⟩
    · simpa [CircleMul.val_mul, CircleMul.val_one] using congrArg CircleMul.val hxy
    · simpa [CircleMul.val_mul, CircleMul.val_one] using congrArg CircleMul.val hyx
  · rintro ⟨y, hxy, hyx⟩
    refine ⟨⟨y⟩, CircleMul.ext ?_, CircleMul.ext ?_⟩
    · simpa [CircleMul.val_mul, CircleMul.val_one] using hyx
    · simpa [CircleMul.val_mul, CircleMul.val_one] using hxy

end NonAssocRing

end PaperLib
