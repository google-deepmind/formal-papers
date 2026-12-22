/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.BolMagma.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Right Alternative Rings, the Two-Torsion Right Moufang Theorem, and Characteristic-2 Sharpness

Over arbitrary non-unital, nonassociative rings, failure of the right Bol (right Moufang) identity
`((x * y) * z) * y = x * ((y * z) * y)` is measured by `PaperLib.NonAssocRing.rightBolDefect x y z`,
which decomposes into associators as `[x, y * z, y] + [x, y, z] * y`. Combining Teichmüller's
four-term identity with `[u, v, w] + [u, w, v] = 0` yields the characteristic-free two-torsion
identity `2 • rightBolDefect x y z = 0` in every right alternative ring (Kleinfeld 1953; Zhevlakov,
Slin'ko, Shestakov, and Shirshov 1982, Chapter 16). Hence every `2`-torsion-free right alternative
ring—in particular over a scalar semiring with `Invertible (2 : R)` or a field with `(2 : K) ≠ 0`—is
strongly right alternative, and `[x, y, z] + [x, z, y] = 0` is equivalent to strong right
alternativity away from characteristic `2`. Following Mikheev (1969), we also construct an explicit
`10`-dimensional `ZMod 2`-algebra `PaperLib.NonAssocRing.CharTwoNonBolRightAlt` that is right
alternative yet not a right Bol magma. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

Inside `namespace PaperLib`:

- `NonAssocRing.rightBolDefect`: the right Bol (right Moufang) defect
  `((x * y) * z) * y - x * ((y * z) * y)` in a nonassociative ring.
- `NonAssocRing.CharTwoNonBolRightAlt`: Mikheev-type `10`-dimensional non-unital `ZMod 2`-algebra
  with `ZMod 2`-linear equivalence `CharTwoNonBolRightAlt.linearEquivPi` and standard basis
  `CharTwoNonBolRightAlt.basis`.

## Main results

Inside `namespace PaperLib`:

- `NonAssocRing.isRightBolMagma_iff_rightBolDefect_eq_zero`,
  `NonAssocRing.rightBolDefect_eq_associator`, `NonAssocRing.teichmuller_associator`: associator
  decomposition of the right Bol defect and Teichmüller's four-term associator cocycle identity.
- `IsRightAlternative.associator_mul_right_sq`,
  `IsRightAlternative.two_nsmul_rightBolDefect_eq_zero`,
  `IsRightAlternative.two_nsmul_mul_right_bol`,
  `IsRightAlternative.right_bol_of_two_nsmul_eq_zero`,
  `IsRightAlternative.isRightBolMagma_of_two_nsmul_eq_zero`,
  `IsRightAlternative.isStronglyRightAlternative_of_two_nsmul_eq_zero`: Kleinfeld–ZSSS two-torsion
  right Moufang theorem and its `2`-torsion-free consequences.
- `IsRightAlternative.isStronglyRightAlternative_of_invertible_two`,
  `IsRightAlternative.isStronglyRightAlternative_of_two_ne_zero`,
  `IsRightAlternative.iff_associator_add_swap_right_of_two_nsmul_eq_zero`,
  `IsRightAlternative.associator_add_swap_right_iff_of_two_nsmul_eq_zero`,
  `IsRightAlternative.associator_add_swap_right_iff_isStronglyRightAlternative`,
  `IsRightAlternative.iff_isStronglyRightAlternative_of_two_ne_zero`: invertible-`2` promotion and
  linearized associator equivalences.
- `NonAssocRing.CharTwoNonBolRightAlt.two_nsmul_eq_zero`,
  `NonAssocRing.CharTwoNonBolRightAlt.rightBolDefect_basis_eq`,
  `NonAssocRing.CharTwoNonBolRightAlt.rightBolDefect_basis_ne_zero`,
  `NonAssocRing.instIsRightAlternativeCharTwoNonBolRightAlt`,
  `NonAssocRing.not_isRightBolMagma_charTwoNonBolRightAlt`,
  `NonAssocRing.not_isStronglyRightAlternative_charTwoNonBolRightAlt`,
  `NonAssocRing.not_isLeftAlternative_charTwoNonBolRightAlt`,
  `NonAssocRing.not_isAlternative_charTwoNonBolRightAlt`: characteristic-`2` sharpness witness
  showing that `CharTwoNonBolRightAlt` is right alternative without satisfying the right Bol,
  strongly right alternative, left alternative, or alternative laws.

## References

- E. Kleinfeld, *Right alternative rings*, Proc. Amer. Math. Soc. **4** (1953), 939–944,
  `doi:10.1090/S0002-9939-1953-0059268-3`.
- E. Kleinfeld, *Simple alternative rings*, Ann. of Math. (2) **58** (1953), 544–547,
  `doi:10.2307/1969753`.
- I. M. Mikheev, *On right nilpotency in right alternative rings*, Algebra i Logika **8** (1969),
  357–364.
- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Pure and Applied Mathematics,
  Academic Press, New York, 1966.
- K. A. Zhevlakov, A. M. Slin'ko, I. P. Shestakov, and A. I. Shirshov, *Rings That Are Nearly
  Associative*, Pure and Applied Mathematics, Academic Press, New York, 1982, Chapter 16.
* Daniyar Kozybaev, Ualbai Umirbaev, Viktor Zhelyabin, *Some examples of nonassociative
  coalgebras and supercoalgebras*, arXiv:2111.13765 (2022) (source licensed under CC BY 4.0).

## Tags

right alternative ring, right Bol identity, right Moufang identity, Teichmüller identity
-/

public section

namespace PaperLib

/-! ### 1. Right Bol defect and Teichmüller's associator identity -/

namespace NonAssocRing

section DefectAndTeichmuller

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- The *right Bol defect* (or *right Moufang defect*) `((x * y) * z) * y - x * ((y * z) * y)`
measuring failure of the right Bol identity in a nonassociative ring `A`. -/
def rightBolDefect (x y z : A) : A := ((x * y) * z) * y - x * ((y * z) * y)

/-- Definitional unfolding of `PaperLib.NonAssocRing.rightBolDefect`. -/
theorem rightBolDefect_def (x y z : A) :
    rightBolDefect x y z = ((x * y) * z) * y - x * ((y * z) * y) := (rfl)

/-- Evaluation of `PaperLib.NonAssocRing.rightBolDefect` as a difference of products. -/
theorem rightBolDefect_apply (x y z : A) :
    rightBolDefect x y z = ((x * y) * z) * y - x * ((y * z) * y) := (rfl)

/-- `rightBolDefect x y z` vanishes if and only if `((x * y) * z) * y = x * ((y * z) * y)`. -/
theorem rightBolDefect_eq_zero_iff {x y z : A} :
    rightBolDefect x y z = 0 ↔ ((x * y) * z) * y = x * ((y * z) * y) := by
  rw [rightBolDefect_apply, sub_eq_zero]

/-- A nonassociative ring `A` is a right Bol magma if and only if `rightBolDefect x y z = 0` for
all `x, y, z : A`. -/
theorem isRightBolMagma_iff_rightBolDefect_eq_zero :
    IsRightBolMagma A ↔ ∀ x y z : A, rightBolDefect x y z = 0 := by
  simp only [isRightBolMagma_iff, rightBolDefect_apply, sub_eq_zero]

/-- Associator decomposition `rightBolDefect x y z = [x, y * z, y] + [x, y, z] * y`. -/
theorem rightBolDefect_eq_associator (x y z : A) :
    rightBolDefect x y z = associator x (y * z) y + associator x y z * y := by
  rw [rightBolDefect_apply, associator_apply, associator_apply, sub_mul]
  abel

/-- **Teichmüller's four-term associator identity** in any non-unital, nonassociative ring:
`[w * x, y, z] - [w, x * y, z] + [w, x, y * z] = w * [x, y, z] + [w, x, y] * z`. -/
theorem teichmuller_associator (w x y z : A) :
    associator (w * x) y z - associator w (x * y) z + associator w x (y * z) =
      w * associator x y z + associator w x y * z := by
  rw [← sub_zero (w * associator x y z + associator w x y * z), ← associator_cocycle w x y z]
  abel

end DefectAndTeichmuller

end NonAssocRing

/-! ### 2. Kleinfeld–ZSSS two-torsion right Moufang theorem and linearized equivalences -/

namespace IsRightAlternative

section TwoTorsion

variable {A : Type*} [NonUnitalNonAssocRing A] [_root_.IsRightAlternative A]

/-- In a right alternative ring, `[x, z, y * y] = [x, z * y, y] + [x, z, y] * y`. -/
theorem associator_mul_right_sq (x y z : A) :
    associator x z (y * y) = associator x (z * y) y + associator x z y * y := by
  have h := NonAssocRing.teichmuller_associator x z y y
  rw [associator_self_right, associator_self_right, zero_sub, mul_zero, zero_add] at h
  rw [← add_zero (associator x (z * y) y + associator x z y * y), ← sub_eq_zero.mpr h]
  abel

/-- **Kleinfeld–ZSSS two-torsion right Moufang theorem**: in any (not necessarily unital) right
alternative ring `A`, twice the right Bol defect vanishes (`2 • rightBolDefect x y z = 0`). -/
theorem two_nsmul_rightBolDefect_eq_zero (x y z : A) :
    2 • NonAssocRing.rightBolDefect x y z = 0 := by
  -- Step 1: Apply Teichmüller's identity to `(x, y, y, z)` and use right skew-symmetry.
  have h1 := sub_eq_zero.mpr (NonAssocRing.teichmuller_associator x y y z)
  rw [associator_swap_right (x * y) z y, associator_swap_right x z (y * y),
    associator_swap_right x (y * z) y, associator_swap_right y z y, associator_self_right,
    associator_mul_right_sq x y z, associator_swap_right x y z, mul_neg, neg_mul, zero_mul] at h1
  -- Step 2: Apply Teichmüller's identity to `(x, y, z, y)` and combine with Step 1.
  have h2 := sub_eq_zero.mpr (NonAssocRing.teichmuller_associator x y z y)
  rw [associator_swap_right x (z * y) y] at h2
  have h12 := (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
  rw [NonAssocRing.rightBolDefect_eq_associator, two_nsmul, ← neg_eq_zero, ← h12]
  abel

/-- Characteristic-free twice-multiplied right Bol identity in a right alternative ring:
`2 • (((x * y) * z) * y) = 2 • (x * ((y * z) * y))`. -/
theorem two_nsmul_mul_right_bol (x y z : A) :
    2 • (((x * y) * z) * y) = 2 • (x * ((y * z) * y)) := by
  rw [← sub_eq_zero, ← smul_sub, ← NonAssocRing.rightBolDefect_apply,
    two_nsmul_rightBolDefect_eq_zero]

/-- In a `2`-torsion-free right alternative ring, `((x * y) * z) * y = x * ((y * z) * y)`. -/
theorem right_bol_of_two_nsmul_eq_zero (h2 : ∀ a : A, 2 • a = 0 → a = 0) (x y z : A) :
    ((x * y) * z) * y = x * ((y * z) * y) :=
  NonAssocRing.rightBolDefect_eq_zero_iff.mp (h2 _ (two_nsmul_rightBolDefect_eq_zero x y z))

/-- Every `2`-torsion-free right alternative ring is a right Bol magma. -/
theorem isRightBolMagma_of_two_nsmul_eq_zero (h2 : ∀ a : A, 2 • a = 0 → a = 0) :
    IsRightBolMagma A := ⟨right_bol_of_two_nsmul_eq_zero h2⟩

/-- Every `2`-torsion-free right alternative ring is strongly right alternative. -/
theorem isStronglyRightAlternative_of_two_nsmul_eq_zero (h2 : ∀ a : A, 2 • a = 0 → a = 0) :
    IsStronglyRightAlternative A :=
  { ‹_root_.IsRightAlternative A›, isRightBolMagma_of_two_nsmul_eq_zero h2 with }

end TwoTorsion

section ScalarCorollaries

private lemma eq_zero_of_two_nsmul_eq_zero_of_invertible (R : Type*) {A : Type*}
    [Semiring R] [AddCommMonoid A] [Module R A] [Invertible (2 : R)] {a : A}
    (ha : 2 • a = 0) : a = 0 := by
  have h2 : (2 : R) • a = 0 := by rwa [ofNat_smul_eq_nsmul]
  calc
    a = ⅟(2 : R) • (2 : R) • a := (invOf_smul_smul (2 : R) a).symm
    _ = 0 := by rw [h2, smul_zero]

private lemma eq_zero_of_two_nsmul_eq_zero_of_two_ne_zero {K A : Type*}
    [Field K] [AddCommMonoid A] [Module K A] (h2 : (2 : K) ≠ 0) {a : A}
    (ha : 2 • a = 0) : a = 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  exact eq_zero_of_two_nsmul_eq_zero_of_invertible K ha

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- Every right alternative `R`-module ring with `Invertible (2 : R)` is strongly right
alternative. -/
theorem isStronglyRightAlternative_of_invertible_two (R : Type*) [Semiring R] [Module R A]
    [Invertible (2 : R)] [_root_.IsRightAlternative A] : IsStronglyRightAlternative A :=
  isStronglyRightAlternative_of_two_nsmul_eq_zero
    fun _ ha ↦ eq_zero_of_two_nsmul_eq_zero_of_invertible R ha

/-- Every right alternative algebra over a field `K` with `(2 : K) ≠ 0` is strongly right
alternative. -/
theorem isStronglyRightAlternative_of_two_ne_zero {K : Type*} [Field K] [Module K A]
    (h2 : (2 : K) ≠ 0) [_root_.IsRightAlternative A] : IsStronglyRightAlternative A :=
  isStronglyRightAlternative_of_two_nsmul_eq_zero
    fun _ ha ↦ eq_zero_of_two_nsmul_eq_zero_of_two_ne_zero h2 ha

/-- In a `2`-torsion-free nonassociative ring `A`, right alternativity is equivalent to the
polarized associator law `[x, y, z] + [x, z, y] = 0`. -/
theorem iff_associator_add_swap_right_of_two_nsmul_eq_zero
    (h2 : ∀ a : A, 2 • a = 0 → a = 0) :
    _root_.IsRightAlternative A ↔ ∀ x y z : A, associator x y z + associator x z y = 0 := by
  refine ⟨fun h x y z ↦ @associator_add_swap_right A _ h x y z, fun h ↦ ?_⟩
  rw [isRightAlternative_iff_associator_eq_zero]
  exact fun x y ↦ h2 _ ((two_nsmul (associator x y y)).trans (h x y y))

/-- In a `2`-torsion-free nonassociative ring `A`, `[x, y, z] + [x, z, y] = 0` is equivalent to
strong right alternativity. -/
theorem associator_add_swap_right_iff_of_two_nsmul_eq_zero
    (h2 : ∀ a : A, 2 • a = 0 → a = 0) :
    (∀ x y z : A, associator x y z + associator x z y = 0) ↔ IsStronglyRightAlternative A := by
  rw [← iff_associator_add_swap_right_of_two_nsmul_eq_zero h2]
  exact ⟨fun h ↦ @isStronglyRightAlternative_of_two_nsmul_eq_zero A _ h h2,
    fun h ↦ h.toIsRightAlternative⟩

/-- Over a field `K` with `(2 : K) ≠ 0`, the polarized associator law `[x, y, z] + [x, z, y] = 0`
on a nonassociative `K`-algebra `A` is equivalent to strong right alternativity. -/
theorem associator_add_swap_right_iff_isStronglyRightAlternative {K : Type*} [Field K]
    [Module K A] (h2 : (2 : K) ≠ 0) :
    (∀ x y z : A, associator x y z + associator x z y = 0) ↔ IsStronglyRightAlternative A :=
  associator_add_swap_right_iff_of_two_nsmul_eq_zero
    fun _ ha ↦ eq_zero_of_two_nsmul_eq_zero_of_two_ne_zero h2 ha

/-- Over a field `K` with `(2 : K) ≠ 0`, right alternativity and strong right alternativity are
equivalent on any nonassociative `K`-algebra `A`. -/
theorem iff_isStronglyRightAlternative_of_two_ne_zero {K : Type*} [Field K] [Module K A]
    (h2 : (2 : K) ≠ 0) : _root_.IsRightAlternative A ↔ IsStronglyRightAlternative A :=
  ⟨fun h ↦ @isStronglyRightAlternative_of_two_ne_zero A _ K _ _ h2 h,
    fun h ↦ h.toIsRightAlternative⟩

end ScalarCorollaries

end IsRightAlternative

/-! ### 3. Characteristic-2 counterexample to the right Bol identity -/

namespace NonAssocRing

/-- Explicit `10`-dimensional non-unital `ZMod 2`-algebra of Mikheev type with basis `e₀, …, e₉`
and nonzero products `e₁ * e₂ = e₃`, `e₀ * e₁ = e₄`, `e₀ * e₂ = e₅`, `e₄ * e₂ = e₆`,
`e₅ * e₁ = e₆`, `e₆ * e₁ = e₇`, `e₄ * e₃ = e₇`, `e₅ * e₈ = e₇`, `e₀ * e₉ = e₇`, `e₁ * e₁ = e₈`,
`e₁ * e₃ = e₉`, and `e₈ * e₂ = e₉`: right alternative over `ZMod 2`, yet not right Bol since
`((e₀ * e₁) * e₂) * e₁ = e₇ ≠ 0 = e₀ * ((e₁ * e₂) * e₁)`. -/
@[ext]
structure CharTwoNonBolRightAlt where
  /-- Underlying `10`-tuple of coordinates in `ZMod 2`. -/
  toFun : Fin 10 → ZMod 2

namespace CharTwoNonBolRightAlt

/-- Zero element of `CharTwoNonBolRightAlt`. -/
instance instZero : Zero CharTwoNonBolRightAlt := ⟨⟨0⟩⟩

/-- Coordinate evaluation of `0 : CharTwoNonBolRightAlt`. -/
@[simp, grind =]
theorem zero_toFun (i : Fin 10) : (0 : CharTwoNonBolRightAlt).toFun i = 0 := (rfl)

/-- Default inhabited witness `0` on `CharTwoNonBolRightAlt`. -/
instance instInhabited : Inhabited CharTwoNonBolRightAlt := ⟨0⟩

/-- Coordinatewise addition on `CharTwoNonBolRightAlt`. -/
instance instAdd : Add CharTwoNonBolRightAlt := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩

/-- Coordinate evaluation of a sum in `CharTwoNonBolRightAlt`. -/
@[simp, grind =]
theorem add_toFun (x y : CharTwoNonBolRightAlt) (i : Fin 10) :
    (x + y).toFun i = x.toFun i + y.toFun i := (rfl)

/-- Coordinatewise negation on `CharTwoNonBolRightAlt`. -/
instance instNeg : Neg CharTwoNonBolRightAlt := ⟨fun x ↦ ⟨-x.toFun⟩⟩

/-- Coordinate evaluation of a negation in `CharTwoNonBolRightAlt`. -/
@[simp, grind =]
theorem neg_toFun (x : CharTwoNonBolRightAlt) (i : Fin 10) : (-x).toFun i = -x.toFun i := (rfl)

/-- Coordinatewise subtraction on `CharTwoNonBolRightAlt`. -/
instance instSub : Sub CharTwoNonBolRightAlt := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩

/-- Coordinate evaluation of a difference in `CharTwoNonBolRightAlt`. -/
@[simp, grind =]
theorem sub_toFun (x y : CharTwoNonBolRightAlt) (i : Fin 10) :
    (x - y).toFun i = x.toFun i - y.toFun i := (rfl)

/-- Coordinatewise scalar multiplication on `CharTwoNonBolRightAlt`. -/
instance instSMul {S : Type*} [SMul S (ZMod 2)] : SMul S CharTwoNonBolRightAlt :=
  ⟨fun s x ↦ ⟨s • x.toFun⟩⟩

/-- Coordinate evaluation of scalar multiplication on `CharTwoNonBolRightAlt`. -/
@[simp, grind =]
theorem smul_toFun {S : Type*} [SMul S (ZMod 2)] (s : S) (x : CharTwoNonBolRightAlt)
    (i : Fin 10) : (s • x).toFun i = s • x.toFun i := (rfl)

/-- Bilinear nonassociative multiplication on `CharTwoNonBolRightAlt`. -/
instance instMul : Mul CharTwoNonBolRightAlt where
  mul x y := ⟨fun i ↦
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => x.toFun 1 * y.toFun 2
    | ⟨4, _⟩ => x.toFun 0 * y.toFun 1
    | ⟨5, _⟩ => x.toFun 0 * y.toFun 2
    | ⟨6, _⟩ => x.toFun 4 * y.toFun 2 + x.toFun 5 * y.toFun 1
    | ⟨7, _⟩ => x.toFun 6 * y.toFun 1 + x.toFun 4 * y.toFun 3 +
        x.toFun 5 * y.toFun 8 + x.toFun 0 * y.toFun 9
    | ⟨8, _⟩ => x.toFun 1 * y.toFun 1
    | ⟨9, _⟩ => x.toFun 1 * y.toFun 3 + x.toFun 8 * y.toFun 2⟩

/-- Coordinate evaluation of multiplication in `CharTwoNonBolRightAlt`. -/
theorem mul_toFun (x y : CharTwoNonBolRightAlt) (i : Fin 10) :
    (x * y).toFun i =
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => x.toFun 1 * y.toFun 2
      | ⟨4, _⟩ => x.toFun 0 * y.toFun 1
      | ⟨5, _⟩ => x.toFun 0 * y.toFun 2
      | ⟨6, _⟩ => x.toFun 4 * y.toFun 2 + x.toFun 5 * y.toFun 1
      | ⟨7, _⟩ => x.toFun 6 * y.toFun 1 + x.toFun 4 * y.toFun 3 +
          x.toFun 5 * y.toFun 8 + x.toFun 0 * y.toFun 9
      | ⟨8, _⟩ => x.toFun 1 * y.toFun 1
      | ⟨9, _⟩ => x.toFun 1 * y.toFun 3 + x.toFun 8 * y.toFun 2 := (rfl)

/-- Coordinatewise `AddCommGroup` structure on `CharTwoNonBolRightAlt`. -/
instance instAddCommGroup : AddCommGroup CharTwoNonBolRightAlt :=
  Function.Injective.addCommGroup toFun (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Coordinatewise `Module` structure on `CharTwoNonBolRightAlt`. -/
instance instModule {S : Type*} [Semiring S] [Module S (ZMod 2)] :
    Module S CharTwoNonBolRightAlt :=
  Function.Injective.module S ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h) fun _ _ ↦ rfl

/-- `CharTwoNonBolRightAlt` is a non-unital, nonassociative ring. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing CharTwoNonBolRightAlt where
  __ := instAddCommGroup
  left_distrib x y z := by
    ext i; fin_cases i <;> simp only [add_toFun, mul_toFun] <;> ring1
  right_distrib x y z := by
    ext i; fin_cases i <;> simp only [add_toFun, mul_toFun] <;> ring1
  zero_mul x := by
    ext i; fin_cases i <;> simp only [zero_toFun, mul_toFun] <;> ring1
  mul_zero x := by
    ext i; fin_cases i <;> simp only [zero_toFun, mul_toFun] <;> ring1

/-- Left `ZMod 2`-scalar tower compatibility on `CharTwoNonBolRightAlt`. -/
instance instIsScalarTower :
    IsScalarTower (ZMod 2) CharTwoNonBolRightAlt CharTwoNonBolRightAlt where
  smul_assoc r x y := by
    ext i
    fin_cases i <;> simp only [smul_eq_mul, smul_toFun, mul_toFun] <;> ring1

/-- Right `ZMod 2`-scalar commutativity on `CharTwoNonBolRightAlt`. -/
instance instSMulCommClass :
    SMulCommClass (ZMod 2) CharTwoNonBolRightAlt CharTwoNonBolRightAlt where
  smul_comm r x y := by
    ext i
    fin_cases i <;> simp only [smul_eq_mul, smul_toFun, mul_toFun] <;> ring1

/-- Coordinate `ZMod 2`-linear equivalence `CharTwoNonBolRightAlt ≃ₗ[ZMod 2] (Fin 10 → ZMod 2)`. -/
def linearEquivPi : CharTwoNonBolRightAlt ≃ₗ[ZMod 2] (Fin 10 → ZMod 2) where
  toFun := toFun
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `CharTwoNonBolRightAlt.linearEquivPi`. -/
@[simp, grind =]
theorem linearEquivPi_apply (x : CharTwoNonBolRightAlt) : linearEquivPi x = x.toFun := (rfl)

/-- Inverse evaluation of `CharTwoNonBolRightAlt.linearEquivPi`. -/
@[simp, grind =]
theorem linearEquivPi_symm_apply (f : Fin 10 → ZMod 2) : linearEquivPi.symm f = ⟨f⟩ := (rfl)

/-- The `i`-th standard basis vector `eᵢ` of `CharTwoNonBolRightAlt`. -/
def basis (i : Fin 10) : CharTwoNonBolRightAlt := ⟨Pi.single i 1⟩

/-- Definitional unfolding of `CharTwoNonBolRightAlt.basis`. -/
theorem basis_def (i : Fin 10) : basis i = ⟨Pi.single i 1⟩ := (rfl)

/-- Coordinate evaluation of `CharTwoNonBolRightAlt.basis`. -/
@[simp, grind =]
theorem basis_toFun (i j : Fin 10) :
    (basis i).toFun j = (Pi.single i (1 : ZMod 2) : Fin 10 → ZMod 2) j := (rfl)

/-- Every element of `CharTwoNonBolRightAlt` is annihilated by `2` (`2 • x = 0`). -/
@[simp]
theorem two_nsmul_eq_zero (x : CharTwoNonBolRightAlt) : 2 • x = 0 := by
  ext i
  rw [smul_toFun, zero_toFun, ← Nat.cast_smul_eq_nsmul (ZMod 2), smul_eq_mul,
    ZMod.natCast_self 2, zero_mul]

/-- The right Bol defect at `(e₀, e₁, e₂)` in `CharTwoNonBolRightAlt` equals `e₇`. -/
theorem rightBolDefect_basis_eq :
    rightBolDefect (basis 0) (basis 1) (basis 2) = basis 7 := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rightBolDefect_apply,
      sub_toFun, mul_toFun, basis_toFun, Pi.single_eq_same, mul_one, ne_eq, Fin.reduceEq,
      not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, sub_zero]

/-- The right Bol defect at `(e₀, e₁, e₂)` in `CharTwoNonBolRightAlt` is nonzero (equal to `e₇`). -/
theorem rightBolDefect_basis_ne_zero :
    rightBolDefect (basis 0) (basis 1) (basis 2) ≠ 0 := by
  rw [rightBolDefect_basis_eq]
  intro h
  have h7 := congrArg (fun w : CharTwoNonBolRightAlt ↦ w.toFun 7) h
  simp only [basis_toFun, Pi.single_eq_same, zero_toFun, one_ne_zero] at h7

end CharTwoNonBolRightAlt

/-- `CharTwoNonBolRightAlt` is a right alternative ring (`(x * y) * y = x * (y * y)`). -/
instance instIsRightAlternativeCharTwoNonBolRightAlt :
    _root_.IsRightAlternative CharTwoNonBolRightAlt where
  right_alt x y := by
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    ext i
    fin_cases i <;> simp only [CharTwoNonBolRightAlt.mul_toFun] <;> try ring1
    calc
      x.toFun 0 * y.toFun 1 * y.toFun 2 + x.toFun 0 * y.toFun 2 * y.toFun 1 =
          (2 : ZMod 2) * (x.toFun 0 * y.toFun 1 * y.toFun 2) := by ring1
      _ = 0 := by rw [htwo, zero_mul]
      _ = x.toFun 4 * 0 + x.toFun 5 * 0 := by ring1

/-- `CharTwoNonBolRightAlt` does not satisfy the right Bol identity. -/
theorem not_isRightBolMagma_charTwoNonBolRightAlt :
    ¬ IsRightBolMagma CharTwoNonBolRightAlt := by
  rw [isRightBolMagma_iff_rightBolDefect_eq_zero]
  exact fun h ↦ CharTwoNonBolRightAlt.rightBolDefect_basis_ne_zero (h _ _ _)

/-- `CharTwoNonBolRightAlt` is not strongly right alternative, demonstrating sharpness of
`(2 : K) ≠ 0` in `PaperLib.IsRightAlternative.isStronglyRightAlternative_of_two_ne_zero`. -/
theorem not_isStronglyRightAlternative_charTwoNonBolRightAlt :
    ¬ IsStronglyRightAlternative CharTwoNonBolRightAlt :=
  fun h ↦ not_isRightBolMagma_charTwoNonBolRightAlt h.toIsRightBolMagma

/-- `CharTwoNonBolRightAlt` is not left alternative (`((e₀ + e₁) * (e₀ + e₁)) * e₂ ≠
(e₀ + e₁) * ((e₀ + e₁) * e₂)` at coordinate `6`). -/
theorem not_isLeftAlternative_charTwoNonBolRightAlt :
    ¬ IsLeftAlternative CharTwoNonBolRightAlt := by
  intro h
  have h6 := congrArg (fun w : CharTwoNonBolRightAlt ↦ w.toFun 6)
    (h.left_alt (CharTwoNonBolRightAlt.basis 0 + CharTwoNonBolRightAlt.basis 1)
      (CharTwoNonBolRightAlt.basis 2))
  simp only [Fin.isValue, CharTwoNonBolRightAlt.mul_toFun, CharTwoNonBolRightAlt.add_toFun,
    CharTwoNonBolRightAlt.basis_toFun, Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
    Pi.single_eq_of_ne, add_zero, one_ne_zero, zero_add, mul_one, Fin.reduceEq, mul_zero] at h6

/-- `CharTwoNonBolRightAlt` is right alternative without being alternative. -/
theorem not_isAlternative_charTwoNonBolRightAlt :
    ¬ IsAlternative CharTwoNonBolRightAlt :=
  fun h ↦ not_isLeftAlternative_charTwoNonBolRightAlt h.toIsLeftAlternative

end NonAssocRing

end PaperLib

end
