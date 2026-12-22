module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Involution Elements and Rings with the Involution Property

This module defines ring-theoretic involution elements (`Ring.IsInvolutionElem v`, `v ^ 2 = 1`),
involution decompositions (`Ring.HasInvolutionDecomp x`, `x = u + v` with `IsUnit u` and
`IsInvolutionElem v`), and rings with the involution property (`Ring.HasInvolutionProperty R`),
alongside transfer results under ring homomorphisms, equivalences, opposite rings, and products,
the positive criterion for division rings with `2 ≠ 0` (including `ℚ` and `ZMod p` for odd primes
`p`), and counterexamples showing that `ZMod 2` and `ℤ` fail the involution property.

## Main declarations

* `Ring.IsInvolutionElem`, `Ring.isInvolutionElem_def`, `Ring.isInvolutionElem_iff`,
  `Ring.IsInvolutionElem.isUnit`, `Ring.IsInvolutionElem.inv_eq`,
  `Ring.isInvolutionElem_iff_eq_one_or_eq_neg_one`.
* `Ring.HasInvolutionDecomp`, `Ring.hasInvolutionDecomp_def`, `Ring.hasInvolutionDecomp_iff`,
  `Ring.hasInvolutionDecomp_iff_exists_isUnit_isUnit`, `Ring.hasInvolutionDecomp_iff_isUnit_sub`.
* `Ring.HasInvolutionProperty`, `Ring.hasInvolutionProperty_iff`,
  `Ring.HasInvolutionProperty.of_surjective`, `RingEquiv.hasInvolutionProperty_iff`,
  `Ring.instHasInvolutionPropertyProd`, `Ring.instHasInvolutionPropertyPi`,
  `Ring.instHasInvolutionPropertyMulOpposite`.
* `Ring.hasInvolutionProperty_of_two_ne_zero`, `Ring.hasInvolutionProperty_of_ringChar_ne_two`.
* `ZMod.hasInvolutionProperty_of_odd_prime`, `ZMod.not_hasInvolutionDecomp_one_two`,
  `ZMod.not_hasInvolutionProperty_two`, `Int.not_hasInvolutionDecomp_one`,
  `Int.not_hasInvolutionProperty`.

## References

* Valeriya Kirova, *Formal Matrix Rings with the Involution Property*, arXiv:2610.04709 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Ring

/-! ### 1. Involution Elements in Monoids and Rings -/

section InvolutionElem

variable {M : Type*} [Monoid M]

/-- An element `v` of a monoid `M` is an *involution* if `v ^ 2 = 1`. -/
def IsInvolutionElem (v : M) : Prop := v ^ 2 = 1

/-- Definitional unfolding of `Ring.IsInvolutionElem`. -/
theorem isInvolutionElem_def (v : M) : IsInvolutionElem v = (v ^ 2 = 1) := rfl

/-- Characterization of `Ring.IsInvolutionElem`. -/
@[grind =]
theorem isInvolutionElem_iff {v : M} : IsInvolutionElem v ↔ v ^ 2 = 1 := Iff.rfl

/-- Characterization of `Ring.IsInvolutionElem` as `v * v = 1`. -/
theorem isInvolutionElem_iff_mul_self {v : M} : IsInvolutionElem v ↔ v * v = 1 := by
  rw [isInvolutionElem_iff, sq]

/-- An involution `v` satisfies `v * v = 1`. -/
theorem IsInvolutionElem.mul_self {v : M} (hv : IsInvolutionElem v) : v * v = 1 :=
  isInvolutionElem_iff_mul_self.mp hv

/-- Every involution in a monoid is a unit with inverse equal to itself. -/
theorem IsInvolutionElem.isUnit {v : M} (hv : IsInvolutionElem v) : IsUnit v :=
  isUnit_iff_exists.mpr ⟨v, hv.mul_self, hv.mul_self⟩

/-- The underlying element of the inverse of an involution `v` as a unit is `v` itself. -/
theorem IsInvolutionElem.val_unit_inv {v : M} (hv : IsInvolutionElem v) :
    ((hv.isUnit.unit⁻¹ : Mˣ) : M) = v := by
  have hinv : hv.isUnit.unit⁻¹ = hv.isUnit.unit := by
    apply inv_eq_of_mul_eq_one_right
    ext
    exact hv.mul_self
  rw [hinv, IsUnit.unit_spec]

/-- In a group, an involution satisfies `v⁻¹ = v`. -/
theorem IsInvolutionElem.inv_eq {G : Type*} [Group G] {v : G} (hv : IsInvolutionElem v) :
    v⁻¹ = v :=
  inv_eq_of_mul_eq_one_right hv.mul_self

/-- `1` is an involution in every monoid. -/
@[simp]
theorem isInvolutionElem_one : IsInvolutionElem (1 : M) := one_pow 2

/-- `-1` is an involution in any monoid with distributive negation. -/
theorem isInvolutionElem_neg_one [HasDistribNeg M] : IsInvolutionElem (-1 : M) := by
  rw [isInvolutionElem_iff, sq, neg_mul_neg, mul_one]

/-- Negation preserves involutions when negation distributes over multiplication. -/
theorem IsInvolutionElem.neg [HasDistribNeg M] {v : M} (hv : IsInvolutionElem v) :
    IsInvolutionElem (-v) := by
  rw [isInvolutionElem_iff, sq, neg_mul_neg, ← sq]
  exact hv

/-- Negating an element preserves `Ring.IsInvolutionElem`. -/
@[simp]
theorem isInvolutionElem_neg_iff [HasDistribNeg M] {v : M} :
    IsInvolutionElem (-v) ↔ IsInvolutionElem v :=
  ⟨fun h ↦ neg_neg v ▸ h.neg, IsInvolutionElem.neg⟩

/-- Monoid homomorphisms preserve involutions. -/
theorem IsInvolutionElem.map {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    (f : F) {v : M} (hv : IsInvolutionElem v) : IsInvolutionElem (f v) := by
  rw [isInvolutionElem_iff, ← map_pow, hv, map_one]

end InvolutionElem

end Ring

namespace MulEquiv

/-- Multiplicative equivalences preserve and reflect involutions. -/
@[simp]
theorem isInvolutionElem_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) {v : M} :
    Ring.IsInvolutionElem (e v) ↔ Ring.IsInvolutionElem v :=
  ⟨fun h ↦ e.symm_apply_apply v ▸ h.map e.symm, fun h ↦ h.map e⟩

end MulEquiv

namespace RingEquiv

/-- Ring equivalences preserve and reflect involutions. -/
@[simp]
theorem isInvolutionElem_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) {v : R} :
    Ring.IsInvolutionElem (e v) ↔ Ring.IsInvolutionElem v :=
  e.toMulEquiv.isInvolutionElem_iff

end RingEquiv

namespace Ring

section InvolutionElemProdPi

variable {M : Type*} [Monoid M]

/-- An element of a product monoid is an involution iff both coordinates are involutions. -/
@[simp]
theorem isInvolutionElem_prod_iff {N : Type*} [Monoid N] {x : M × N} :
    IsInvolutionElem x ↔ IsInvolutionElem x.1 ∧ IsInvolutionElem x.2 := by
  simp [isInvolutionElem_iff, Prod.ext_iff, sq]

/-- An element of a dependent product monoid is an involution iff every coordinate is an
involution. -/
@[simp]
theorem isInvolutionElem_pi_iff {ι : Type*} {F : ι → Type*} [∀ i, Monoid (F i)]
    {x : ∀ i, F i} : IsInvolutionElem x ↔ ∀ i, IsInvolutionElem (x i) := by
  simp [isInvolutionElem_iff, funext_iff]

/-- Opposite elements satisfy `IsInvolutionElem (MulOpposite.op v) ↔ IsInvolutionElem v`. -/
@[simp]
theorem isInvolutionElem_op_iff {v : M} :
    IsInvolutionElem (MulOpposite.op v) ↔ IsInvolutionElem v := by
  simp [isInvolutionElem_iff, ← MulOpposite.op_pow]

/-- In a ring without zero divisors, the only involutions are `1` and `-1`. -/
theorem isInvolutionElem_iff_eq_one_or_eq_neg_one {R : Type*} [Ring R] [NoZeroDivisors R]
    {v : R} : IsInvolutionElem v ↔ v = 1 ∨ v = -1 := by
  constructor
  · intro hv
    have hmul : (v - 1) * (v + 1) = 0 := by
      calc (v - 1) * (v + 1) = v * v + v * 1 - 1 * v - 1 * 1 := by
            rw [sub_mul, mul_add, mul_add, mul_one, one_mul, sub_eq_add_neg, add_assoc]
            abel
        _ = v ^ 2 - 1 := by rw [sq, mul_one, one_mul, mul_one]; abel
        _ = 0 := sub_eq_zero.mpr hv
    rcases mul_eq_zero.mp hmul with h1 | hm1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
  · rintro (rfl | rfl)
    · exact isInvolutionElem_one
    · exact isInvolutionElem_neg_one

end InvolutionElemProdPi

/-! ### 2. Involution Decompositions and Rings with the Involution Property -/

section InvolutionDecomp

variable {R : Type*} [Semiring R]

/-- An element `x` of a semiring `R` admits an *involution decomposition* if `x = u + v` for a unit
`u` and an involution `v`. -/
def HasInvolutionDecomp (x : R) : Prop :=
  ∃ u v : R, IsUnit u ∧ IsInvolutionElem v ∧ x = u + v

/-- Definitional unfolding of `Ring.HasInvolutionDecomp`. -/
theorem hasInvolutionDecomp_def (x : R) :
    HasInvolutionDecomp x = (∃ u v : R, IsUnit u ∧ IsInvolutionElem v ∧ x = u + v) := rfl

/-- Characterization of `Ring.HasInvolutionDecomp`. -/
@[grind =]
theorem hasInvolutionDecomp_iff {x : R} :
    HasInvolutionDecomp x ↔ ∃ u v : R, IsUnit u ∧ IsInvolutionElem v ∧ x = u + v := Iff.rfl

/-- Equivalent formulation explicitly requiring both `u` and `v` to be invertible with
`v ^ 2 = 1`. -/
theorem hasInvolutionDecomp_iff_exists_isUnit_isUnit {x : R} :
    HasInvolutionDecomp x ↔ ∃ u v : R, IsUnit u ∧ IsUnit v ∧ IsInvolutionElem v ∧ x = u + v :=
  ⟨fun ⟨u, v, hu, hv, hsum⟩ ↦ ⟨u, v, hu, hv.isUnit, hv, hsum⟩,
    fun ⟨u, v, hu, _, hv, hsum⟩ ↦ ⟨u, v, hu, hv, hsum⟩⟩

/-- In a ring, `x` admits an involution decomposition iff `x - v` is a unit for some involution
`v`. -/
theorem hasInvolutionDecomp_iff_isUnit_sub {S : Type*} [Ring S] {x : S} :
    HasInvolutionDecomp x ↔ ∃ v : S, IsInvolutionElem v ∧ IsUnit (x - v) := by
  refine ⟨fun ⟨u, v, hu, hv, hsum⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hu⟩ ↦ ⟨x - v, v, hu, hv, ?_⟩⟩
  · exact (eq_sub_of_add_eq hsum.symm).symm ▸ hu
  · exact (sub_add_cancel x v).symm

/-- Semiring homomorphisms preserve involution decompositions. -/
theorem HasInvolutionDecomp.map {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) {x : R} (hx : HasInvolutionDecomp x) : HasInvolutionDecomp (f x) := by
  rcases hx with ⟨u, v, hu, hv, rfl⟩
  exact ⟨f u, f v, hu.map f, hv.map f, map_add f u v⟩

end InvolutionDecomp

end Ring

namespace RingEquiv

/-- Ring equivalences preserve and reflect involution decompositions. -/
@[simp]
theorem hasInvolutionDecomp_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) {x : R} :
    Ring.HasInvolutionDecomp (e x) ↔ Ring.HasInvolutionDecomp x :=
  ⟨fun h ↦ e.symm_apply_apply x ▸ h.map e.symm, fun h ↦ h.map e⟩

end RingEquiv

namespace Ring

section InvolutionDecompNeg

variable {R : Type*} [Semiring R]

/-- Negation preserves `Ring.HasInvolutionDecomp`. -/
theorem HasInvolutionDecomp.neg {S : Type*} [Ring S] {x : S} (hx : HasInvolutionDecomp x) :
    HasInvolutionDecomp (-x) := by
  rcases hx with ⟨u, v, hu, hv, rfl⟩
  exact ⟨-u, -v, hu.neg, hv.neg, neg_add u v⟩

/-- `HasInvolutionDecomp (-x)` is equivalent to `HasInvolutionDecomp x`. -/
@[simp]
theorem hasInvolutionDecomp_neg_iff {S : Type*} [Ring S] {x : S} :
    HasInvolutionDecomp (-x) ↔ HasInvolutionDecomp x :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, HasInvolutionDecomp.neg⟩

private lemma isUnit_op_iff {a : R} : IsUnit (MulOpposite.op a) ↔ IsUnit a := by
  constructor
  · rintro ⟨⟨x, y, hxy, hyx⟩, hax⟩
    refine ⟨⟨a, y.unop, ?_, ?_⟩, rfl⟩
    · exact MulOpposite.op_inj.mp (by rw [MulOpposite.op_mul, MulOpposite.op_unop, ← hax, hyx,
        MulOpposite.op_one])
    · exact MulOpposite.op_inj.mp (by rw [MulOpposite.op_mul, MulOpposite.op_unop, ← hax, hxy,
        MulOpposite.op_one])
  · rintro ⟨⟨x, y, hxy, hyx⟩, rfl⟩
    exact ⟨⟨MulOpposite.op x, MulOpposite.op y,
      by rw [← MulOpposite.op_mul, hyx, MulOpposite.op_one],
      by rw [← MulOpposite.op_mul, hxy, MulOpposite.op_one]⟩, rfl⟩

/-- Opposite elements satisfy `HasInvolutionDecomp (MulOpposite.op x) ↔ HasInvolutionDecomp x`. -/
@[simp]
theorem hasInvolutionDecomp_op_iff {x : R} :
    HasInvolutionDecomp (MulOpposite.op x) ↔ HasInvolutionDecomp x := by
  refine ⟨fun ⟨u, v, hu, hv, hsum⟩ ↦ ?_, fun ⟨u, v, hu, hv, hsum⟩ ↦ ?_⟩
  · refine ⟨u.unop, v.unop, ?_, ?_, ?_⟩
    · exact isUnit_op_iff.mp (by simpa using hu)
    · rw [← isInvolutionElem_op_iff, MulOpposite.op_unop]; exact hv
    · exact MulOpposite.op_inj.mp (by simpa using hsum)
  · refine ⟨MulOpposite.op u, MulOpposite.op v, isUnit_op_iff.mpr hu,
      isInvolutionElem_op_iff.mpr hv, congrArg MulOpposite.op hsum⟩

end InvolutionDecompNeg

variable (R : Type*) [Semiring R] in
/-- A semiring `R` has the *involution property* if every element of `R` can be represented as the
sum of a unit and an involution. -/
class HasInvolutionProperty : Prop where
  /-- Every element of `R` is the sum of a unit and an involution. -/
  hasInvolutionDecomp : ∀ x : R, HasInvolutionDecomp x

section HasInvolutionPropertyAPI

/-- Characterization of `Ring.HasInvolutionProperty`. -/
@[grind =]
theorem hasInvolutionProperty_iff {R : Type*} [Semiring R] :
    HasInvolutionProperty R ↔ ∀ x : R, HasInvolutionDecomp x :=
  ⟨fun h ↦ h.hasInvolutionDecomp, fun h ↦ ⟨h⟩⟩

/-- Every element of a semiring with `HasInvolutionProperty` has an involution decomposition. -/
theorem hasInvolutionDecomp_of_hasInvolutionProperty {R : Type*} [Semiring R]
    [HasInvolutionProperty R] (x : R) : HasInvolutionDecomp x :=
  HasInvolutionProperty.hasInvolutionDecomp x

/-- Every subsingleton semiring has the involution property. -/
instance instHasInvolutionPropertyOfSubsingleton {R : Type*} [Semiring R] [Subsingleton R] :
    HasInvolutionProperty R where
  hasInvolutionDecomp _ :=
    ⟨0, 0, ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Surjective semiring homomorphisms preserve `Ring.HasInvolutionProperty`. -/
theorem HasInvolutionProperty.of_surjective {R S : Type*} [Semiring R] [Semiring S]
    [HasInvolutionProperty R] (f : R →+* S) (hf : Function.Surjective f) :
    HasInvolutionProperty S where
  hasInvolutionDecomp y := by
    obtain ⟨x, rfl⟩ := hf y
    exact (hasInvolutionDecomp_of_hasInvolutionProperty x).map f

end HasInvolutionPropertyAPI

end Ring

namespace RingEquiv

/-- Ring equivalences preserve and reflect `Ring.HasInvolutionProperty`. -/
theorem hasInvolutionProperty_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) : Ring.HasInvolutionProperty R ↔ Ring.HasInvolutionProperty S :=
  ⟨fun _ ↦ Ring.HasInvolutionProperty.of_surjective e.toRingHom e.surjective,
    fun _ ↦ Ring.HasInvolutionProperty.of_surjective e.symm.toRingHom e.symm.surjective⟩

end RingEquiv

namespace Ring

section HasInvolutionPropertyProdPi

/-- Binary products of semirings with the involution property have the involution property. -/
instance instHasInvolutionPropertyProd {R S : Type*} [Semiring R] [Semiring S]
    [HasInvolutionProperty R] [HasInvolutionProperty S] : HasInvolutionProperty (R × S) where
  hasInvolutionDecomp x := by
    obtain ⟨u₁, v₁, hu₁, hv₁, hs₁⟩ := hasInvolutionDecomp_of_hasInvolutionProperty x.1
    obtain ⟨u₂, v₂, hu₂, hv₂, hs₂⟩ := hasInvolutionDecomp_of_hasInvolutionProperty x.2
    exact ⟨(u₁, u₂), (v₁, v₂), Prod.isUnit_iff.mpr ⟨hu₁, hu₂⟩,
      isInvolutionElem_prod_iff.mpr ⟨hv₁, hv₂⟩, Prod.ext hs₁ hs₂⟩

/-- `R × S` has the involution property iff both `R` and `S` do. -/
theorem hasInvolutionProperty_prod_iff {R S : Type*} [Semiring R] [Semiring S] :
    HasInvolutionProperty (R × S) ↔ HasInvolutionProperty R ∧ HasInvolutionProperty S :=
  ⟨fun _ ↦ ⟨HasInvolutionProperty.of_surjective (RingHom.fst R S) Prod.fst_surjective,
    HasInvolutionProperty.of_surjective (RingHom.snd R S) Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ instHasInvolutionPropertyProd⟩

/-- Arbitrary direct products of semirings with the involution property have the involution
property. -/
instance instHasInvolutionPropertyPi {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    [∀ i, HasInvolutionProperty (R i)] : HasInvolutionProperty (∀ i, R i) where
  hasInvolutionDecomp x := by
    choose u v hu hv hsum using fun i ↦ hasInvolutionDecomp_of_hasInvolutionProperty (x i)
    choose u' hu' using hu
    let uUnit : (∀ i, R i)ˣ :=
      ⟨u, fun i ↦ ↑(u' i)⁻¹,
        funext fun i ↦ by simp only [Pi.mul_apply, Pi.one_apply, ← hu' i, Units.mul_inv],
        funext fun i ↦ by simp only [Pi.mul_apply, Pi.one_apply, ← hu' i, Units.inv_mul]⟩
    exact ⟨u, v, ⟨uUnit, rfl⟩, isInvolutionElem_pi_iff.mpr hv, funext hsum⟩

/-- `∀ i, R i` has the involution property iff every factor `R i` does. -/
theorem hasInvolutionProperty_pi_iff {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)] :
    HasInvolutionProperty (∀ i, R i) ↔ ∀ i, HasInvolutionProperty (R i) := by
  refine ⟨fun _ i ↦ HasInvolutionProperty.of_surjective (Pi.evalRingHom R i) ?_,
    fun _ ↦ instHasInvolutionPropertyPi⟩
  exact Function.surjective_eval i

/-- Passing to the opposite semiring preserves the involution property. -/
instance instHasInvolutionPropertyMulOpposite {R : Type*} [Semiring R] [HasInvolutionProperty R] :
    HasInvolutionProperty Rᵐᵒᵖ where
  hasInvolutionDecomp x :=
    MulOpposite.op_unop x ▸
      hasInvolutionDecomp_op_iff.mpr (hasInvolutionDecomp_of_hasInvolutionProperty x.unop)

/-- `Rᵐᵒᵖ` has the involution property iff `R` does. -/
theorem hasInvolutionProperty_mulOpposite_iff {R : Type*} [Semiring R] :
    HasInvolutionProperty Rᵐᵒᵖ ↔ HasInvolutionProperty R :=
  ⟨fun _ ↦ ⟨fun x ↦ hasInvolutionDecomp_op_iff.mp
      (hasInvolutionDecomp_of_hasInvolutionProperty (MulOpposite.op x))⟩,
    fun _ ↦ instHasInvolutionPropertyMulOpposite⟩

end HasInvolutionPropertyProdPi

/-! ### 3. Division Rings with `2 ≠ 0` and Standard Examples -/

section DivisionRing

/-- Every division ring `D` in which `2 ≠ 0` has the involution property: `x = (x - 1) + 1` when
`x ≠ 1`, and `1 = 2 + (-1)`. -/
theorem hasInvolutionProperty_of_two_ne_zero {D : Type*} [DivisionRing D] (h2 : (2 : D) ≠ 0) :
    HasInvolutionProperty D where
  hasInvolutionDecomp x := by
    by_cases hx : x = 1
    · subst hx
      exact ⟨2, -1, Ne.isUnit h2, isInvolutionElem_neg_one, by norm_num⟩
    · exact ⟨x - 1, 1, Ne.isUnit (sub_ne_zero.mpr hx), isInvolutionElem_one,
        (sub_add_cancel x 1).symm⟩

/-- Every division ring `D` with `ringChar D ≠ 2` has the involution property. -/
theorem hasInvolutionProperty_of_ringChar_ne_two {D : Type*} [DivisionRing D]
    (hchar : ringChar D ≠ 2) : HasInvolutionProperty D := by
  apply hasInvolutionProperty_of_two_ne_zero
  intro h2
  have hdvd : ringChar D ∣ 2 := (ringChar.spec D 2).mp (by exact_mod_cast h2)
  rcases CharP.char_is_prime_or_zero D (ringChar D) with hprime | hzero
  · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hprime.ne_one h1
    · exact hchar h2'
  · rw [hzero, zero_dvd_iff] at hdvd
    omega

/-- `ℚ` has the involution property. -/
instance instHasInvolutionPropertyRat : HasInvolutionProperty ℚ :=
  hasInvolutionProperty_of_two_ne_zero (by norm_num)

end DivisionRing

end Ring

namespace ZMod

/-- For every odd prime `p`, the finite field `ZMod p` has the involution property. -/
theorem hasInvolutionProperty_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Ring.HasInvolutionProperty (ZMod p) := by
  apply Ring.hasInvolutionProperty_of_two_ne_zero
  intro h2
  have h2_nat : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2_nat
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · exact (Fact.out : Nat.Prime p).ne_one h1
  · exact hp h2'

/-- `ZMod 3` has the involution property. -/
instance instHasInvolutionPropertyThree : Ring.HasInvolutionProperty (ZMod 3) :=
  hasInvolutionProperty_of_odd_prime (by decide)

/-- In `ZMod 2`, `1` admits no involution decomposition (the only unit and involution is `1`,
and `1 + 1 = 0 ≠ 1`). -/
theorem not_hasInvolutionDecomp_one_two : ¬ Ring.HasInvolutionDecomp (1 : ZMod 2) := by
  rintro ⟨u, v, hu, hv, hsum⟩
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u with rfl | rfl
  · exact not_isUnit_zero hu
  · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) v with rfl | rfl
    · simp [Ring.isInvolutionElem_iff] at hv
    · revert hsum; decide

/-- `ZMod 2` does not have the involution property. -/
theorem not_hasInvolutionProperty_two : ¬ Ring.HasInvolutionProperty (ZMod 2) :=
  fun h ↦ not_hasInvolutionDecomp_one_two (h.hasInvolutionDecomp 1)

end ZMod

namespace Int

/-- In `ℤ`, `1` admits no involution decomposition (`±1 + ±1 ∈ {-2, 0, 2}`). -/
theorem not_hasInvolutionDecomp_one : ¬ Ring.HasInvolutionDecomp (1 : ℤ) := by
  rintro ⟨u, v, hu, hv, hsum⟩
  rw [Int.isUnit_iff] at hu
  rw [Ring.isInvolutionElem_iff_eq_one_or_eq_neg_one] at hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega

/-- `ℤ` does not have the involution property. -/
theorem not_hasInvolutionProperty : ¬ Ring.HasInvolutionProperty ℤ :=
  fun h ↦ not_hasInvolutionDecomp_one (h.hasInvolutionDecomp 1)

end Int
