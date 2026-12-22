module

public import PaperLib.NumberTheory.QuadraticForm.LipschitzQuaternion
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.Algebra.Quaternion.PureLie

/-!
# Pure Roots of Minus One and Axis-Angle Decomposition for Quaternions

This module develops the algebraic theory of pure quaternions, unit pure quaternions, general and
pure square roots of `-1`, the domain root-of-`-1` dichotomy, field zero-divisor criteria, and the
forward and converse axis-angle (polar/slice) decomposition for Hamilton quaternion algebras `ℍ[R]`
over commutative rings and algebraically closed fields (such as complex biquaternions `ℍ[ℂ]`):

1. **Pure quaternions, unit pure quaternions, and square roots of `-1`** (`Quaternion.IsPure`,
   `Quaternion.IsUnitPure`, `Quaternion.IsRootNegOne`, `Quaternion.IsPureRootNegOne`):
   characteristic-free equivalence `ξ.IsPureRootNegOne ↔ ξ.IsUnitPure`, closure under linear,
   conjugation, and functorial `mapRingHom`/`mapRingEquiv` operations, standard basis witnesses,
   and `[Nontrivial R]` positive and negative witnesses.
2. **Cayley–Hamilton identity, domain root dichotomy, and field zero-divisor criteria**:
   specialization of the universal quadratic Cayley–Hamilton identity to `ℍ[R]`, classification of
   square roots of `-1` over rings with no zero divisors and `2 ≠ 0` into central scalar roots and
   pure unit roots, and two-sided unit and zero-divisor characterizations via `Quaternion.normSq`
   over arbitrary fields.
3. **Forward and converse axis-angle decomposition** (`Quaternion.imModulus`, `Quaternion.axis`):
   slice arithmetic on `(A : ℍ[R]) + B • ξ` over arbitrary commutative rings, canonical axis-angle
   decomposition `q = q.re + q.imModulus • q.axis` over algebraically closed fields whenever
   `q.im.normSq ≠ 0`, and exact isotropic breakdown when `q.im.normSq = 0` and `q.im ≠ 0`.

## Main declarations

* `Quaternion.IsPure`, `Quaternion.IsUnitPure`, `Quaternion.IsRootNegOne`,
  `Quaternion.IsPureRootNegOne`: predicates on `ℍ[R]` for pure quaternions, unit pure quaternions,
  square roots of `-1`, and pure square roots of `-1`.
* `Quaternion.isPureRootNegOne_iff_isUnitPure`: over any commutative ring `R`, a quaternion is a
  pure square root of `-1` if and only if it is a pure quaternion of reduced norm `1`.
* `Quaternion.sq_sub_two_re_smul_add_normSq`, `Quaternion.sq_eq_two_re_smul_sub_normSq`:
  characteristic-free quadratic Cayley–Hamilton identities on `ℍ[R]`.
* `Quaternion.isRootNegOne_iff_exists_coe_or_isPureRootNegOne`,
  `Quaternion.isRootNegOne_iff_eq_coe_or_neg_coe_or_isPureRootNegOne`: dichotomy splitting square
  roots of `-1` in `ℍ[R]` into scalar roots of `-1` in `R` and pure square roots of `-1`.
* `Quaternion.isUnit_iff_normSq_ne_zero`, `Quaternion.normSq_eq_zero_iff_exists_mul_eq_zero`,
  `Quaternion.normSq_eq_zero_iff_exists_mul_left_eq_zero`: unit and zero-divisor criteria on
  `ℍ[K]` over an arbitrary field `K`.
* `Quaternion.imModulus`, `Quaternion.axis`, `Quaternion.eq_re_add_imModulus_smul_axis`,
  `Quaternion.exists_isPureRootNegOne_im_eq_smul`,
  `Quaternion.not_exists_isRootNegOne_im_eq_smul_of_normSq_im_eq_zero`: axis-angle decomposition
  over an algebraically closed field `K` on the non-isotropic locus `q.im.normSq ≠ 0` and its
  obstruction on the non-zero isotropic cone `q.im.normSq = 0 ∧ q.im ≠ 0`.
-/

public section

open scoped Quaternion

namespace Quaternion

/-! ### 1. Pure quaternions, unit pure quaternions, and square roots of `-1` -/

section PureAndRoots

variable {R : Type*} [CommRing R]

/-- A quaternion `q : ℍ[R]` is pure (purely imaginary) if its scalar part vanishes (`q.re = 0`). -/
def IsPure (q : ℍ[R]) : Prop :=
  q.re = 0

/-- Characterization of `Quaternion.IsPure` by `q.re = 0`. -/
@[simp, grind =]
theorem isPure_iff {q : ℍ[R]} : q.IsPure ↔ q.re = 0 :=
  Iff.rfl

/-- The scalar part of a pure quaternion vanishes. -/
theorem IsPure.re_eq_zero {q : ℍ[R]} (hq : q.IsPure) : q.re = 0 :=
  hq

/-- Every pure quaternion coincides with its imaginary projection `q.im`. -/
theorem IsPure.eq_im {q : ℍ[R]} (hq : q.IsPure) : q = q.im :=
  (QuaternionAlgebra.im_eq_self_iff.mpr hq).symm

/-- A quaternion `q : ℍ[R]` equals its imaginary part `q.im` if and only if `q` is pure. -/
theorem eq_im_iff_isPure {q : ℍ[R]} : q = q.im ↔ q.IsPure :=
  ⟨fun h ↦ by rw [h, isPure_iff, re_im], IsPure.eq_im⟩

/-- The imaginary part `q.im` of any quaternion `q : ℍ[R]` is pure. -/
theorem isPure_im (q : ℍ[R]) : q.im.IsPure :=
  re_im q

/-- The zero quaternion in `ℍ[R]` is pure. -/
theorem isPure_zero : (0 : ℍ[R]).IsPure :=
  re_zero

/-- Pure quaternions are closed under addition. -/
theorem IsPure.add {p q : ℍ[R]} (hp : p.IsPure) (hq : q.IsPure) : (p + q).IsPure := by
  rw [isPure_iff, re_add, hp.re_eq_zero, hq.re_eq_zero, add_zero]

/-- Pure quaternions are closed under negation. -/
theorem IsPure.neg {q : ℍ[R]} (hq : q.IsPure) : (-q).IsPure := by
  rw [isPure_iff, re_neg, hq.re_eq_zero, neg_zero]

/-- Pure quaternions are closed under subtraction. -/
theorem IsPure.sub {p q : ℍ[R]} (hp : p.IsPure) (hq : q.IsPure) : (p - q).IsPure := by
  rw [isPure_iff, re_sub, hp.re_eq_zero, hq.re_eq_zero, sub_self]

/-- Pure quaternions are closed under scalar multiplication by `R`. -/
theorem IsPure.smul {q : ℍ[R]} (r : R) (hq : q.IsPure) : (r • q).IsPure := by
  rw [isPure_iff, re_smul, hq.re_eq_zero, smul_zero]

/-- Pure quaternions are preserved by quaternion conjugation `star`. -/
theorem IsPure.star {q : ℍ[R]} (hq : q.IsPure) : (star q).IsPure := by
  rw [isPure_iff, re_star, hq.re_eq_zero]

/-- Over any commutative ring `R`, quaternion conjugation negates every pure quaternion. -/
theorem IsPure.star_eq_neg {q : ℍ[R]} (hq : q.IsPure) : Star.star q = -q :=
  QuaternionAlgebra.star_eq_neg_of_re_eq_zero hq

/-- Over any commutative ring `R`, every pure quaternion `q : ℍ[R]` satisfies
`q ^ 2 = -(q.normSq : ℍ[R])`. -/
theorem IsPure.sq_eq_neg_normSq {q : ℍ[R]} (hq : q.IsPure) : q ^ 2 = -(q.normSq : ℍ[R]) := by
  rw [normSq_eq_normForm]
  exact QuaternionAlgebra.sq_of_re_eq_zero hq

/-- The real part of the square of a pure quaternion `q : ℍ[R]` equals `-q.normSq`. -/
theorem IsPure.re_sq {q : ℍ[R]} (hq : q.IsPure) : (q ^ 2).re = -q.normSq := by
  rw [hq.sq_eq_neg_normSq, re_neg, re_coe]

/-- The reduced norm of a pure quaternion `q : ℍ[R]` is the sum of squares of its three imaginary
coordinates. -/
theorem IsPure.normSq_eq_imI_sq_add_imJ_sq_add_imK_sq {q : ℍ[R]} (hq : q.IsPure) :
    q.normSq = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [normSq_def', hq.re_eq_zero, zero_pow two_ne_zero, zero_add]

/-- Every pure quaternion `q : ℍ[R]` squares to the negative scalar sum of squares of its three
imaginary coordinates. -/
theorem IsPure.sq_eq_neg_sum_sq {q : ℍ[R]} (hq : q.IsPure) :
    q ^ 2 = -((q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 : R) : ℍ[R]) := by
  rw [hq.sq_eq_neg_normSq, hq.normSq_eq_imI_sq_add_imJ_sq_add_imK_sq]

/-- Coordinatewise ring homomorphisms `Quaternion.mapRingHom f` preserve pure quaternions. -/
theorem IsPure.mapRingHom {S : Type*} [CommRing S] (f : R →+* S) {q : ℍ[R]} (hq : q.IsPure) :
    (Quaternion.mapRingHom f q).IsPure := by
  rw [isPure_iff, re_mapRingHom, hq.re_eq_zero, map_zero]

/-- Coordinatewise ring equivalences `Quaternion.mapRingEquiv e` preserve and reflect pure
quaternions. -/
theorem isPure_mapRingEquiv_iff {S : Type*} [CommRing S] (e : R ≃+* S) {q : ℍ[R]} :
    (mapRingEquiv e q).IsPure ↔ q.IsPure := by
  rw [isPure_iff, isPure_iff, re_mapRingEquiv, map_eq_zero_iff e e.injective]

/-- The standard imaginary unit `basisI R` is pure. -/
theorem isPure_basisI : (basisI R).IsPure :=
  re_basisI

/-- The standard imaginary unit `basisJ R` is pure. -/
theorem isPure_basisJ : (basisJ R).IsPure :=
  re_basisJ

/-- The standard imaginary unit `basisK R` is pure. -/
theorem isPure_basisK : (basisK R).IsPure :=
  re_basisK

/-- Over any nontrivial commutative ring `R`, there exists a nonzero pure quaternion in `ℍ[R]`. -/
theorem exists_isPure [Nontrivial R] : ∃ q : ℍ[R], q ≠ 0 ∧ q.IsPure := by
  refine ⟨basisI R, fun h ↦ ?_, isPure_basisI⟩
  have h1 : (1 : R) = 0 := by simpa using congrArg QuaternionAlgebra.imI h
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, there exists a non-pure quaternion in `ℍ[R]`. -/
theorem exists_not_isPure [Nontrivial R] : ∃ q : ℍ[R], ¬ q.IsPure :=
  ⟨1, by simp⟩

/-- A quaternion `q : ℍ[R]` is a unit pure quaternion if `q.re = 0` and `q.normSq = 1`. -/
def IsUnitPure (q : ℍ[R]) : Prop :=
  q.re = 0 ∧ q.normSq = 1

/-- Characterization of `Quaternion.IsUnitPure` by `q.re = 0 ∧ q.normSq = 1`. -/
@[simp, grind =]
theorem isUnitPure_iff {q : ℍ[R]} : q.IsUnitPure ↔ q.re = 0 ∧ q.normSq = 1 :=
  Iff.rfl

/-- Every unit pure quaternion is pure. -/
theorem IsUnitPure.isPure {q : ℍ[R]} (hq : q.IsUnitPure) : q.IsPure :=
  hq.1

/-- Every unit pure quaternion has reduced norm `1`. -/
theorem IsUnitPure.normSq_eq_one {q : ℍ[R]} (hq : q.IsUnitPure) : q.normSq = 1 :=
  hq.2

/-- A quaternion `q : ℍ[R]` is unit pure if and only if it is pure and belongs to `unitary ℍ[R]`. -/
theorem isUnitPure_iff_isPure_and_mem_unitary {q : ℍ[R]} :
    q.IsUnitPure ↔ q.IsPure ∧ q ∈ unitary ℍ[R] := by
  rw [isUnitPure_iff, isPure_iff, mem_unitary_iff_normSq_eq_one]

/-- Every unit pure quaternion in `ℍ[R]` squares to `-1`. -/
theorem IsUnitPure.sq_eq_neg_one {q : ℍ[R]} (hq : q.IsUnitPure) : q ^ 2 = -1 := by
  rw [hq.isPure.sq_eq_neg_normSq, hq.normSq_eq_one, coe_one]

/-- Unit pure quaternions are closed under negation. -/
theorem IsUnitPure.neg {q : ℍ[R]} (hq : q.IsUnitPure) : (-q).IsUnitPure :=
  ⟨hq.isPure.neg, by rw [normSq_neg, hq.normSq_eq_one]⟩

/-- Unit pure quaternions are closed under quaternion conjugation `star`. -/
theorem IsUnitPure.star {q : ℍ[R]} (hq : q.IsUnitPure) : (star q).IsUnitPure :=
  ⟨hq.isPure.star, by rw [normSq_star, hq.normSq_eq_one]⟩

/-- Coordinatewise ring homomorphisms `Quaternion.mapRingHom f` preserve unit pure quaternions. -/
theorem IsUnitPure.mapRingHom {S : Type*} [CommRing S] (f : R →+* S) {q : ℍ[R]}
    (hq : q.IsUnitPure) : (Quaternion.mapRingHom f q).IsUnitPure :=
  ⟨hq.isPure.mapRingHom f, by rw [normSq_mapRingHom, hq.normSq_eq_one, map_one]⟩

/-- The standard imaginary unit `basisI R` is a unit pure quaternion. -/
theorem isUnitPure_basisI : (basisI R).IsUnitPure :=
  ⟨re_basisI, normSq_basisI⟩

/-- The standard imaginary unit `basisJ R` is a unit pure quaternion. -/
theorem isUnitPure_basisJ : (basisJ R).IsUnitPure :=
  ⟨re_basisJ, normSq_basisJ⟩

/-- The standard imaginary unit `basisK R` is a unit pure quaternion. -/
theorem isUnitPure_basisK : (basisK R).IsUnitPure :=
  ⟨re_basisK, normSq_basisK⟩

/-- Over any nontrivial commutative ring `R`, every unit pure quaternion is nonzero. -/
theorem IsUnitPure.ne_zero [Nontrivial R] {q : ℍ[R]} (hq : q.IsUnitPure) : q ≠ 0 := by
  intro h0
  have h1 : (0 : R) = 1 := by simpa [h0] using hq.normSq_eq_one
  exact zero_ne_one h1

/-- Over any nontrivial commutative ring `R`, there exists a nonzero unit pure quaternion. -/
theorem exists_isUnitPure [Nontrivial R] : ∃ q : ℍ[R], q ≠ 0 ∧ q.IsUnitPure :=
  ⟨basisI R, isUnitPure_basisI.ne_zero, isUnitPure_basisI⟩

/-- Over any nontrivial commutative ring `R`, there exists a quaternion that is not unit pure. -/
theorem exists_not_isUnitPure [Nontrivial R] : ∃ q : ℍ[R], ¬ q.IsUnitPure :=
  ⟨1, by simp⟩

/-- A quaternion `ξ : ℍ[R]` is a square root of `-1` if `ξ ^ 2 = -1`. -/
def IsRootNegOne (ξ : ℍ[R]) : Prop :=
  ξ ^ 2 = -1

/-- Characterization of `Quaternion.IsRootNegOne` by `ξ ^ 2 = -1`. -/
@[simp, grind =]
theorem isRootNegOne_iff {ξ : ℍ[R]} : ξ.IsRootNegOne ↔ ξ ^ 2 = -1 :=
  Iff.rfl

/-- Projection from `IsRootNegOne` to the identity `ξ ^ 2 = -1`. -/
theorem IsRootNegOne.sq_eq_neg_one {ξ : ℍ[R]} (hξ : ξ.IsRootNegOne) : ξ ^ 2 = -1 :=
  hξ

/-- Multiplicative form `ξ * ξ = -1` for any square root `ξ` of `-1` in `ℍ[R]`. -/
theorem IsRootNegOne.mul_self_eq_neg_one {ξ : ℍ[R]} (hξ : ξ.IsRootNegOne) : ξ * ξ = -1 := by
  rwa [← sq]

/-- Square roots of `-1` in `ℍ[R]` are closed under negation. -/
theorem IsRootNegOne.neg {ξ : ℍ[R]} (hξ : ξ.IsRootNegOne) : (-ξ).IsRootNegOne := by
  rw [isRootNegOne_iff, neg_sq, hξ.sq_eq_neg_one]

/-- Square roots of `-1` in `ℍ[R]` are closed under quaternion conjugation `star`. -/
theorem IsRootNegOne.star {ξ : ℍ[R]} (hξ : ξ.IsRootNegOne) : (star ξ).IsRootNegOne := by
  rw [isRootNegOne_iff, ← star_pow, hξ.sq_eq_neg_one, star_neg, star_one]

/-- Coordinatewise ring homomorphisms `Quaternion.mapRingHom f` preserve square roots of `-1`. -/
theorem IsRootNegOne.mapRingHom {S : Type*} [CommRing S] (f : R →+* S) {ξ : ℍ[R]}
    (hξ : ξ.IsRootNegOne) : (Quaternion.mapRingHom f ξ).IsRootNegOne := by
  rw [isRootNegOne_iff, ← map_pow, hξ.sq_eq_neg_one, map_neg, map_one]

/-- The standard imaginary unit `basisI R` is a square root of `-1`. -/
theorem isRootNegOne_basisI : (basisI R).IsRootNegOne :=
  basisI_sq

/-- The standard imaginary unit `basisJ R` is a square root of `-1`. -/
theorem isRootNegOne_basisJ : (basisJ R).IsRootNegOne :=
  basisJ_sq

/-- The standard imaginary unit `basisK R` is a square root of `-1`. -/
theorem isRootNegOne_basisK : (basisK R).IsRootNegOne :=
  basisK_sq

/-- Over any nontrivial commutative ring `R`, every square root of `-1` in `ℍ[R]` is nonzero. -/
theorem IsRootNegOne.ne_zero [Nontrivial R] {ξ : ℍ[R]} (hξ : ξ.IsRootNegOne) : ξ ≠ 0 := by
  intro h0
  have h1 : (0 : ℍ[R]) = -1 := by simpa [h0] using hξ.sq_eq_neg_one
  exact one_ne_zero (neg_eq_zero.mp (congrArg QuaternionAlgebra.re h1.symm))

/-- Over any nontrivial commutative ring `R`, there exists a nonzero square root of `-1` in
`ℍ[R]`. -/
theorem exists_isRootNegOne [Nontrivial R] : ∃ ξ : ℍ[R], ξ ≠ 0 ∧ ξ.IsRootNegOne :=
  ⟨basisI R, isRootNegOne_basisI.ne_zero, isRootNegOne_basisI⟩

/-- Over any nontrivial commutative ring `R`, there exists an element of `ℍ[R]` that is not a
square root of `-1`. -/
theorem exists_not_isRootNegOne [Nontrivial R] : ∃ ξ : ℍ[R], ¬ ξ.IsRootNegOne := by
  refine ⟨0, fun h ↦ ?_⟩
  exact h.ne_zero rfl

/-- A quaternion `ξ : ℍ[R]` is a pure square root of `-1` if `ξ.re = 0` and `ξ ^ 2 = -1`. -/
def IsPureRootNegOne (ξ : ℍ[R]) : Prop :=
  ξ.re = 0 ∧ ξ ^ 2 = -1

/-- Characterization of `Quaternion.IsPureRootNegOne` by `ξ.re = 0 ∧ ξ ^ 2 = -1`. -/
@[simp, grind =]
theorem isPureRootNegOne_iff {ξ : ℍ[R]} : ξ.IsPureRootNegOne ↔ ξ.re = 0 ∧ ξ ^ 2 = -1 :=
  Iff.rfl

/-- Every pure square root of `-1` is pure. -/
theorem IsPureRootNegOne.isPure {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) : ξ.IsPure :=
  hξ.1

/-- Every pure square root of `-1` is a square root of `-1`. -/
theorem IsPureRootNegOne.isRootNegOne {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) : ξ.IsRootNegOne :=
  hξ.2

/-- Every pure square root of `-1` satisfies `ξ ^ 2 = -1`. -/
theorem IsPureRootNegOne.sq_eq_neg_one {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) : ξ ^ 2 = -1 :=
  hξ.2

/-- Over any commutative ring `R`, a quaternion `ξ : ℍ[R]` is a pure square root of `-1` if and
only if it is a unit pure quaternion (`ξ.re = 0 ∧ ξ.normSq = 1`). -/
theorem isPureRootNegOne_iff_isUnitPure {ξ : ℍ[R]} : ξ.IsPureRootNegOne ↔ ξ.IsUnitPure := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, h.sq_eq_neg_one⟩⟩
  have hsq : -(ξ.normSq : ℍ[R]) = -((1 : R) : ℍ[R]) := by
    rw [← h.isPure.sq_eq_neg_normSq, h.sq_eq_neg_one, coe_one]
  exact coe_inj.mp (neg_inj.mp hsq)

/-- Every unit pure quaternion is a pure square root of `-1`. -/
theorem IsUnitPure.isPureRootNegOne {ξ : ℍ[R]} (hξ : ξ.IsUnitPure) : ξ.IsPureRootNegOne :=
  isPureRootNegOne_iff_isUnitPure.mpr hξ

/-- Every pure square root of `-1` is a unit pure quaternion. -/
theorem IsPureRootNegOne.isUnitPure {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) : ξ.IsUnitPure :=
  isPureRootNegOne_iff_isUnitPure.mp hξ

/-- Every pure square root of `-1` has reduced norm `1`. -/
theorem IsPureRootNegOne.normSq_eq_one {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) : ξ.normSq = 1 :=
  hξ.isUnitPure.normSq_eq_one

/-- A pure quaternion `ξ : ℍ[R]` is a pure square root of `-1` if and only if `ξ.normSq = 1`. -/
theorem IsPure.isPureRootNegOne_iff_normSq_eq_one {ξ : ℍ[R]} (hξ : ξ.IsPure) :
    ξ.IsPureRootNegOne ↔ ξ.normSq = 1 := by
  rw [isPureRootNegOne_iff_isUnitPure, isUnitPure_iff, and_iff_right hξ.re_eq_zero]

/-- Pure square roots of `-1` are closed under negation. -/
theorem IsPureRootNegOne.neg {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) : (-ξ).IsPureRootNegOne :=
  ⟨hξ.isPure.neg, hξ.isRootNegOne.neg⟩

/-- Pure square roots of `-1` are closed under quaternion conjugation `star`. -/
theorem IsPureRootNegOne.star {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) : (star ξ).IsPureRootNegOne :=
  ⟨hξ.isPure.star, hξ.isRootNegOne.star⟩

/-- Coordinatewise ring homomorphisms `Quaternion.mapRingHom f` preserve pure square roots of
`-1`. -/
theorem IsPureRootNegOne.mapRingHom {S : Type*} [CommRing S] (f : R →+* S) {ξ : ℍ[R]}
    (hξ : ξ.IsPureRootNegOne) : (Quaternion.mapRingHom f ξ).IsPureRootNegOne :=
  ⟨hξ.isPure.mapRingHom f, hξ.isRootNegOne.mapRingHom f⟩

/-- The standard imaginary unit `basisI R` is a pure square root of `-1`. -/
theorem isPureRootNegOne_basisI : (basisI R).IsPureRootNegOne :=
  isUnitPure_basisI.isPureRootNegOne

/-- The standard imaginary unit `basisJ R` is a pure square root of `-1`. -/
theorem isPureRootNegOne_basisJ : (basisJ R).IsPureRootNegOne :=
  isUnitPure_basisJ.isPureRootNegOne

/-- The standard imaginary unit `basisK R` is a pure square root of `-1`. -/
theorem isPureRootNegOne_basisK : (basisK R).IsPureRootNegOne :=
  isUnitPure_basisK.isPureRootNegOne

/-- Over any nontrivial commutative ring `R`, every pure square root of `-1` is nonzero. -/
theorem IsPureRootNegOne.ne_zero [Nontrivial R] {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) : ξ ≠ 0 :=
  hξ.isRootNegOne.ne_zero

/-- Over any nontrivial commutative ring `R`, there exists a nonzero pure square root of `-1` in
`ℍ[R]`. -/
theorem exists_isPureRootNegOne [Nontrivial R] : ∃ ξ : ℍ[R], ξ ≠ 0 ∧ ξ.IsPureRootNegOne :=
  ⟨basisI R, isPureRootNegOne_basisI.ne_zero, isPureRootNegOne_basisI⟩

/-- Over any nontrivial commutative ring `R`, there exists a quaternion that is not a pure square
root of `-1`. -/
theorem exists_not_isPureRootNegOne [Nontrivial R] : ∃ ξ : ℍ[R], ¬ ξ.IsPureRootNegOne :=
  ⟨1, by simp⟩

end PureAndRoots

/-! ### 2. Cayley–Hamilton identity, domain root dichotomy, and field zero-divisor criteria -/

section CayleyHamilton

variable {R : Type*} [CommRing R]

/-- Characteristic-free quadratic Cayley–Hamilton identity on `ℍ[R]`: every quaternion `q`
satisfies `q ^ 2 - (2 * q.re) • q + (q.normSq : ℍ[R]) = 0`. -/
theorem sq_sub_two_re_smul_add_normSq (q : ℍ[R]) :
    q ^ 2 - (2 * q.re) • q + (q.normSq : ℍ[R]) = 0 := by
  have h := QuaternionAlgebra.sq_sub_reducedTrace_smul_add_normForm (c₁ := -1) (c₂ := 0)
    (c₃ := -1) q
  rw [QuaternionAlgebra.reducedTrace_zero_middle] at h
  rw [normSq_eq_normForm]
  exact h

/-- Characteristic-free quadratic expansion `q ^ 2 = (2 * q.re) • q - (q.normSq : ℍ[R])` in
`ℍ[R]`. -/
theorem sq_eq_two_re_smul_sub_normSq (q : ℍ[R]) :
    q ^ 2 = (2 * q.re) • q - (q.normSq : ℍ[R]) := by
  rw [normSq_eq_normForm]
  exact QuaternionAlgebra.sq_eq_two_re_smul_sub_normForm (-1) (-1) q

end CayleyHamilton

section NoZeroDivisorsDichotomy

variable {R : Type*} [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]

/-- Over a commutative ring `R` with no zero divisors and `2 ≠ 0`, a quaternion `ξ : ℍ[R]` is a
square root of `-1` if and only if either `ξ` is a coerced scalar root of `-1` in `R` or `ξ` is a
pure square root of `-1`. -/
theorem isRootNegOne_iff_exists_coe_or_isPureRootNegOne {ξ : ℍ[R]} :
    ξ.IsRootNegOne ↔ (∃ c : R, c ^ 2 = -1 ∧ ξ = (c : ℍ[R])) ∨ ξ.IsPureRootNegOne := by
  constructor
  · intro hξ
    have hmem : ξ ^ 2 ∈ Set.range (algebraMap R ℍ[R,-1,0,-1]) :=
      ⟨-1, by simpa using hξ.sq_eq_neg_one.symm⟩
    rcases QuaternionAlgebra.sq_mem_range_algebraMap_iff.mp hmem with hre | him
    · exact Or.inr ⟨hre, hξ.sq_eq_neg_one⟩
    · have him' : ξ.im = 0 := him
      have hξ_eq : ξ = (ξ.re : ℍ[R]) := by
        conv_lhs => rw [← re_add_im ξ]
        rw [him', add_zero]
      refine Or.inl ⟨ξ.re, ?_, hξ_eq⟩
      have hsq : ((ξ.re ^ 2 : R) : ℍ[R]) = ((-1 : R) : ℍ[R]) := by
        rw [coe_pow, ← hξ_eq, hξ.sq_eq_neg_one, coe_neg, coe_one]
      exact coe_inj.mp hsq
  · rintro (⟨c, hc, rfl⟩ | hξ)
    · rw [isRootNegOne_iff, ← coe_pow, hc, coe_neg, coe_one]
    · exact hξ.isRootNegOne

end NoZeroDivisorsDichotomy

section DomainDichotomy

variable {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]

/-- Over an integral domain `R` with `2 ≠ 0` containing a chosen root `i₀` of `i₀ ^ 2 = -1`, the
square roots of `-1` in `ℍ[R]` are precisely `+(i₀ : ℍ[R])`, `-(i₀ : ℍ[R])`, and the pure square
roots of `-1` (`ξ.re = 0 ∧ ξ.normSq = 1`). -/
theorem isRootNegOne_iff_eq_coe_or_neg_coe_or_isPureRootNegOne {i₀ : R} (hi₀ : i₀ ^ 2 = -1)
    {ξ : ℍ[R]} :
    ξ.IsRootNegOne ↔ ξ = (i₀ : ℍ[R]) ∨ ξ = -(i₀ : ℍ[R]) ∨ ξ.IsPureRootNegOne := by
  rw [isRootNegOne_iff_exists_coe_or_isPureRootNegOne]
  refine ⟨?_, ?_⟩
  · rintro (⟨c, hc, rfl⟩ | hξ)
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc.trans hi₀.symm) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (coe_neg i₀))
    · exact Or.inr (Or.inr hξ)
  · rintro (rfl | rfl | hξ)
    · exact Or.inl ⟨i₀, hi₀, rfl⟩
    · exact Or.inl ⟨-i₀, by rw [neg_sq, hi₀], (coe_neg i₀).symm⟩
    · exact Or.inr hξ

end DomainDichotomy

section FieldZeroDivisors

variable {K : Type*} [Field K]

/-- Over a field `K`, a quaternion `q : ℍ[K]` is a two-sided unit if and only if `q.normSq ≠ 0`. -/
theorem isUnit_iff_normSq_ne_zero {q : ℍ[K]} : IsUnit q ↔ q.normSq ≠ 0 := by
  rw [isUnit_iff_isUnit_normSq, isUnit_iff_ne_zero]

/-- Over a field `K`, `q : ℍ[K]` has `q.normSq = 0` if and only if `q` is a left zero divisor
(`∃ a ≠ 0, q * a = 0`). -/
theorem normSq_eq_zero_iff_exists_mul_eq_zero {q : ℍ[K]} :
    q.normSq = 0 ↔ ∃ a : ℍ[K], a ≠ 0 ∧ q * a = 0 := by
  have hiff : q ∈ nonZeroDivisorsLeft ℍ[K,-1,0,-1] ↔ q.normSq ≠ 0 := by
    rw [QuaternionAlgebra.mem_nonZeroDivisorsLeft_iff, ← normSq_eq_normForm,
      mem_nonZeroDivisors_iff_ne_zero]
  rw [← not_ne_iff, ← hiff, mem_nonZeroDivisorsLeft_iff]
  push Not
  exact exists_congr fun _ ↦ and_comm

/-- Over a field `K`, `q : ℍ[K]` has `q.normSq = 0` if and only if `q` is a right zero divisor
(`∃ a ≠ 0, a * q = 0`). -/
theorem normSq_eq_zero_iff_exists_mul_left_eq_zero {q : ℍ[K]} :
    q.normSq = 0 ↔ ∃ a : ℍ[K], a ≠ 0 ∧ a * q = 0 := by
  have hiff : q ∈ nonZeroDivisorsRight ℍ[K,-1,0,-1] ↔ q.normSq ≠ 0 := by
    rw [QuaternionAlgebra.mem_nonZeroDivisorsRight_iff, ← normSq_eq_normForm,
      mem_nonZeroDivisors_iff_ne_zero]
  rw [← not_ne_iff, ← hiff, mem_nonZeroDivisorsRight_iff]
  push Not
  exact exists_congr fun _ ↦ and_comm

end FieldZeroDivisors

/-! ### 3. Forward and converse axis-angle decomposition -/

section ForwardAxisAngle

variable {R : Type*} [CommRing R]

/-- For a pure quaternion `ξ : ℍ[R]`, the scalar part of `(A : ℍ[R]) + B • ξ` is `A`. -/
theorem IsPure.re_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsPure) (A B : R) :
    ((A : ℍ[R]) + B • ξ).re = A := by
  rw [re_add, re_coe, re_smul, hξ.re_eq_zero, smul_zero, add_zero]

/-- For a pure quaternion `ξ : ℍ[R]`, the imaginary part of `(A : ℍ[R]) + B • ξ` is `B • ξ`. -/
theorem IsPure.im_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsPure) (A B : R) :
    ((A : ℍ[R]) + B • ξ).im = B • ξ := by
  rw [QuaternionAlgebra.im_add, QuaternionAlgebra.im_coe, zero_add, QuaternionAlgebra.im_smul,
    QuaternionAlgebra.im_eq_self_iff.mpr hξ]

/-- For a pure quaternion `ξ : ℍ[R]`, quaternion conjugation acts on `(A : ℍ[R]) + B • ξ` by
negating the `ξ`-component. -/
theorem IsPure.star_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsPure) (A B : R) :
    Star.star ((A : ℍ[R]) + B • ξ) = (A : ℍ[R]) - B • ξ := by
  rw [star_add, star_coe, star_smul, hξ.star_eq_neg, smul_neg, sub_eq_add_neg]

/-- For any square root `ξ` of `-1` in `ℍ[R]`, multiplying `(A : ℍ[R]) + B • ξ` by
`(A : ℍ[R]) - B • ξ` yields the scalar `A ^ 2 + B ^ 2`. -/
theorem IsRootNegOne.coe_add_smul_mul_coe_sub_smul {ξ : ℍ[R]} (hξ : ξ.IsRootNegOne) (A B : R) :
    ((A : ℍ[R]) + B • ξ) * ((A : ℍ[R]) - B • ξ) = ((A ^ 2 + B ^ 2 : R) : ℍ[R]) := by
  rw [← (coe_commute A (B • ξ)).sq_sub_sq, ← coe_pow, smul_pow, hξ.sq_eq_neg_one, smul_neg,
    ← coe_one, smul_coe, mul_one, sub_neg_eq_add, ← coe_add]

/-- For any square root `ξ` of `-1` in `ℍ[R]`, squaring `(A : ℍ[R]) + B • ξ` follows the complex
binomial rule `(A ^ 2 - B ^ 2) + (2 * A * B) • ξ`. -/
theorem IsRootNegOne.sq_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsRootNegOne) (A B : R) :
    ((A : ℍ[R]) + B • ξ) ^ 2 = ((A ^ 2 - B ^ 2 : R) : ℍ[R]) + (2 * A * B) • ξ := by
  have hmid : 2 * (A : ℍ[R]) * (B • ξ) = (2 * A * B) • ξ := by
    have h2 : (2 : ℍ[R]) = ((2 : R) : ℍ[R]) := by norm_cast
    rw [h2, ← coe_mul, coe_mul_eq_smul, smul_smul]
  rw [(coe_commute A (B • ξ)).add_sq, ← coe_pow, hmid, smul_pow, hξ.sq_eq_neg_one, smul_neg,
    ← coe_one, smul_coe, mul_one, coe_sub, sub_eq_add_neg, add_right_comm]

/-- Scalar part of `(A : ℍ[R]) + B • ξ` for a pure square root `ξ` of `-1`. -/
theorem IsPureRootNegOne.re_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) (A B : R) :
    ((A : ℍ[R]) + B • ξ).re = A :=
  hξ.isPure.re_coe_add_smul A B

/-- Imaginary part of `(A : ℍ[R]) + B • ξ` for a pure square root `ξ` of `-1`. -/
theorem IsPureRootNegOne.im_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) (A B : R) :
    ((A : ℍ[R]) + B • ξ).im = B • ξ :=
  hξ.isPure.im_coe_add_smul A B

/-- Conjugate of `(A : ℍ[R]) + B • ξ` for a pure square root `ξ` of `-1`. -/
theorem IsPureRootNegOne.star_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) (A B : R) :
    Star.star ((A : ℍ[R]) + B • ξ) = (A : ℍ[R]) - B • ξ :=
  hξ.isPure.star_coe_add_smul A B

/-- For a pure square root `ξ` of `-1` in `ℍ[R]`, the reduced norm of `(A : ℍ[R]) + B • ξ` equals
`A ^ 2 + B ^ 2`. -/
theorem IsPureRootNegOne.normSq_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) (A B : R) :
    normSq ((A : ℍ[R]) + B • ξ) = A ^ 2 + B ^ 2 := by
  apply coe_inj.mp
  rw [← self_mul_star, hξ.star_coe_add_smul, hξ.isRootNegOne.coe_add_smul_mul_coe_sub_smul]

/-- Square of `(A : ℍ[R]) + B • ξ` for a pure square root `ξ` of `-1` in `ℍ[R]`. -/
theorem IsPureRootNegOne.sq_coe_add_smul {ξ : ℍ[R]} (hξ : ξ.IsPureRootNegOne) (A B : R) :
    ((A : ℍ[R]) + B • ξ) ^ 2 = ((A ^ 2 - B ^ 2 : R) : ℍ[R]) + (2 * A * B) • ξ :=
  hξ.isRootNegOne.sq_coe_add_smul A B

end ForwardAxisAngle

section ConverseAxisAngle

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Chosen scalar square root `B ∈ K` of the pure reduced norm `q.im.normSq` over an algebraically
closed field `K`. -/
noncomputable def imModulus (q : ℍ[K]) : K :=
  Classical.choose (IsAlgClosed.isSquare q.im.normSq)

/-- Definitional formula for `Quaternion.imModulus`. -/
theorem imModulus_def (q : ℍ[K]) :
    q.imModulus = Classical.choose (IsAlgClosed.isSquare q.im.normSq) := by
  rfl

/-- The square of `q.imModulus` equals the reduced norm `q.im.normSq` of the imaginary part of
`q`. -/
@[simp, grind =]
theorem imModulus_sq (q : ℍ[K]) : q.imModulus ^ 2 = q.im.normSq := by
  rw [imModulus_def, sq]
  exact (Classical.choose_spec (IsAlgClosed.isSquare q.im.normSq)).symm

/-- `q.imModulus` vanishes if and only if `q.im.normSq = 0`. -/
@[simp, grind =]
theorem imModulus_eq_zero_iff {q : ℍ[K]} : q.imModulus = 0 ↔ q.im.normSq = 0 := by
  rw [← sq_eq_zero_iff, imModulus_sq]

/-- Whenever `q.im` has nonzero reduced norm, `q.imModulus` is nonzero. -/
theorem imModulus_ne_zero {q : ℍ[K]} (hq : q.im.normSq ≠ 0) : q.imModulus ≠ 0 :=
  mt imModulus_eq_zero_iff.mp hq

/-- Normalized pure axis `(q.imModulus)⁻¹ • q.im` associated to `q : ℍ[K]` over an algebraically
closed field `K`. -/
noncomputable def axis (q : ℍ[K]) : ℍ[K] :=
  (q.imModulus)⁻¹ • q.im

/-- Definitional formula for `Quaternion.axis`. -/
theorem axis_def (q : ℍ[K]) : q.axis = (q.imModulus)⁻¹ • q.im := by
  rfl

/-- The axis `q.axis` of any quaternion `q : ℍ[K]` is pure. -/
theorem isPure_axis (q : ℍ[K]) : q.axis.IsPure :=
  (isPure_im q).smul (q.imModulus)⁻¹

/-- Whenever `q.im.normSq ≠ 0`, `q.axis` is a pure square root of `-1` (`q.axis.re = 0` and
`q.axis ^ 2 = -1`). -/
theorem isPureRootNegOne_axis {q : ℍ[K]} (hq : q.im.normSq ≠ 0) : q.axis.IsPureRootNegOne := by
  rw [(isPure_axis q).isPureRootNegOne_iff_normSq_eq_one, axis_def, normSq_smul, inv_pow,
    imModulus_sq, inv_mul_cancel₀ hq]

/-- Whenever `q.im.normSq ≠ 0`, `q.axis` satisfies `q.axis ^ 2 = -1`. -/
theorem isRootNegOne_axis {q : ℍ[K]} (hq : q.im.normSq ≠ 0) : q.axis.IsRootNegOne :=
  (isPureRootNegOne_axis hq).isRootNegOne

/-- Whenever `q.im.normSq ≠ 0`, the imaginary part of `q` decomposes as `q.imModulus • q.axis`. -/
theorem im_eq_imModulus_smul_axis {q : ℍ[K]} (hq : q.im.normSq ≠ 0) :
    q.im = q.imModulus • q.axis := by
  rw [axis_def, smul_smul, mul_inv_cancel₀ (imModulus_ne_zero hq), one_smul]

/-- Axis-angle decomposition `q = (q.re : ℍ[K]) + q.imModulus • q.axis` for any `q : ℍ[K]` over an
algebraically closed field `K` with `q.im.normSq ≠ 0`. -/
theorem eq_re_add_imModulus_smul_axis {q : ℍ[K]} (hq : q.im.normSq ≠ 0) :
    q = (q.re : ℍ[K]) + q.imModulus • q.axis := by
  rw [← im_eq_imModulus_smul_axis hq, re_add_im]

/-- Converse axis-angle existence theorem over an algebraically closed field `K`: every `q : ℍ[K]`
with `q.im.normSq ≠ 0` admits a nonzero scalar `B : K` with `B ^ 2 = q.im.normSq` and a pure square
root `ξ` of `-1` such that `q.im = B • ξ` and `q = (q.re : ℍ[K]) + B • ξ`. -/
theorem exists_isPureRootNegOne_im_eq_smul {q : ℍ[K]} (hq : q.im.normSq ≠ 0) :
    ∃ (B : K) (ξ : ℍ[K]),
      B ≠ 0 ∧ B ^ 2 = q.im.normSq ∧ ξ.IsPureRootNegOne ∧ q.im = B • ξ ∧
        q = (q.re : ℍ[K]) + B • ξ :=
  ⟨q.imModulus, q.axis, imModulus_ne_zero hq, imModulus_sq q, isPureRootNegOne_axis hq,
    im_eq_imModulus_smul_axis hq, eq_re_add_imModulus_smul_axis hq⟩

/-- Over any algebraically closed field `K`, there exists a quaternion `q : ℍ[K]` with
`q.im.normSq = 0` and `q.im ≠ 0` (witnessing the non-zero isotropic pure cone where axis-angle
decomposition breaks down). -/
theorem exists_normSq_im_eq_zero_and_im_ne_zero :
    ∃ q : ℍ[K], q.im.normSq = 0 ∧ q.im ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := IsAlgClosed.isSquare (-1 : K)
  refine ⟨basisI K + i₀ • basisJ K, ?_, ?_⟩
  · have hpure : (basisI K + i₀ • basisJ K).IsPure :=
      isPure_basisI.add (isPure_basisJ.smul i₀)
    have hcoords : (basisI K + i₀ • basisJ K).imI = 1 ∧
        (basisI K + i₀ • basisJ K).imJ = i₀ ∧
        (basisI K + i₀ • basisJ K).imK = 0 := by
      simp
    rw [← hpure.eq_im, hpure.normSq_eq_imI_sq_add_imJ_sq_add_imK_sq, hcoords.1, hcoords.2.1,
      hcoords.2.2, one_pow, sq, ← hi₀, add_neg_cancel, zero_pow two_ne_zero, add_zero]
  · intro h0
    have hI : (1 : K) = 0 := by simpa using congrArg QuaternionAlgebra.imI h0
    exact one_ne_zero hI

end ConverseAxisAngle

section IsotropicBreakdown

variable {K : Type*} [Field K]

/-- Over any field `K`, there exists a quaternion `q : ℍ[K]` with `q.im.normSq ≠ 0` (witnessing
the non-isotropic hypothesis of the axis-angle decomposition). -/
theorem exists_normSq_im_ne_zero : ∃ q : ℍ[K], q.im.normSq ≠ 0 := by
  refine ⟨basisI K, ?_⟩
  rw [← isPure_basisI.eq_im, normSq_basisI]
  exact one_ne_zero

/-- Breakdown of axis-angle decomposition on the non-zero isotropic pure cone: if `q : ℍ[K]`
satisfies `q.im.normSq = 0` and `q.im ≠ 0`, then `q.im` cannot be written as `B • ξ` for any scalar
`B : K` and any square root `ξ` of `-1` in `ℍ[K]`. -/
theorem not_exists_isRootNegOne_im_eq_smul_of_normSq_im_eq_zero {q : ℍ[K]}
    (hn : q.im.normSq = 0) (hne : q.im ≠ 0) :
    ¬ ∃ (B : K) (ξ : ℍ[K]), ξ.IsRootNegOne ∧ q.im = B • ξ := by
  rintro ⟨B, ξ, hξ, him⟩
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [zero_smul] at him
    exact hne him
  have him_sq : q.im ^ 2 = 0 := by
    rw [im_sq, hn, coe_zero, neg_zero]
  have hB_sq : -((B ^ 2 : K) : ℍ[K]) = 0 := by
    calc -((B ^ 2 : K) : ℍ[K])
        = B ^ 2 • (-1 : ℍ[K]) := by
          rw [smul_neg, ← coe_one, smul_coe, mul_one]
      _ = (B • ξ) ^ 2 := by rw [smul_pow, hξ.sq_eq_neg_one]
      _ = q.im ^ 2 := by rw [him]
      _ = 0 := him_sq
  exact hB0 (sq_eq_zero_iff.mp (coe_inj.mp (neg_eq_zero.mp hB_sq)))

end IsotropicBreakdown

end Quaternion
