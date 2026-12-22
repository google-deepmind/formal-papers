module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.WittVector.Units

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Int

/-!
# `δ`-Rings, Joyal's `W₂`-Section Theorem, and Distinguished Elements

A `δ`-ring (`DeltaRing p A`) at a prime `p` is a commutative ring `A` with a `p`-derivation
`δ : A → A` whose map `φ(x) = x ^ p + p * δ(x)` is a ring endomorphism lifting Frobenius mod `p`.

## Main declarations
* `DeltaRing.carry`, `DeltaRing`, `DeltaRing.delta`, `DeltaRing.frobeniusLift`,
  `DeltaRing.compatSubring`, `DeltaRing.ofFrobeniusLift`, `DeltaRing.ofFrobeniusLiftExists`,
  `DeltaRing.ext_of_isSMulRegular`, `DeltaRing.instInt`.
* `DeltaRingHom` (`A →δ[p] B`), `DeltaRingEquiv` (`A ≃δ[p] B`), `FreeDeltaRing`,
  `FreeDeltaRing.liftEquiv`, `DeltaRing.frobeniusLift_delta`.
* `DeltaRing.wittTwoSection`, `DeltaRing.ofWittTwoSection`, `DeltaRing.equivWittTwoSection`.
* `DeltaRing.IsDistinguished`, `DeltaRing.isDistinguished_iff_p_mem_span`,
  `DeltaRing.isDistinguished_mul_of_isUnit_iff`, `DeltaRing.isDistinguished_natCast_p`.

## References

* Maximilian Hauck, *A stacky comparison of the Hodge and Nygaard filtrations*, arXiv:2505.03546
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace DeltaRing
/-- Universal `p`-adic addition carry polynomial. -/
@[expose] def carry (p : ℕ) {A : Type*} [CommSemiring A] (x y : A) : A :=
  ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : A) * x ^ i * y ^ (p - i)

/-- Explicit sum expansion of `DeltaRing.carry`. -/
theorem carry_def (p : ℕ) {A : Type*} [CommSemiring A] (x y : A) :
    carry p x y = ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : A) * x ^ i * y ^ (p - i) := rfl

/-- Evaluating `DeltaRing.carry p` with left argument `0` gives `0`. -/
@[simp, grind =] theorem carry_zero_left (p : ℕ) {A : Type*} [CommSemiring A] (y : A) :
    carry p 0 y = 0 :=
  Finset.sum_eq_zero fun _ hi ↦ by rw [zero_pow (Finset.mem_Ioo.mp hi).1.ne', mul_zero, zero_mul]

/-- Evaluating `DeltaRing.carry p` with right argument `0` gives `0`. -/
@[simp, grind =] theorem carry_zero_right (p : ℕ) {A : Type*} [CommSemiring A] (x : A) :
    carry p x 0 = 0 := Finset.sum_eq_zero fun _ hi ↦ by
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_Ioo.mp hi).2), mul_zero]

/-- Symmetry of the `p`-adic addition carry polynomial. -/
theorem carry_comm (p : ℕ) {A : Type*} [CommSemiring A] (x y : A) : carry p x y = carry p y x := by
  refine Finset.sum_nbij (p - ·)
    (fun i hi ↦ by
      rcases Finset.mem_Ioo.mp hi with ⟨hi0, hip⟩
      exact Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt hip, Nat.sub_lt (hi0.trans hip) hi0⟩)
    (fun i hi j hj hij ↦ by
      dsimp only at hij; have := (Finset.mem_Ioo.mp hi).2.le
      have := (Finset.mem_Ioo.mp hj).2.le; omega)
    (fun j hj ↦ by
      rcases Finset.mem_Ioo.mp hj with ⟨hj0, hjp⟩
      exact ⟨p - j, Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt hjp, Nat.sub_lt (hj0.trans hjp) hj0⟩,
        Nat.sub_sub_self hjp.le⟩)
    fun i hi ↦ by
      have hip := (Finset.mem_Ioo.mp hi).2.le; rw [Nat.choose_symm hip, Nat.sub_sub_self hip]; ring

/-- Any semiring homomorphism preserves `DeltaRing.carry`. -/
theorem map_carry (p : ℕ) {A B : Type*} [CommSemiring A] [CommSemiring B]
    {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F) (x y : A) :
    f (carry p x y) = carry p (f x) (f y) := by simp [carry_def]

/-- Homogeneity of degree `p` of `DeltaRing.carry`. -/
theorem carry_mul_distrib (p : ℕ) {A : Type*} [CommSemiring A] (z x y : A) :
    carry p (z * x) (z * y) = z ^ p * carry p x y := by
  rw [carry_def, carry_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_pow, mul_pow, show ((p.choose i / p : ℕ) : A) * (z ^ i * x ^ i) *
      (z ^ (p - i) * y ^ (p - i)) = (z ^ i * z ^ (p - i)) *
      (((p.choose i / p : ℕ) : A) * x ^ i * y ^ (p - i)) by ring, ← pow_add,
    Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le]

/-- Binomial identity `(x + y) ^ p = x ^ p + y ^ p + p * carry p x y` at a prime `p`. -/
theorem add_pow_eq_add_pow_add_p_mul_carry {p : ℕ} [Fact p.Prime] {A : Type*} [CommSemiring A]
    (x y : A) : (x + y) ^ p = x ^ p + y ^ p + (p : A) * carry p x y := by
  have hp : p.Prime := Fact.out
  rw [add_pow, Finset.sum_range_succ, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos),
    show (Finset.range p).erase 0 = Finset.Ioo 0 p by ext; simp [Nat.pos_iff_ne_zero, and_comm],
    show ∑ i ∈ Finset.Ioo 0 p, x ^ i * y ^ (p - i) * (p.choose i : A) = (p : A) * carry p x y by
      rw [carry_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Ioo.mp hi with ⟨hi0, hip⟩
      rw [show (p.choose i : A) = (p : A) * ((p.choose i / p : ℕ) : A) by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.Prime.dvd_choose_self hp hi0.ne' hip)]]; ring]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    Nat.sub_self, Nat.choose_self]; ring
end DeltaRing

/-- A `δ`-ring at a prime `p` is a commutative ring `A` with a `p`-derivation `δ : A → A`. -/
class DeltaRing (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] where
  /-- Internal `p`-derivation operation; access via `DeltaRing.delta p` so `p` is explicit. -/
  delta' : A → A
  /-- Value of the `p`-derivation at `0`. -/
  delta_zero' : delta' 0 = 0
  /-- Value of the `p`-derivation at `1`. -/
  delta_one' : delta' 1 = 0
  /-- Additive carry identity for the `p`-derivation. -/
  delta_add' (x y : A) : delta' (x + y) = delta' x + delta' y - DeltaRing.carry p x y
  /-- Multiplicative Leibniz-like identity for the `p`-derivation. -/
  delta_mul' (x y : A) :
    delta' (x * y) = x ^ p * delta' y + y ^ p * delta' x + (p : A) * delta' x * delta' y

namespace DeltaRing
/-- The `p`-derivation `δ : A → A` of a `δ`-ring `A` at the prime `p`. -/
@[expose] def delta (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] (x : A) : A :=
  DeltaRing.delta' (p := p) x

/-- Two `DeltaRing p A` structures with the same `p`-derivation coincide. -/
@[ext] theorem ext {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] {inst₁ inst₂ : DeltaRing p A}
    (h : ∀ x : A, @delta p _ A _ inst₁ x = @delta p _ A _ inst₂ x) : inst₁ = inst₂ := by
  cases inst₁; cases inst₂; congr; exact funext h
section CoreLaws
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
/-- In every `δ`-ring, `δ(0) = 0`. -/
@[simp, grind =] theorem delta_zero : delta p (0 : A) = 0 := DeltaRing.delta_zero'

/-- In every `δ`-ring, `δ(1) = 0`. -/
@[simp, grind =] theorem delta_one : delta p (1 : A) = 0 := DeltaRing.delta_one'

/-- Additive law for `DeltaRing.delta`. -/
theorem delta_add (x y : A) : delta p (x + y) = delta p x + delta p y - carry p x y :=
  DeltaRing.delta_add' x y

/-- Multiplicative law for `DeltaRing.delta`. -/
theorem delta_mul (x y : A) :
    delta p (x * y) = x ^ p * delta p y + y ^ p * delta p x + (p : A) * delta p x * delta p y :=
  DeltaRing.delta_mul' x y
end CoreLaws
/-- The Frobenius lift `φ : A →+* A` associated to a `δ`-ring `A`, `φ(x) = x ^ p + p * δ(x)`. -/
@[expose]
def frobeniusLift (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] : A →+* A where
  toFun x := x ^ p + (p : A) * delta p x
  map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_one' := by simp
  map_add' x y := by rw [add_pow_eq_add_pow_add_p_mul_carry, delta_add]; ring
  map_mul' x y := by rw [mul_pow, delta_mul]; ring
section DerivedLaws
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
/-- Evaluation formula `φ(x) = x ^ p + p * δ(x)` for the Frobenius lift. -/
@[simp, grind =]
theorem frobeniusLift_apply (x : A) : frobeniusLift p x = x ^ p + (p : A) * delta p x := rfl

/-- Difference `φ(x) - x ^ p = p * δ(x)` for the Frobenius lift on a `δ`-ring. -/
theorem frobeniusLift_sub_pow (x : A) : frobeniusLift p x - x ^ p = (p : A) * delta p x :=
  add_sub_cancel_left _ _

/-- Value of `DeltaRing.delta` on `-x`. -/
theorem delta_neg (x : A) : delta p (-x) = carry p x (-x) - delta p x := by
  have h := delta_add (p := p) x (-x); rw [add_neg_cancel, delta_zero] at h; linear_combination -h

/-- Value of `DeltaRing.delta` on `x - y`. -/
theorem delta_sub (x y : A) :
    delta p (x - y) = delta p x - delta p y + carry p y (-y) - carry p x (-y) := by
  rw [sub_eq_add_neg, delta_add, delta_neg]; ring
end DerivedLaws
/-- Subring of elements of `A` on which `f : A →+* B` commutes with `DeltaRing.delta p`. -/
@[expose] def compatSubring (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] (f : A →+* B) : Subring A where
  carrier := {x : A | f (delta p x) = delta p (f x)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    change f (delta p (x + y)) = delta p (f (x + y))
    rw [delta_add, map_sub, map_add, map_carry, hx, hy, map_add, delta_add]
  neg_mem' {x} hx := by
    change f (delta p (-x)) = delta p (f (-x))
    rw [delta_neg, map_sub, map_carry, map_neg, hx, delta_neg]
  mul_mem' {x y} hx hy := by
    change f (delta p x) = delta p (f x) at hx; change f (delta p y) = delta p (f y) at hy
    change f (delta p (x * y)) = delta p (f (x * y))
    simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hx, hy]

/-- Membership criterion for the `δ`-compatibility subring `compatSubring p f`. -/
@[simp, grind =]
theorem mem_compatSubring_iff {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] {f : A →+* B} {x : A} :
    x ∈ compatSubring p f ↔ f (delta p x) = delta p (f x) := Iff.rfl

private theorem eq_of_isSMulRegular_natCast_mul {p : ℕ} {A : Type*} [CommRing A]
    (hp : IsSMulRegular A (p : A)) {x y : A} (h : (p : A) * x = (p : A) * y) : x = y :=
  hp (by simpa only [smul_eq_mul] using h)

/-- Constructs `DeltaRing p A` on a `p`-torsion-free ring from `φ : A →+* A` and `d : A → A` with
`φ(x) = x ^ p + p * d(x)`, making `DeltaRing.delta p x` definitionally `d x`. -/
@[expose, instance_reducible]
def ofFrobeniusLift (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    (hp : IsSMulRegular A (p : A)) (φ : A →+* A) (d : A → A)
    (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) : DeltaRing p A where
  delta' := d
  delta_zero' := by
    have h0 := hd 0; rw [map_zero, zero_pow (Fact.out : p.Prime).ne_zero, zero_add] at h0
    exact eq_of_isSMulRegular_natCast_mul hp (by rw [← h0, mul_zero])
  delta_one' := by
    have h1 := hd 1; rw [map_one, one_pow] at h1
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -h1)
  delta_add' x y := by
    have hxy := hd (x + y); rw [map_add, hd x, hd y, add_pow_eq_add_pow_add_p_mul_carry] at hxy
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -hxy)
  delta_mul' x y := by
    have hxy := hd (x * y); rw [map_mul, hd x, hd y, mul_pow] at hxy
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -hxy)

/-- Constructs `DeltaRing p A` on a `p`-torsion-free ring from `φ : A →+* A` lifting Frobenius. -/
@[instance_reducible]
noncomputable def ofFrobeniusLiftExists (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    (hp : IsSMulRegular A (p : A)) (φ : A →+* A)
    (hφ : ∀ x : A, ∃ y : A, φ x = x ^ p + (p : A) * y) : DeltaRing p A :=
  ofFrobeniusLift p hp φ (fun x ↦ (hφ x).choose) (fun x ↦ (hφ x).choose_spec)
section TorsionFree
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
/-- The `p`-derivation of `ofFrobeniusLift p hp φ d hd` is definitionally `d`. -/
@[simp] theorem delta_ofFrobeniusLift (hp : IsSMulRegular A (p : A)) (φ : A →+* A) (d : A → A)
    (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) (x : A) :
    @delta p _ A _ (ofFrobeniusLift p hp φ d hd) x = d x := rfl

/-- The Frobenius lift of `ofFrobeniusLift p hp φ d hd` equals `φ`. -/
@[simp] theorem frobeniusLift_ofFrobeniusLift (hp : IsSMulRegular A (p : A)) (φ : A →+* A)
    (d : A → A) (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) :
    @frobeniusLift p _ A _ (ofFrobeniusLift p hp φ d hd) = φ := by ext x; exact (hd x).symm

/-- The Frobenius lift of `ofFrobeniusLiftExists p hp φ hφ` equals `φ`. -/
theorem frobeniusLift_ofFrobeniusLiftExists (hp : IsSMulRegular A (p : A)) (φ : A →+* A)
    (hφ : ∀ x : A, ∃ y : A, φ x = x ^ p + (p : A) * y) :
    @frobeniusLift p _ A _ (ofFrobeniusLiftExists p hp φ hφ) = φ :=
  frobeniusLift_ofFrobeniusLift hp φ _ _

/-- On a `p`-torsion-free ring `A`, `DeltaRing p A` is uniquely determined by `frobeniusLift p`. -/
theorem ext_of_isSMulRegular (hp : IsSMulRegular A (p : A)) {inst₁ inst₂ : DeltaRing p A}
    (hφ : @frobeniusLift p _ A _ inst₁ = @frobeniusLift p _ A _ inst₂) : inst₁ = inst₂ := by
  ext x; have hx := RingHom.congr_fun hφ x; simp only [frobeniusLift_apply, add_right_inj] at hx
  exact eq_of_isSMulRegular_natCast_mul hp hx

private theorem frobeniusLift_delta_of_isSMulRegular [DeltaRing p A]
    (hp : IsSMulRegular A (p : A)) (x : A) :
    frobeniusLift p (delta p x) = delta p (frobeniusLift p x) := by
  have h₁ := congrArg (frobeniusLift p) (frobeniusLift_apply (p := p) x)
  rw [map_add, map_pow, map_mul, map_natCast] at h₁
  exact eq_of_isSMulRegular_natCast_mul hp
    (by linear_combination frobeniusLift_apply (p := p) (frobeniusLift p x) - h₁)
end TorsionFree
/-- Canonical `δ`-ring structure on `ℤ` with `frobeniusLift p = RingHom.id ℤ`. -/
instance instInt (p : ℕ) [Fact p.Prime] : DeltaRing p ℤ :=
  ofFrobeniusLift p
    (fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by simpa only [smul_eq_mul] using h))
    (RingHom.id ℤ) (fun n ↦ (n - n ^ p) / (p : ℤ)) fun n ↦ by
      have hdvd : (p : ℤ) ∣ n - n ^ p := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
      rw [RingHom.id_apply, Int.mul_ediv_cancel' hdvd]; ring
section IntAndCasts
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
/-- Formula for `DeltaRing.delta p` on integers. -/
theorem delta_int_def (n : ℤ) : delta p n = (n - n ^ p) / (p : ℤ) := rfl

/-- The Frobenius lift on the canonical `δ`-ring `ℤ` is the identity homomorphism. -/
@[simp, grind =] theorem frobeniusLift_int : frobeniusLift p = RingHom.id ℤ :=
  frobeniusLift_ofFrobeniusLift _ _ _ _
variable [DeltaRing p A]
/-- Value of `DeltaRing.delta p` on `(n : A)` for `n : ℤ`. -/
theorem delta_intCast (n : ℤ) : delta p (n : A) = (((n - n ^ p) / (p : ℤ) : ℤ) : A) := by
  simpa [mem_compatSubring_iff, delta_int_def] using
    (intCast_mem (compatSubring p (Int.castRingHom A)) n).symm

/-- Value of `DeltaRing.delta p` on `(n : A)` for `n : ℕ`. -/
theorem delta_natCast (n : ℕ) :
    delta p (n : A) = ((((n : ℤ) - (n : ℤ) ^ p) / (p : ℤ) : ℤ) : A) := by
  simpa only [Int.cast_natCast] using delta_intCast (p := p) (A := A) (n : ℤ)

/-- In every `δ`-ring `A`, `δ(p) = 1 - p ^ (p - 1)`. -/
@[simp, grind =] theorem delta_natCast_p : delta p (p : A) = 1 - (p : A) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hpow : (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  have hdiv : ((p : ℤ) - (p : ℤ) ^ p) / (p : ℤ) = 1 - (p : ℤ) ^ (p - 1) := by
    rw [show (p : ℤ) - (p : ℤ) ^ p = (p : ℤ) * (1 - (p : ℤ) ^ (p - 1)) by rw [hpow]; ring,
      Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [delta_natCast, hdiv]; push_cast; rfl

/-- If `(p : A) = 0` in a `δ`-ring `A`, then `A` is `Subsingleton`. -/
theorem subsingleton_of_natCast_p_eq_zero (hp0 : (p : A) = 0) : Subsingleton A := by
  have h := delta_natCast_p (p := p) (A := A)
  rw [hp0, delta_zero, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), sub_zero] at h
  exact subsingleton_of_zero_eq_one h

/-- In every nontrivial `δ`-ring `A` at `p`, `(p : A) ≠ 0`. -/
theorem natCast_p_ne_zero [Nontrivial A] : (p : A) ≠ 0 := fun hp0 ↦ by
  have := subsingleton_of_natCast_p_eq_zero hp0; exact false_of_nontrivial_of_subsingleton A
end IntAndCasts
end DeltaRing
/-- A bundled morphism of `δ`-rings at `p`: a ring homomorphism commuting with `δ`. -/
structure DeltaRingHom (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] extends A →+* B where
  /-- A `δ`-ring homomorphism commutes with `DeltaRing.delta p`. -/
  map_delta' : ∀ x : A, toFun (DeltaRing.delta p x) = DeltaRing.delta p (toFun x)
/-- Notation `A →δ[p] B` for bundled `δ`-ring homomorphisms at `p`. -/
scoped[DeltaRing] notation:25 A " →δ[" p "] " B => DeltaRingHom p A B
open scoped DeltaRing
namespace DeltaRingHom
/-- The identity `δ`-ring homomorphism on `A`. -/
@[expose]
protected def id (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] : A →δ[p] A where
  toRingHom := RingHom.id A; map_delta' _ := rfl
section API
variable {p : ℕ} [Fact p.Prime] {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C]
  [CommRing D] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] [DeltaRing p D]
/-- Coercion of a `δ`-ring homomorphism to a function. -/
instance instFunLike : FunLike (A →δ[p] B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `RingHomClass` instance for bundled `δ`-ring homomorphisms. -/
instance instRingHomClass : RingHomClass (A →δ[p] B) A B where
  map_mul f := f.map_mul'; map_one f := f.map_one'
  map_add f := f.map_add'; map_zero f := f.map_zero'

/-- The underlying ring homomorphism of a `δ`-ring homomorphism coerces to the same function. -/
@[simp, grind =] theorem coe_toRingHom (f : A →δ[p] B) : ⇑f.toRingHom = f := rfl

/-- Applying the underlying ring homomorphism of `f : A →δ[p] B` agrees with applying `f`. -/
@[simp, grind =] theorem toRingHom_apply (f : A →δ[p] B) (x : A) : f.toRingHom x = f x := rfl

/-- Two `δ`-ring homomorphisms agreeing pointwise are equal. -/
@[ext] theorem ext {f g : A →δ[p] B} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h

/-- A `δ`-ring homomorphism commutes with `DeltaRing.delta p`. -/
@[simp, grind =] theorem map_delta (f : A →δ[p] B) (x : A) :
    f (DeltaRing.delta p x) = DeltaRing.delta p (f x) := f.map_delta' x

/-- Every `δ`-ring homomorphism commutes with `DeltaRing.frobeniusLift p`. -/
theorem map_frobeniusLift (f : A →δ[p] B) (x : A) :
    f (DeltaRing.frobeniusLift p x) = DeltaRing.frobeniusLift p (f x) := by
  simp [DeltaRing.frobeniusLift_apply]

/-- The identity `δ`-ring homomorphism acts as the identity function. -/
@[simp, grind =] theorem id_apply (x : A) : DeltaRingHom.id p A x = x := rfl

/-- Composition of `δ`-ring homomorphisms. -/
@[expose] def comp (g : B →δ[p] C) (f : A →δ[p] B) : A →δ[p] C where
  toRingHom := g.toRingHom.comp f.toRingHom; map_delta' x := by simp

/-- Pointwise evaluation of a composition of `δ`-ring homomorphisms. -/
@[simp, grind =]
theorem comp_apply (g : B →δ[p] C) (f : A →δ[p] B) (x : A) : g.comp f x = g (f x) := rfl

/-- Associativity of composition of `δ`-ring homomorphisms. -/
theorem comp_assoc (h : C →δ[p] D) (g : B →δ[p] C) (f : A →δ[p] B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Post-composing a `δ`-ring homomorphism with `DeltaRingHom.id` leaves it unchanged. -/
@[simp, grind =] theorem id_comp (f : A →δ[p] B) : (DeltaRingHom.id p B).comp f = f := by ext; rfl

/-- Pre-composing a `δ`-ring homomorphism with `DeltaRingHom.id` leaves it unchanged. -/
@[simp, grind =] theorem comp_id (f : A →δ[p] B) : f.comp (DeltaRingHom.id p A) = f := by ext; rfl
end API
end DeltaRingHom
/-- A bundled isomorphism of `δ`-rings at `p`: a ring equivalence commuting with `δ`. -/
structure DeltaRingEquiv (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] extends A ≃+* B where
  /-- A `δ`-ring equivalence commutes with `DeltaRing.delta p`. -/
  map_delta' : ∀ x : A, toFun (DeltaRing.delta p x) = DeltaRing.delta p (toFun x)
/-- Notation `A ≃δ[p] B` for bundled `δ`-ring equivalences at `p`. -/
scoped[DeltaRing] notation:25 A " ≃δ[" p "] " B => DeltaRingEquiv p A B
namespace DeltaRingEquiv
/-- Identity `δ`-ring equivalence on `A`. -/
@[expose]
protected def refl (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] : A ≃δ[p] A where
  toRingEquiv := RingEquiv.refl A; map_delta' _ := rfl
section API
variable {p : ℕ} [Fact p.Prime] {A B C : Type*}
  [CommRing A] [CommRing B] [CommRing C] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
/-- `EquivLike` instance for bundled `δ`-ring equivalences. -/
instance instEquivLike : EquivLike (A ≃δ[p] B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `RingEquivClass` instance for bundled `δ`-ring equivalences. -/
instance instRingEquivClass : RingEquivClass (A ≃δ[p] B) A B where
  map_mul e := e.map_mul'; map_add e := e.map_add'

/-- The underlying ring equivalence of a `δ`-ring equivalence coerces to the same function. -/
@[simp, grind =] theorem coe_toRingEquiv (e : A ≃δ[p] B) : ⇑e.toRingEquiv = e := rfl

/-- Applying the underlying ring equivalence of `e : A ≃δ[p] B` agrees with applying `e`. -/
@[simp, grind =] theorem toRingEquiv_apply (e : A ≃δ[p] B) (x : A) : e.toRingEquiv x = e x := rfl

/-- Two `δ`-ring equivalences agreeing pointwise are equal. -/
@[ext] theorem ext {e₁ e₂ : A ≃δ[p] B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- A `δ`-ring equivalence commutes with `DeltaRing.delta p`. -/
@[simp, grind =] theorem map_delta (e : A ≃δ[p] B) (x : A) :
    e (DeltaRing.delta p x) = DeltaRing.delta p (e x) := e.map_delta' x

/-- Underlying `δ`-ring homomorphism of a `δ`-ring equivalence. -/
@[expose] def toDeltaRingHom (e : A ≃δ[p] B) : A →δ[p] B where
  toRingHom := e.toRingEquiv.toRingHom; map_delta' := e.map_delta'

/-- Applying `e.toDeltaRingHom` agrees with applying `e : A ≃δ[p] B`. -/
@[simp, grind =]
theorem toDeltaRingHom_apply (e : A ≃δ[p] B) (x : A) : e.toDeltaRingHom x = e x := rfl

/-- The identity `δ`-ring equivalence acts as the identity function. -/
@[simp, grind =] theorem refl_apply (x : A) : DeltaRingEquiv.refl p A x = x := rfl

/-- Inverse of a `δ`-ring equivalence. -/
@[expose] def symm (e : A ≃δ[p] B) : B ≃δ[p] A where
  toRingEquiv := e.toRingEquiv.symm
  map_delta' y := e.toRingEquiv.injective <| by
    change e (e.toRingEquiv.symm (DeltaRing.delta p y)) =
      e (DeltaRing.delta p (e.toRingEquiv.symm y))
    rw [map_delta]
    change e.toFun (e.invFun (DeltaRing.delta p y)) = DeltaRing.delta p (e.toFun (e.invFun y))
    rw [e.right_inv, e.right_inv]

/-- Applying `e.symm` after `e` recovers the original element. -/
@[simp, grind =]
theorem symm_apply_apply (e : A ≃δ[p] B) (x : A) : DeltaRingEquiv.symm e (e x) = x := e.left_inv x

/-- Applying `e` after `e.symm` recovers the original element. -/
@[simp, grind =]
theorem apply_symm_apply (e : A ≃δ[p] B) (y : B) : e (DeltaRingEquiv.symm e y) = y := e.right_inv y

/-- Taking the inverse of a `δ`-ring equivalence twice returns the original equivalence. -/
@[simp, grind =]
theorem symm_symm (e : A ≃δ[p] B) : DeltaRingEquiv.symm (DeltaRingEquiv.symm e) = e := by ext; rfl

/-- Transitive composition of `δ`-ring equivalences. -/
@[expose] def trans (e₁ : A ≃δ[p] B) (e₂ : B ≃δ[p] C) : A ≃δ[p] C where
  toRingEquiv := e₁.toRingEquiv.trans e₂.toRingEquiv; map_delta' x := by simp

/-- Pointwise evaluation of the transitive composition of `δ`-ring equivalences. -/
@[simp, grind =] theorem trans_apply (e₁ : A ≃δ[p] B) (e₂ : B ≃δ[p] C) (x : A) :
    DeltaRingEquiv.trans e₁ e₂ x = e₂ (e₁ x) := rfl

/-- Composing `e.symm` with `e` yields the identity `δ`-ring equivalence. -/
@[simp, grind =] theorem symm_trans_self (e : A ≃δ[p] B) :
    DeltaRingEquiv.trans (DeltaRingEquiv.symm e) e = DeltaRingEquiv.refl p B := by ext; simp

/-- Composing `e` with `e.symm` yields the identity `δ`-ring equivalence. -/
@[simp, grind =] theorem self_trans_symm (e : A ≃δ[p] B) :
    DeltaRingEquiv.trans e (DeltaRingEquiv.symm e) = DeltaRingEquiv.refl p A := by ext; simp
end API
end DeltaRingEquiv
/-- The free `δ`-ring on `ι` at `p`, realized as `ℤ[x_{i, k} : (i, k) ∈ ι × ℕ]`. -/
@[nolint unusedArguments, expose]
def FreeDeltaRing (_p : ℕ) (ι : Type*) : Type _ := MvPolynomial (ι × ℕ) ℤ
namespace FreeDeltaRing
/-- Commutative ring structure on `FreeDeltaRing p ι`. -/
noncomputable instance instCommRing (p : ℕ) (ι : Type*) : CommRing (FreeDeltaRing p ι) :=
  inferInstanceAs (CommRing (MvPolynomial (ι × ℕ) ℤ))

/-- Integral domain structure on `FreeDeltaRing p ι`. -/
noncomputable instance instIsDomain (p : ℕ) (ι : Type*) : IsDomain (FreeDeltaRing p ι) :=
  inferInstanceAs (IsDomain (MvPolynomial (ι × ℕ) ℤ))

/-- Characteristic zero instance on `FreeDeltaRing p ι`. -/
noncomputable instance instCharZero (p : ℕ) (ι : Type*) : CharZero (FreeDeltaRing p ι) :=
  inferInstanceAs (CharZero (MvPolynomial (ι × ℕ) ℤ))

/-- The `k`-th `δ`-jet variable `x_{i, k}` in `FreeDeltaRing p ι`. -/
@[expose] noncomputable def jet (p : ℕ) {ι : Type*} (i : ι) (k : ℕ) : FreeDeltaRing p ι :=
  MvPolynomial.X (i, k)

/-- The canonical `i`-th generator `x_i = jet p i 0` of `FreeDeltaRing p ι`. -/
@[expose] noncomputable def of (p : ℕ) {ι : Type*} (i : ι) : FreeDeltaRing p ι := jet p i 0

/-- `FreeDeltaRing.of` is the `0`-th jet. -/
theorem of_def (p : ℕ) {ι : Type*} (i : ι) : of p i = jet p i 0 := rfl

/-- Ring endomorphism of `FreeDeltaRing p ι` sending `x_{i, k}` to `x_{i, k}^p + p * x_{i, k+1}`. -/
@[expose] noncomputable def jetFrobeniusHom (p : ℕ) (ι : Type*) :
    FreeDeltaRing p ι →+* FreeDeltaRing p ι :=
  MvPolynomial.eval₂Hom (Int.castRingHom (FreeDeltaRing p ι))
    fun ik ↦ jet p ik.1 ik.2 ^ p + (p : FreeDeltaRing p ι) * jet p ik.1 (ik.2 + 1)

/-- Canonical `δ`-ring structure on `FreeDeltaRing p ι`, sending `jet p i k` to `jet p i (k+1)`. -/
noncomputable instance instDeltaRing (p : ℕ) [Fact p.Prime] {ι : Type*} :
    DeltaRing p (FreeDeltaRing p ι) :=
  DeltaRing.ofFrobeniusLiftExists p
    (fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by simpa only [smul_eq_mul] using h))
    (jetFrobeniusHom p ι) fun f ↦ by
      let S : Subring (FreeDeltaRing p ι) :=
        { carrier := {x | ∃ g, jetFrobeniusHom p ι x = x ^ p + (p : FreeDeltaRing p ι) * g}
          zero_mem' := ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩
          one_mem' := ⟨0, by simp⟩
          add_mem' := fun {x y} ⟨gx, hgx⟩ ⟨gy, hgy⟩ ↦ ⟨gx + gy - DeltaRing.carry p x y, by
            rw [map_add, hgx, hgy, DeltaRing.add_pow_eq_add_pow_add_p_mul_carry]; ring⟩
          neg_mem' := fun {x} ⟨gx, hgx⟩ ↦ ⟨DeltaRing.carry p x (-x) - gx, by
            have h0 := DeltaRing.add_pow_eq_add_pow_add_p_mul_carry (p := p) x (-x)
            rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero] at h0
            rw [map_neg, hgx]; linear_combination h0⟩
          mul_mem' := fun {x y} ⟨gx, hgx⟩ ⟨gy, hgy⟩ ↦
            ⟨x ^ p * gy + y ^ p * gx + (p : FreeDeltaRing p ι) * gx * gy, by
              rw [map_mul, hgx, hgy, mul_pow]; ring⟩ }
      refine MvPolynomial.induction_on (motive := fun q : FreeDeltaRing p ι ↦ q ∈ S) f
        (fun n ↦ by
          change (MvPolynomial.C n : FreeDeltaRing p ι) ∈ S
          rw [MvPolynomial.C_eq_smul_one, zsmul_one]; exact intCast_mem S n)
        (fun _ _ hP hQ ↦ S.add_mem hP hQ)
        fun _ ik hP ↦ S.mul_mem hP ⟨jet p ik.1 (ik.2 + 1), MvPolynomial.eval₂_X _ _ ik⟩
section DeltaAPI
variable {p : ℕ} [Fact p.Prime] {ι : Type*}
/-- On `FreeDeltaRing p ι`, `δ` shifts each jet variable `jet p i k` to `jet p i (k + 1)`. -/
@[simp, grind =]
theorem delta_jet (i : ι) (k : ℕ) : DeltaRing.delta p (jet p i k) = jet p i (k + 1) := by
  have h1 := DeltaRing.frobeniusLift_apply (p := p) (jet p i k)
  have hφ : DeltaRing.frobeniusLift p = jetFrobeniusHom p ι :=
    DeltaRing.frobeniusLift_ofFrobeniusLiftExists _ _ _
  have h2 : jetFrobeniusHom p ι (jet p i k) =
      jet p i k ^ p + (p : FreeDeltaRing p ι) * jet p i (k + 1) := MvPolynomial.eval₂_X _ _ (i, k)
  rw [RingHom.congr_fun hφ (jet p i k), h2, add_right_inj] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h1.symm

/-- Iterated `δ` applied to `FreeDeltaRing.of p i` yields `FreeDeltaRing.jet p i k`. -/
theorem delta_iterate_of (i : ι) (k : ℕ) : (DeltaRing.delta p)^[k] (of p i) = jet p i k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, delta_jet]
variable {A : Type*} [CommRing A] [DeltaRing p A]
/-- Evaluation of `FreeDeltaRing p ι` at `v : ι → A` as a bundled `δ`-ring homomorphism. -/
@[expose] noncomputable def lift (v : ι → A) : FreeDeltaRing p ι →δ[p] A where
  toRingHom := MvPolynomial.eval₂Hom (Int.castRingHom A)
    fun ik : ι × ℕ ↦ (DeltaRing.delta p)^[ik.2] (v ik.1)
  map_delta' f := by
    let ev : FreeDeltaRing p ι →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A)
      fun ik : ι × ℕ ↦ (DeltaRing.delta p)^[ik.2] (v ik.1)
    let S : Subring (FreeDeltaRing p ι) := DeltaRing.compatSubring p ev
    refine MvPolynomial.induction_on (motive := fun q : FreeDeltaRing p ι ↦ q ∈ S) f
      (fun n ↦ by
        change (MvPolynomial.C n : FreeDeltaRing p ι) ∈ S
        rw [MvPolynomial.C_eq_smul_one, zsmul_one]; exact intCast_mem S n)
      (fun _ _ hP hQ ↦ S.add_mem hP hQ) fun _ ik hP ↦ S.mul_mem hP ?_
    change ev (DeltaRing.delta p (jet p ik.1 ik.2)) = DeltaRing.delta p (ev (jet p ik.1 ik.2))
    rw [delta_jet, show ev (jet p ik.1 (ik.2 + 1)) = _ from MvPolynomial.eval₂_X _ _ _,
      show ev (jet p ik.1 ik.2) = _ from MvPolynomial.eval₂_X _ _ _, Function.iterate_succ_apply']

/-- Universal property of `FreeDeltaRing p ι`: `(FreeDeltaRing p ι →δ[p] A) ≃ (ι → A)`. -/
@[expose] noncomputable def liftEquiv : (FreeDeltaRing p ι →δ[p] A) ≃ (ι → A) where
  toFun f i := f (of p i)
  invFun v := lift v
  left_inv f := by
    ext P; change (lift (fun i ↦ f (of p i))).toRingHom P = f.toRingHom P
    refine RingHom.congr_fun ((MvPolynomial.homEquiv (σ := ι × ℕ) (S := A)).injective ?_) P
    funext ⟨i, k⟩
    refine (MvPolynomial.eval₂_X (Int.castRingHom A)
      (fun ik : ι × ℕ ↦ (DeltaRing.delta p)^[ik.2] (f (of p ik.1))) (i, k)).trans ?_
    change (DeltaRing.delta p)^[k] (f (of p i)) = f (jet p i k)
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, ← f.map_delta, delta_jet]
  right_inv v := funext fun i ↦ MvPolynomial.eval₂_X _ _ (i, 0)

/-- The forward map of `FreeDeltaRing.liftEquiv` evaluates a morphism on generators `of p i`. -/
@[simp, grind =]
theorem liftEquiv_apply (f : FreeDeltaRing p ι →δ[p] A) (i : ι) : liftEquiv f i = f (of p i) := rfl

/-- The lifted morphism `liftEquiv.symm v` sends each generator `of p i` to `v i`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply_of (v : ι → A) (i : ι) : liftEquiv.symm v (of p i) = v i :=
  congrFun (liftEquiv.apply_symm_apply v) i

/-- The lifted morphism `liftEquiv.symm v` sends `jet p i k` to `δ^[k] (v i)`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply_jet (v : ι → A) (i : ι) (k : ℕ) :
    liftEquiv.symm v (jet p i k) = (DeltaRing.delta p)^[k] (v i) := by
  rw [← delta_iterate_of]
  induction k with
  | zero => exact liftEquiv_symm_apply_of v i
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      (liftEquiv.symm v).map_delta, ih]
end DeltaAPI
end FreeDeltaRing

namespace DeltaRing
/-- In every `δ`-ring `A`, `frobeniusLift p` commutes with `delta p`: `φ(δ(x)) = δ(φ(x))`. -/
theorem frobeniusLift_delta {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (x : A) : frobeniusLift p (delta p x) = delta p (frobeniusLift p x) := by
  let ev : FreeDeltaRing p Unit →δ[p] A := FreeDeltaRing.liftEquiv.symm (fun _ ↦ x)
  have hp : IsSMulRegular (FreeDeltaRing p Unit) (p : FreeDeltaRing p Unit) :=
    fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by simpa only [smul_eq_mul] using h)
  have hev := congrArg ev (frobeniusLift_delta_of_isSMulRegular hp (FreeDeltaRing.of p ()))
  rwa [ev.map_frobeniusLift, ev.map_delta, ev.map_delta, ev.map_frobeniusLift,
    FreeDeltaRing.liftEquiv_symm_apply_of (fun _ ↦ x) ()] at hev
section WittTwoHelpers
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
private theorem witt_ghostComponent_one (z : WittVector p A) :
    WittVector.ghostComponent 1 z = z.coeff 0 ^ p + (p : A) * z.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]; simp; ring

private theorem witt_add_coeff_one (x y : WittVector p A) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - carry p (x.coeff 0) (y.coeff 0) := by
  let X₀ : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ) := WittVector.mk p (MvPolynomial.X ⟨0, ·⟩)
  let Y₀ : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ) := WittVector.mk p (MvPolynomial.X ⟨1, ·⟩)
  have hS : (X₀ + Y₀).coeff 1 = X₀.coeff 1 + Y₀.coeff 1 - carry p (X₀.coeff 0) (Y₀.coeff 0) := by
    have hg := map_add (WittVector.ghostComponent (p := p) 1) X₀ Y₀
    rw [witt_ghostComponent_one, witt_ghostComponent_one, witt_ghostComponent_one,
      WittVector.add_coeff_zero, add_pow_eq_add_pow_add_p_mul_carry] at hg
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by linear_combination hg)
  let ev : MvPolynomial (Fin 2 × ℕ) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A)
    fun ik : Fin 2 × ℕ ↦ if ik.1 = 0 then x.coeff ik.2 else y.coeff ik.2
  have hX : WittVector.map ev X₀ = x := by
    ext k; rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, k)
  have hY : WittVector.map ev Y₀ = y := by
    ext k; rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (1, k)
  have hev := congrArg ev hS
  rw [← WittVector.map_coeff, map_add (WittVector.map ev), hX, hY, map_sub, map_add,
    map_carry] at hev
  rwa [show ev (X₀.coeff 0) = x.coeff 0 from MvPolynomial.eval₂_X _ _ (0, 0),
    show ev (X₀.coeff 1) = x.coeff 1 from MvPolynomial.eval₂_X _ _ (0, 1),
    show ev (Y₀.coeff 0) = y.coeff 0 from MvPolynomial.eval₂_X _ _ (1, 0),
    show ev (Y₀.coeff 1) = y.coeff 1 from MvPolynomial.eval₂_X _ _ (1, 1)] at hev

private theorem truncatedWittTwo_add_coeff_one (x y : TruncatedWittVector p 2 A) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - carry p (x.coeff 0) (y.coeff 0) := by
  change (WittVector.truncateFun 2 (x.out + y.out)).coeff 1 = _
  rw [WittVector.coeff_truncateFun, Fin.val_one, witt_add_coeff_one]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (TruncatedWittVector.coeff_out x 1) (TruncatedWittVector.coeff_out y 1))
    (congrArg₂ (carry p) (TruncatedWittVector.coeff_out x 0) (TruncatedWittVector.coeff_out y 0))

private theorem truncatedWittTwo_mul_coeff_one (x y : TruncatedWittVector p 2 A) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 +
      (p : A) * x.coeff 1 * y.coeff 1 := by
  change (WittVector.truncateFun 2 (x.out * y.out)).coeff 1 = _
  rw [WittVector.coeff_truncateFun, Fin.val_one, WittVector.mul_coeff_one,
    ← TruncatedWittVector.coeff_out x 0, ← TruncatedWittVector.coeff_out y 0,
    ← TruncatedWittVector.coeff_out x 1, ← TruncatedWittVector.coeff_out y 1]; rfl
end WittTwoHelpers
/-- Joyal's `W₂`-section `a ↦ (a, δ(a))` from `A` to `TruncatedWittVector p 2 A`. -/
@[expose]
noncomputable def wittTwoSection (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] :
    A →+* TruncatedWittVector p 2 A where
  toFun a := TruncatedWittVector.mk p fun i ↦ if i = 0 then a else delta p a
  map_zero' := TruncatedWittVector.ext <| Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  map_one' := TruncatedWittVector.ext <| Fin.forall_fin_two.mpr
    ⟨by simp only [TruncatedWittVector.coeff_mk, ↓reduceIte]
        exact (WittVector.one_coeff_zero p A).symm,
     by simp only [TruncatedWittVector.coeff_mk, one_ne_zero, ↓reduceIte, delta_one]
        exact (WittVector.one_coeff_eq_of_pos p A 1 one_pos).symm⟩
  map_add' a b := TruncatedWittVector.ext <| Fin.forall_fin_two.mpr
    ⟨by change _ = (WittVector.truncateFun 2 (_ + _)).coeff 0
        rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.add_coeff_zero,
          ← Fin.val_zero (n := 2), TruncatedWittVector.coeff_out, TruncatedWittVector.coeff_out]
        simp, by simp [truncatedWittTwo_add_coeff_one, delta_add]⟩
  map_mul' a b := TruncatedWittVector.ext <| Fin.forall_fin_two.mpr
    ⟨by change _ = (WittVector.truncateFun 2 (_ * _)).coeff 0
        rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.mul_coeff_zero,
          ← Fin.val_zero (n := 2), TruncatedWittVector.coeff_out, TruncatedWittVector.coeff_out]
        simp, by simp [truncatedWittTwo_mul_coeff_one, delta_mul]⟩

/-- Constructs `DeltaRing p A` from a section `s : A →+* TruncatedWittVector p 2 A` of `coeff 0`. -/
@[expose, instance_reducible]
def ofWittTwoSection (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    (s : A →+* TruncatedWittVector p 2 A) (hs : ∀ a : A, (s a).coeff 0 = a) : DeltaRing p A where
  delta' a := (s a).coeff 1; delta_zero' := by simp
  delta_one' := by rw [map_one]; exact WittVector.one_coeff_eq_of_pos p A 1 one_pos
  delta_add' x y := by rw [map_add, truncatedWittTwo_add_coeff_one, hs x, hs y]
  delta_mul' x y := by rw [map_mul, truncatedWittTwo_mul_coeff_one, hs x, hs y]
section WittTwoAPI
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
/-- The zeroth Witt coordinate of `wittTwoSection p A a` is `a`. -/
@[simp, grind =] theorem wittTwoSection_coeff_zero [DeltaRing p A] (a : A) :
    (wittTwoSection p A a).coeff 0 = a := rfl

/-- The first Witt coordinate of `wittTwoSection p A a` is `delta p a`. -/
@[simp, grind =] theorem wittTwoSection_coeff_one [DeltaRing p A] (a : A) :
    (wittTwoSection p A a).coeff 1 = delta p a := rfl

/-- The `p`-derivation induced by a `W₂`-section `s` sends `a` to `(s a).coeff 1`. -/
@[simp] theorem delta_ofWittTwoSection (s : A →+* TruncatedWittVector p 2 A)
    (hs : ∀ a : A, (s a).coeff 0 = a) (a : A) :
    @delta p _ A _ (ofWittTwoSection p s hs) a = (s a).coeff 1 := rfl

/-- Joyal's `W₂`-section equivalence between `DeltaRing p A` and sections of `coeff 0`. -/
@[expose] noncomputable def equivWittTwoSection :
    DeltaRing p A ≃ { s : A →+* TruncatedWittVector p 2 A // ∀ a : A, (s a).coeff 0 = a } where
  toFun inst := ⟨@wittTwoSection p _ A _ inst, fun a ↦ @wittTwoSection_coeff_zero p _ A _ inst a⟩
  invFun s := ofWittTwoSection p s.val s.property
  left_inv inst := by ext a; rfl
  right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| RingHom.ext fun a ↦
    TruncatedWittVector.ext (Fin.forall_fin_two.mpr ⟨(hs a).symm, rfl⟩)

/-- The forward map of `equivWittTwoSection` sends a `δ`-ring instance to `wittTwoSection`. -/
@[simp, grind =] theorem equivWittTwoSection_apply_coe (inst : DeltaRing p A) :
    (equivWittTwoSection inst : A →+* TruncatedWittVector p 2 A) = @wittTwoSection p _ A _ inst :=
  rfl

/-- The inverse map of `equivWittTwoSection` constructs a `δ`-ring via `ofWittTwoSection`. -/
@[simp, grind =] theorem equivWittTwoSection_symm_apply
    (s : { s : A →+* TruncatedWittVector p 2 A // ∀ a : A, (s a).coeff 0 = a }) :
    equivWittTwoSection.symm s = ofWittTwoSection p s.val s.property := rfl
end WittTwoAPI
/-- An element `d` of a `δ`-ring `A` is *distinguished* if `δ(d)` is a unit in `A`. -/
@[expose]
def IsDistinguished (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] (d : A) :
    Prop := IsUnit (delta p d)
section Distinguished
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
/-- Characterization of `IsDistinguished p d` as `IsUnit (delta p d)`. -/
@[simp, grind =]
theorem isDistinguished_iff {d : A} : IsDistinguished p d ↔ IsUnit (delta p d) := Iff.rfl

/-- If `d` is distinguished in `A`, then `(p : A)` lies in the ideal `(d, φ(d))`. -/
theorem IsDistinguished.p_mem_span_frobeniusLift {d : A} (hd : IsDistinguished p d) :
    (p : A) ∈ Ideal.span {d, frobeniusLift p d} := by
  obtain ⟨u, hu⟩ := hd
  have hpow : d ^ p = d ^ (p - 1) * d := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]
  have hp_eq : (p : A) = ↑u⁻¹ * frobeniusLift p d - (↑u⁻¹ * d ^ (p - 1)) * d := by
    have hφ := frobeniusLift_apply (p := p) d; rw [← hu, hpow] at hφ
    calc (p : A) = (p : A) * (u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = ((frobeniusLift p d - d ^ (p - 1) * d) * ↑u⁻¹) := by rw [hφ]; ring
      _ = ↑u⁻¹ * frobeniusLift p d - (↑u⁻¹ * d ^ (p - 1)) * d := by ring
  rw [hp_eq]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- Over `(p, d) ⊆ Ideal.jacobson ⊥`, `d` is distinguished iff `p ∈ (d, φ(d))`. -/
theorem isDistinguished_iff_p_mem_span {d : A} (hp : (p : A) ∈ Ideal.jacobson ⊥)
    (hd : d ∈ Ideal.jacobson ⊥) :
    IsDistinguished p d ↔ (p : A) ∈ Ideal.span {d, frobeniusLift p d} := by
  refine ⟨fun h ↦ h.p_mem_span_frobeniusLift, fun hmem ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out; let J : Ideal A := Ideal.jacobson ⊥
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
  have hφd : frobeniusLift p d ∈ J := frobeniusLift_apply (p := p) d ▸
    J.add_mem (J.pow_mem_of_mem hd _ hp_prime.pos) (J.mul_mem_right _ hp)
  have hcarry : carry p (a * d) (b * frobeniusLift p d) ∈ J :=
    J.sum_mem fun _ hi ↦ J.mul_mem_right _
      (J.mul_mem_left _ (J.pow_mem_of_mem (J.mul_mem_left _ hd) _ (Finset.mem_Ioo.mp hi).1))
  have hδ : delta p (a * d + b * frobeniusLift p d) = delta p (p : A) := congrArg (delta p) hab
  rw [delta_natCast_p, delta_add, delta_mul, delta_mul, ← frobeniusLift_delta,
    frobeniusLift_apply] at hδ
  have hpow_δ : delta p d ^ p = delta p d ^ (p - 1) * delta p d := by
    rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_lt.le]
  let c : A := a ^ p + b ^ p * delta p d ^ (p - 1)
  have hdiff : c * delta p d - 1 = carry p (a * d) (b * frobeniusLift p d) - (p : A) ^ (p - 1) -
      (d ^ p * delta p a + frobeniusLift p d ^ p * delta p b) - (p : A) * (delta p a * delta p d +
      delta p b * (delta p d ^ p + (p : A) * delta p (delta p d)) +
      b ^ p * delta p (delta p d)) := by dsimp only [c]; linear_combination hδ - b ^ p * hpow_δ
  have hdiff_mem : c * delta p d - 1 ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]; change c * delta p d - 1 ∈ J; rw [hdiff]
    exact J.sub_mem (J.sub_mem (J.sub_mem hcarry
      (J.pow_mem_of_mem hp _ (Nat.sub_pos_of_lt hp_prime.one_lt)))
      (J.add_mem (J.mul_mem_right _ (J.pow_mem_of_mem hd _ hp_prime.pos))
        (J.mul_mem_right _ (J.pow_mem_of_mem hφd _ hp_prime.pos))))
      (J.mul_mem_right _ hp)
  exact isDistinguished_iff.mpr
    (isUnit_of_mul_isUnit_right (Ideal.isUnit_of_sub_one_mem_jacobson _ hdiff_mem))

/-- Over `(p, d) ⊆ Ideal.jacobson ⊥`, `u * d` is distinguished iff `d` is for any unit `u`. -/
theorem isDistinguished_mul_of_isUnit_iff {d : A} (hp : (p : A) ∈ Ideal.jacobson ⊥)
    (hd : d ∈ Ideal.jacobson ⊥) {u : A} (hu : IsUnit u) :
    IsDistinguished p (u * d) ↔ IsDistinguished p d := by
  rw [isDistinguished_iff_p_mem_span hp (Ideal.mul_mem_left _ u hd),
    isDistinguished_iff_p_mem_span hp hd]
  obtain ⟨u₀, rfl⟩ := hu; obtain ⟨v₀, hv₀⟩ := u₀.isUnit.map (frobeniusLift p)
  suffices Ideal.span {(u₀ : A) * d, frobeniusLift p ((u₀ : A) * d)} =
      Ideal.span {d, frobeniusLift p d} by rw [this]
  apply le_antisymm <;> rw [Ideal.span_le] <;> intro x hx <;>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Set.mem_singleton_iff.mp hx, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [show x = ↑u₀⁻¹ * ((u₀ : A) * x) by simp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Set.mem_singleton_iff.mp hx, show frobeniusLift p d =
        ↑v₀⁻¹ * frobeniusLift p ((u₀ : A) * d) by rw [map_mul, ← hv₀, Units.inv_mul_cancel_left]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- When `(p : A) ∈ Ideal.jacobson ⊥`, `(p : A)` is distinguished. -/
theorem isDistinguished_natCast_p (hp : (p : A) ∈ Ideal.jacobson ⊥) :
    IsDistinguished p (p : A) := by
  rw [isDistinguished_iff, delta_natCast_p]
  have hpow : (p : A) ^ (p - 1) ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    exact (Ideal.jacobson ⊥).pow_mem_of_mem hp _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  refine Ideal.isUnit_of_sub_one_mem_jacobson _ ?_
  rw [sub_sub_cancel_left]; exact (Ring.jacobson A).neg_mem hpow
end Distinguished

section Witnesses
variable (p : ℕ) [Fact p.Prime]
/-- Prime ideal instance on `Ideal.span {(p : ℤ)}` for `[Fact p.Prime]`. -/
scoped instance instIsPrimeSpanIntNatCast : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)

/-- Canonical `δ`-ring structure on the local ring `ℤ_{(p)}` at `(p) ⊂ ℤ` with `φ = id`. -/
noncomputable scoped instance instLocalizationAtPrimeInt :
    DeltaRing p (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; let R := Localization.AtPrime P
  have : IsDomain R :=
    IsLocalization.isDomain_of_le_nonZeroDivisors R P.primeCompl_le_nonZeroDivisors
  have hpR : (p : R) ≠ 0 := by
    rw [← map_natCast (algebraMap ℤ R), ← map_zero (algebraMap ℤ R)]
    exact (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors).ne
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine ofFrobeniusLiftExists p
    (fun _ _ h ↦ mul_left_cancel₀ hpR (by simpa only [smul_eq_mul] using h))
    (RingHom.id R) fun x ↦ ?_
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj P.primeCompl x
  obtain ⟨u, hu⟩ := IsLocalization.map_units R s
  have hdvd : (p : ℤ) ∣ a * (s : ℤ) ^ (p - 1) - a ^ p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hs : ((s : ℤ) : ZMod p) ≠ 0 := fun hd ↦
      s.property (Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd))
    push_cast; rw [ZMod.pow_card_sub_one_eq_one hs, ZMod.pow_card, mul_one, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨algebraMap ℤ R k * ↑(u ^ p)⁻¹, (u ^ p).isUnit.mul_left_injective ?_⟩
  have hxs : x * u = algebraMap ℤ R a := hu ▸ hx
  have hxu_id : x * (u : R) ^ p = algebraMap ℤ R (a * (s : ℤ) ^ (p - 1)) := by
    rw [show (u : R) ^ p = (u : R) * (u : R) ^ (p - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le],
      ← mul_assoc, hxs, hu, ← map_pow, ← map_mul]
  dsimp only [Units.val_pow_eq_pow_val]
  rw [RingHom.id_apply, add_mul, hxu_id, show x ^ p * (u : R) ^ p = algebraMap ℤ R (a ^ p) by
      rw [← mul_pow, hxs, map_pow], mul_assoc,
    show algebraMap ℤ R k * ↑(u ^ p)⁻¹ * (u : R) ^ p = algebraMap ℤ R k by
      rw [mul_assoc, ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one],
    ← map_natCast (algebraMap ℤ R), ← map_mul, ← map_add]
  exact congrArg (algebraMap ℤ R) (by linear_combination hk)

/-- Positive and negative witnesses for `DeltaRing.IsDistinguished` on the nontrivial `ℤ_{(p)}`. -/
theorem exists_isDistinguished_and_not_isDistinguished_localization :
    let R := Localization.AtPrime (Ideal.span {(p : ℤ)})
    (p : R) ∈ Ideal.jacobson ⊥ ∧ IsDistinguished p (p : R) ∧ ¬ IsDistinguished p (0 : R) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; let R := Localization.AtPrime P
  have : IsDomain R :=
    IsLocalization.isDomain_of_le_nonZeroDivisors R P.primeCompl_le_nonZeroDivisors
  have hp_jac : (p : R) ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, ← Int.cast_natCast p,
      ← map_intCast (algebraMap ℤ R), IsLocalization.AtPrime.to_map_mem_maximal_iff R P]
    exact Ideal.mem_span_singleton_self (p : ℤ)
  exact ⟨hp_jac, isDistinguished_natCast_p hp_jac, by rw [isDistinguished_iff, delta_zero]; simp⟩

/-- Positive and negative `δ`-compatibility witnesses on the nontrivial `FreeDeltaRing p PUnit`. -/
theorem exists_compat_and_noncompat_ringHom_freeDeltaRing :
    (∃ f : FreeDeltaRing p PUnit →+* ℤ, compatSubring p f = ⊤) ∧
      (∃ g : FreeDeltaRing p PUnit →+* ℤ, compatSubring p g ≠ ⊤) := by
  refine ⟨⟨(FreeDeltaRing.liftEquiv.symm (fun _ ↦ (0 : ℤ))).toRingHom,
    eq_top_iff.mpr fun x _ ↦ (FreeDeltaRing.liftEquiv.symm (fun _ ↦ (0 : ℤ))).map_delta x⟩, ?_⟩
  let g : FreeDeltaRing p PUnit →+* ℤ :=
    MvPolynomial.eval₂Hom (RingHom.id ℤ) fun ik : PUnit × ℕ ↦ if ik.2 = 1 then (1 : ℤ) else 0
  refine ⟨g, fun htop ↦ ?_⟩
  have hmem : FreeDeltaRing.of p PUnit.unit ∈ compatSubring p g := htop ▸ Subring.mem_top _
  rw [mem_compatSubring_iff, FreeDeltaRing.of_def, FreeDeltaRing.delta_jet,
    show g (FreeDeltaRing.jet p PUnit.unit 0) = 0 from MvPolynomial.eval₂_X _ _ _,
    show g (FreeDeltaRing.jet p PUnit.unit 1) = 1 from MvPolynomial.eval₂_X _ _ _,
    delta_zero] at hmem
  exact one_ne_zero hmem
end Witnesses
end DeltaRing
