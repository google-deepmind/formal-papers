module

public import PaperLib.RingTheory.Nilpotent.Levitzki
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.RingTheory.Nilpotent.NilpotencyClass
import PaperLib.RingTheory.Nilpotent.UpperTriangular

/-!
# Symmetric, Reversible, Semicommutative, `2`-Primal, and NI Rings

We formalize the noncommutative zero-product symmetry and nilpotency-radical hierarchy
`IsReduced → Ring.IsSymmetric → Ring.IsReversible → Ring.IsSemicommutative → Ring.IsTwoPrimal →
Ring.IsNI`, together with isomorphism invariance, direct product closure, ideal and quotient
characterizations, and `[Nontrivial]` strict separation witnesses (`DualNumber ℤ`,
`Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)`, and `Matrix (Fin 2) (Fin 2) ℚ`).

## Main declarations

* `Ring.IsSymmetric`, `Ring.IsReversible`, `Ring.IsSemicommutative`, `Ring.IsTwoPrimal`,
  `Ring.IsNI`, `Ring.isTwoPrimal_iff_setOf_isNilpotent_eq`, `Ring.isNI_iff_setOf_isNilpotent_eq`,
  `Ring.isNI_iff_add_and_mul_mem`, `Ring.isNI_iff_exists_twoSided_ideal`, `Ring.nilpotentIdeal`,
  `Ring.nilpotentIdeal_eq_upperNilradical`, `Ring.isTwoPrimal_iff_isReduced_quotient`.
* `IsReduced.toIsSymmetric`, `Ring.IsSymmetric.toIsReversible`,
  `Ring.IsReversible.toIsSemicommutative`, `Ring.IsSemicommutative.foldl_mul_eq_zero`,
  `Ring.IsSemicommutative.isStronglyNilpotent_of_isNilpotent`,
  `Ring.IsSemicommutative.toIsTwoPrimal`, `Ring.IsTwoPrimal.toIsNI`.
* `MulEquiv.isSymmetric_iff`, `MulEquiv.isReversible_iff`, `MulEquiv.isSemicommutative_iff`,
  `RingEquiv.isSymmetric_iff`, `RingEquiv.isReversible_iff`, `RingEquiv.isSemicommutative_iff`,
  `RingEquiv.isTwoPrimal_iff`, `RingEquiv.isNI_iff`, `Prod.isSymmetric_iff`,
  `Prod.isReversible_iff`, `Prod.isSemicommutative_iff`, `Prod.isTwoPrimal_iff`, `Prod.isNI_iff`,
  `Pi.isSymmetric_iff`, `Pi.isReversible_iff`, `Pi.isSemicommutative_iff`, `Pi.isTwoPrimal_iff`,
  `Pi.isNI_iff`.
* `DualNumber.not_isReduced_int`, `DualNumber.isSymmetric_and_not_isReduced_int`,
  `Matrix.strictUpperTriangularIdealRat`,
  `Matrix.primeRadical_blockTriangularSubalgebra_fin_two_rat`,
  `Matrix.isTwoPrimal_and_not_isSemicommutative_fin_two_rat`, `Matrix.not_isNI_fin_two_rat`.
-/
@[expose] public section

/-! ### Classes of the Reduced-to-NI Hierarchy -/

namespace Ring

section MulZero
variable (R : Type*) [Mul R] [Zero R]
/-- A magma with zero `R` is *symmetric* (Lambek) if `a * b * c = 0` implies `a * c * b = 0`. -/
class IsSymmetric : Prop where
  /-- Zero-product permutation of the right two factors: `a * b * c = 0 → a * c * b = 0`. -/
  mul_zero_symm : ∀ ⦃a b c : R⦄, a * b * c = 0 → a * c * b = 0

/-- A magma with zero `R` is *reversible* (Cohn) if `a * b = 0` implies `b * a = 0`. -/
class IsReversible : Prop where
  /-- Symmetry of the two-factor zero-product relation: `a * b = 0 → b * a = 0`. -/
  mul_zero_comm : ∀ ⦃a b : R⦄, a * b = 0 → b * a = 0

/-- A magma with zero `R` is *semicommutative* (or has the *insertion-of-factors-property*) if
`a * b = 0` implies `a * r * b = 0` for all `r : R`. -/
class IsSemicommutative : Prop where
  /-- Insertion-of-factors property for zero products: `a * b = 0 → ∀ r : R, a * r * b = 0`. -/
  mul_zero_insert : ∀ ⦃a b : R⦄, a * b = 0 → ∀ r : R, a * r * b = 0
end MulZero

section MulZeroAPI
variable {R : Type*} [Mul R] [Zero R]
/-- Characterization of `Ring.IsSymmetric R`: `a * b * c = 0` implies `a * c * b = 0`. -/
@[grind =] theorem isSymmetric_iff :
    Ring.IsSymmetric R ↔ ∀ ⦃a b c : R⦄, a * b * c = 0 → a * c * b = 0 :=
        ⟨fun h ↦ h.mul_zero_symm, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Ring.IsReversible R`: `a * b = 0` implies `b * a = 0`. -/
@[grind =] theorem isReversible_iff :
    Ring.IsReversible R ↔ ∀ ⦃a b : R⦄, a * b = 0 → b * a = 0 :=
        ⟨fun h ↦ h.mul_zero_comm, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Ring.IsSemicommutative R`: `a * b = 0` implies `a * r * b = 0` for all
`r : R`. -/
@[grind =] theorem isSemicommutative_iff :
    Ring.IsSemicommutative R ↔ ∀ ⦃a b : R⦄, a * b = 0 → ∀ r : R, a * r * b = 0 :=
  ⟨fun h ↦ h.mul_zero_insert, fun h ↦ ⟨h⟩⟩

/-- In a reversible magma with zero, `a * b = 0` and `b * a = 0` are equivalent. -/
theorem mul_eq_zero_comm [Ring.IsReversible R] {a b : R} : a * b = 0 ↔ b * a = 0 :=
  ⟨fun h ↦ IsReversible.mul_zero_comm h, fun h ↦ IsReversible.mul_zero_comm h⟩
end MulZeroAPI
/-- Every commutative magma with zero is reversible (`b * a = a * b`). -/
instance instIsReversibleOfCommMagma {R : Type*} [CommMagma R] [Zero R] : Ring.IsReversible R :=
  ⟨fun {a b} h ↦ mul_comm b a ▸ h⟩

/-- Every commutative semigroup with zero is symmetric (`a * c * b = a * b * c`). -/
instance instIsSymmetricOfCommSemigroup {R : Type*} [CommSemigroup R] [Zero R] :
    Ring.IsSymmetric R := ⟨fun {a b c} h ↦ mul_right_comm a c b ▸ h⟩

section SemiringClasses
variable (R : Type*) [Semiring R]
/-- A unital semiring `R` is *`2`-primal* (Birkenmeier–Heatherly–Lee) if every nilpotent element of
`R` belongs to the Baer–McCoy prime radical `Ring.primeRadical R`. -/
class IsTwoPrimal : Prop where
  /-- Every nilpotent element belongs to `Ring.primeRadical R`. -/
  mem_primeRadical_of_isNilpotent : ∀ ⦃a : R⦄, IsNilpotent a → a ∈ Ring.primeRadical R

/-- A unital semiring `R` is an *NI semiring* (Marks) if every nilpotent element of `R` belongs to
Kőthe's upper nilradical `Ring.upperNilradical R`. -/
class IsNI : Prop where
  /-- Every nilpotent element belongs to `Ring.upperNilradical R`. -/
  mem_upperNilradical_of_isNilpotent : ∀ ⦃a : R⦄, IsNilpotent a → a ∈ Ring.upperNilradical R
end SemiringClasses

section SemiringClassAPI
variable {R : Type*} [Semiring R]
/-- Characterization of `Ring.IsTwoPrimal R`: every nilpotent element lies in
`Ring.primeRadical R`. -/
@[grind =] theorem isTwoPrimal_iff :
    Ring.IsTwoPrimal R ↔ ∀ ⦃a : R⦄, IsNilpotent a → a ∈ Ring.primeRadical R :=
  ⟨fun h ↦ h.mem_primeRadical_of_isNilpotent, fun h ↦ ⟨h⟩⟩

/-- In a `2`-primal semiring `R`, an element belongs to `Ring.primeRadical R` if and only if it is
nilpotent. -/
theorem IsTwoPrimal.mem_primeRadical_iff_isNilpotent [Ring.IsTwoPrimal R] {a : R} :
    a ∈ Ring.primeRadical R ↔ IsNilpotent a :=
  ⟨fun ha ↦ (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp ha).isNilpotent,
    fun ha ↦ IsTwoPrimal.mem_primeRadical_of_isNilpotent ha⟩

/-- In a `2`-primal semiring `R`, strong nilpotence coincides with ordinary nilpotence. -/
theorem IsTwoPrimal.isStronglyNilpotent_iff_isNilpotent [Ring.IsTwoPrimal R] {a : R} :
    IsStronglyNilpotent a ↔ IsNilpotent a := by
  rw [← Ring.mem_primeRadical_iff_isStronglyNilpotent, IsTwoPrimal.mem_primeRadical_iff_isNilpotent]

/-- `R` is `2`-primal if and only if `{a : R | IsNilpotent a} = Ring.primeRadical R`. -/
theorem isTwoPrimal_iff_setOf_isNilpotent_eq :
    Ring.IsTwoPrimal R ↔ {a : R | IsNilpotent a} = (Ring.primeRadical R : Set R) := by
  rw [isTwoPrimal_iff, Set.ext_iff]
  exact ⟨fun h a ↦ ⟨fun ha ↦ h ha,
    fun ha ↦ (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp ha).isNilpotent⟩,
    fun h a ha ↦ (h a).mp ha⟩

/-- Characterization of `Ring.IsNI R`: every nilpotent element lies in `Ring.upperNilradical R`. -/
@[grind =] theorem isNI_iff :
    Ring.IsNI R ↔ ∀ ⦃a : R⦄, IsNilpotent a → a ∈ Ring.upperNilradical R :=
  ⟨fun h ↦ h.mem_upperNilradical_of_isNilpotent, fun h ↦ ⟨h⟩⟩

/-- In an NI semiring `R`, an element belongs to `Ring.upperNilradical R` if and only if it is
nilpotent. -/
theorem IsNI.mem_upperNilradical_iff_isNilpotent [Ring.IsNI R] {a : R} :
    a ∈ Ring.upperNilradical R ↔ IsNilpotent a :=
  ⟨Ring.isNilpotent_of_mem_upperNilradical, fun ha ↦ IsNI.mem_upperNilradical_of_isNilpotent ha⟩

/-- `R` is an NI semiring if and only if `{a : R | IsNilpotent a} = Ring.upperNilradical R`. -/
theorem isNI_iff_setOf_isNilpotent_eq :
    Ring.IsNI R ↔ {a : R | IsNilpotent a} = (Ring.upperNilradical R : Set R) := by
  rw [isNI_iff, Set.ext_iff]
  exact ⟨fun h a ↦ ⟨fun ha ↦ h ha, Ring.isNilpotent_of_mem_upperNilradical⟩,
    fun h a ha ↦ (h a).mp ha⟩

variable (R) in
/-- In every unital semiring `R`, `Ring.primeRadical R ≤ Ring.upperNilradical R`. -/
theorem primeRadical_le_upperNilradical : Ring.primeRadical R ≤ Ring.upperNilradical R :=
  (Ring.primeRadical_le_levitzkiRadical R).trans (Ring.levitzkiRadical_le_upperNilradical R)

variable (R) in
/-- Every `2`-primal semiring is an NI semiring. -/
theorem isNI_of_isTwoPrimal [Ring.IsTwoPrimal R] : Ring.IsNI R :=
  ⟨fun {_} ha ↦ primeRadical_le_upperNilradical R (IsTwoPrimal.mem_primeRadical_of_isNilpotent ha)⟩

/-- Every `2`-primal semiring is an NI semiring. -/
instance IsTwoPrimal.toIsNI [Ring.IsTwoPrimal R] : Ring.IsNI R := isNI_of_isTwoPrimal R

/-- **Ideal-Closure Characterization of NI Semirings**: `R` is an NI semiring iff `{a | IsNilpotent
a}` is closed under addition, left multiplication, and right multiplication by `R`. -/
theorem isNI_iff_add_and_mul_mem :
    Ring.IsNI R ↔
      (∀ ⦃a b : R⦄, IsNilpotent a → IsNilpotent b → IsNilpotent (a + b)) ∧
        (∀ (r : R) ⦃a : R⦄, IsNilpotent a → IsNilpotent (r * a)) ∧
        (∀ (r : R) ⦃a : R⦄, IsNilpotent a → IsNilpotent (a * r)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hadd, hleft, hright⟩ ↦ ⟨fun {_} ha ↦ ?_⟩⟩
  · have : Ring.IsNI R := h
    exact ⟨fun {_ _} ha hb ↦ IsNI.mem_upperNilradical_iff_isNilpotent.mp <|
        (Ring.upperNilradical R).add_mem (IsNI.mem_upperNilradical_of_isNilpotent ha)
          (IsNI.mem_upperNilradical_of_isNilpotent hb),
      fun r {_} ha ↦ IsNI.mem_upperNilradical_iff_isNilpotent.mp <|
        (Ring.upperNilradical R).mul_mem_left r (IsNI.mem_upperNilradical_of_isNilpotent ha),
      fun r {_} ha ↦ IsNI.mem_upperNilradical_iff_isNilpotent.mp <|
        (Ring.upperNilradical R).mul_mem_right r (IsNI.mem_upperNilradical_of_isNilpotent ha)⟩
  · let I : Ideal R := ⟨⟨⟨{x : R | IsNilpotent x}, fun hx hy ↦ hadd hx hy⟩, IsNilpotent.zero⟩,
      fun r {x} hx ↦ smul_eq_mul r x ▸ hleft r hx⟩
    exact (@Ring.le_upperNilradical_of_forall_isNilpotent R _ I ⟨fun r hx ↦ hright r hx⟩
      fun _ hx ↦ hx) ha

/-- `R` is an NI semiring iff `{a : R | IsNilpotent a}` is the carrier of a two-sided ideal. -/
theorem isNI_iff_exists_twoSided_ideal :
    Ring.IsNI R ↔ ∃ I : Ideal R, I.IsTwoSided ∧ (I : Set R) = {a : R | IsNilpotent a} := by
  refine ⟨fun h ↦ ⟨Ring.upperNilradical R, inferInstance,
    (isNI_iff_setOf_isNilpotent_eq.mp h).symm⟩, fun ⟨I, hI2, hIset⟩ ↦ ⟨fun {a} ha ↦ ?_⟩⟩
  exact (@Ring.le_upperNilradical_of_forall_isNilpotent R _ I hI2
    fun x hx ↦ (Set.ext_iff.mp hIset x).mp hx) ((Set.ext_iff.mp hIset a).mpr ha)

variable (R) in
/-- The two-sided ideal of all nilpotent elements in an NI semiring `R`. -/
def nilpotentIdeal [Ring.IsNI R] : Ideal R where
  carrier := {a : R | IsNilpotent a}
  zero_mem' := IsNilpotent.zero
  add_mem' ha hb := (isNI_iff_add_and_mul_mem.mp inferInstance).1 ha hb
  smul_mem' r {_} ha := smul_eq_mul r _ ▸ (isNI_iff_add_and_mul_mem.mp inferInstance).2.1 r ha

variable (R) in
/-- Definitional carrier equality for `Ring.nilpotentIdeal R`. -/
theorem nilpotentIdeal_def [Ring.IsNI R] :
    (Ring.nilpotentIdeal R : Set R) = {a : R | IsNilpotent a} := rfl

/-- An element of an NI semiring `R` lies in `Ring.nilpotentIdeal R` if and only if it is
nilpotent. -/
@[simp, grind =] theorem mem_nilpotentIdeal_iff [Ring.IsNI R] {a : R} :
    a ∈ Ring.nilpotentIdeal R ↔ IsNilpotent a := Iff.rfl

/-- `Ring.nilpotentIdeal R` is a two-sided ideal in any NI semiring `R`. -/
instance instIsTwoSidedNilpotentIdeal [Ring.IsNI R] : (Ring.nilpotentIdeal R).IsTwoSided :=
  ⟨fun {_} r ha ↦ (isNI_iff_add_and_mul_mem.mp inferInstance).2.2 r ha⟩

variable (R) in
/-- In any NI semiring `R`, `Ring.nilpotentIdeal R` equals `Ring.upperNilradical R`. -/
theorem nilpotentIdeal_eq_upperNilradical [Ring.IsNI R] :
    Ring.nilpotentIdeal R = Ring.upperNilradical R := by
  ext a; rw [mem_nilpotentIdeal_iff, IsNI.mem_upperNilradical_iff_isNilpotent]
end SemiringClassAPI
end Ring

/-! ### Implication Chain and Quotient Characterization -/

section ImplicationChain
/-- Every reduced monoid with zero is symmetric (Lambek). -/
theorem Ring.isSymmetric_of_isReduced (R : Type*) [MonoidWithZero R] [IsReduced R] :
    Ring.IsSymmetric R := by
  have hrev : ∀ {u v : R}, u * v = 0 → v * u = 0 := fun {u v} huv ↦
    IsReduced.eq_zero _ ⟨2, by rw [sq, mul_assoc, ← mul_assoc u v u, huv, zero_mul, mul_zero]⟩
  have hins : ∀ {u v : R}, u * v = 0 → ∀ r : R, u * r * v = 0 := fun {u v} huv r ↦
    IsReduced.eq_zero _ ⟨2, by
      calc (u * r * v) ^ 2 = u * r * (v * u) * r * v := by rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [hrev huv, mul_zero, zero_mul, zero_mul]⟩
  refine ⟨fun {a b c} habc ↦ IsReduced.eq_zero _ ⟨2, ?_⟩⟩
  have h1 : c * a * b = 0 := mul_assoc c a b ▸ hrev habc
  have h2 : c * (a * c * b) = 0 := by simpa only [mul_assoc] using hins h1 c
  calc (a * c * b) ^ 2 = (a * c * b) * a * c * b := by rw [sq]; simp only [mul_assoc]
    _ = 0 := by rw [hins (hrev h2) a, zero_mul]

namespace IsReduced
/-- Every reduced monoid with zero is symmetric. -/
instance toIsSymmetric {R : Type*} [MonoidWithZero R] [IsReduced R] :
    Ring.IsSymmetric R := Ring.isSymmetric_of_isReduced R
end IsReduced

/-- Every symmetric unital magma with zero is reversible (`1 * a * b = 0 → 1 * b * a = 0`). -/
theorem Ring.isReversible_of_isSymmetric (R : Type*) [MulOneClass R] [Zero R]
    [Ring.IsSymmetric R] : Ring.IsReversible R :=
  ⟨fun {_ _} hab ↦ by
    simpa only [one_mul] using Ring.IsSymmetric.mul_zero_symm (a := (1 : R)) (by rw [one_mul, hab])⟩

namespace Ring.IsSymmetric
/-- Every symmetric unital magma with zero is reversible. -/
instance toIsReversible {R : Type*} [MulOneClass R] [Zero R]
    [Ring.IsSymmetric R] : Ring.IsReversible R := Ring.isReversible_of_isSymmetric R
end Ring.IsSymmetric

/-- Every reversible semigroup with zero is semicommutative. -/
theorem Ring.isSemicommutative_of_isReversible (R : Type*) [SemigroupWithZero R]
    [Ring.IsReversible R] : Ring.IsSemicommutative R :=
  ⟨fun {_ _} hab r ↦ Ring.IsReversible.mul_zero_comm <| by
    rw [← mul_assoc, Ring.IsReversible.mul_zero_comm hab, zero_mul]⟩

namespace Ring.IsReversible
/-- Every reversible semigroup with zero is semicommutative. -/
instance toIsSemicommutative {R : Type*} [SemigroupWithZero R]
    [Ring.IsReversible R] : Ring.IsSemicommutative R := Ring.isSemicommutative_of_isReversible R
end Ring.IsReversible
end ImplicationChain

namespace Ring
namespace IsSemicommutative

section MonoidWithZero
variable {R : Type*} [MonoidWithZero R]
private theorem foldl_mul_eq_zero_aux [Ring.IsSemicommutative R] {a : R} :
    ∀ (ys : List R) (x : R), x * a ^ ys.length = 0 → ys.foldl (fun acc y ↦ acc * y * a) x = 0
  | [], x, hx => by simpa only [List.length_nil, pow_zero, mul_one, List.foldl_nil] using hx
  | y :: tl, x, hx => foldl_mul_eq_zero_aux tl (x * y * a) <| by
      rw [List.length_cons, pow_succ'] at hx
      simpa only [mul_assoc] using Ring.IsSemicommutative.mul_zero_insert hx y

private theorem foldl_mul_left (a : R) : ∀ (ys : List R) (u : R),
    ys.foldl (fun acc y ↦ acc * y * a) (u * a) = u * ys.foldl (fun acc y ↦ acc * y * a) a
  | [], _ => rfl
  | y :: tl, u => by
    simp only [List.foldl_cons]
    rw [show u * a * y * a = u * (a * y) * a by simp only [mul_assoc],
      foldl_mul_left a tl (u * (a * y)), foldl_mul_left a tl (a * y), mul_assoc]

private theorem isMSequence_exists_foldl {a : R} {f : ℕ → R} (hf0 : f 0 = a)
    (hf : Ring.IsMSequence f) :
    ∀ m : ℕ, ∃ ys : List R, ys.length + 1 = 2 ^ m ∧ f m = ys.foldl (fun acc y ↦ acc * y * a) a
  | 0 => ⟨[], rfl, hf0⟩
  | m + 1 => by
    obtain ⟨ys, hlen, hfm⟩ := isMSequence_exists_foldl hf0 hf m
    obtain ⟨x, hx⟩ := Ring.isMSequence_iff.mp hf m
    refine ⟨ys ++ x :: ys, by simp only [List.length_append, List.length_cons, pow_succ]; omega, ?_⟩
    rw [List.foldl_append, List.foldl_cons, ← hfm, foldl_mul_left a ys (f m * x), ← hfm, hx]

/-- In a semicommutative monoid with zero, `a ^ n = 0` and `n ≤ ys.length + 1` force the
interleaved product `ys.foldl (fun acc y ↦ acc * y * a) a` to vanish. -/
theorem foldl_mul_eq_zero [Ring.IsSemicommutative R] {a : R} {n : ℕ} (ha : a ^ n = 0)
    (ys : List R) (hys : n ≤ ys.length + 1) : ys.foldl (fun acc y ↦ acc * y * a) a = 0 :=
  foldl_mul_eq_zero_aux ys a (pow_succ' a ys.length ▸ pow_eq_zero_of_le hys ha)

/-- Equality-length specialization of `Ring.IsSemicommutative.foldl_mul_eq_zero`. -/
theorem foldl_mul_eq_zero_of_length_succ_eq [Ring.IsSemicommutative R] {a : R} {n : ℕ}
    (ha : a ^ n = 0) (ys : List R) (hys : ys.length + 1 = n) :
    ys.foldl (fun acc y ↦ acc * y * a) a = 0 := foldl_mul_eq_zero ha ys hys.ge

/-- Tuple form of interleaved-product vanishing in a semicommutative monoid with zero. -/
theorem ofFn_foldl_mul_eq_zero [Ring.IsSemicommutative R] {a : R} {n : ℕ} (hn : 1 ≤ n)
    (ha : a ^ n = 0) (y : Fin (n - 1) → R) :
    (List.ofFn y).foldl (fun acc r ↦ acc * r * a) a = 0 :=
  foldl_mul_eq_zero_of_length_succ_eq ha (List.ofFn y) (by rw [List.length_ofFn]; omega)

/-- In a semicommutative monoid with zero, every nilpotent element is strongly nilpotent. -/
theorem isStronglyNilpotent_of_isNilpotent [Ring.IsSemicommutative R] {a : R}
    (ha : IsNilpotent a) : IsStronglyNilpotent a := by
  obtain ⟨n, hn⟩ := ha; refine isStronglyNilpotent_iff.mpr fun f hf0 hf ↦ ⟨n, ?_⟩
  obtain ⟨ys, hlen, hfn⟩ := isMSequence_exists_foldl hf0 hf n
  exact hfn.trans (foldl_mul_eq_zero hn ys (hlen.symm ▸ n.lt_two_pow_self.le))

/-- In a semicommutative monoid with zero, strong nilpotence is equivalent to nilpotence. -/
theorem isStronglyNilpotent_iff_isNilpotent [Ring.IsSemicommutative R] {a : R} :
    IsStronglyNilpotent a ↔ IsNilpotent a :=
  ⟨IsStronglyNilpotent.isNilpotent, isStronglyNilpotent_of_isNilpotent⟩
end MonoidWithZero
end IsSemicommutative
/-- Every semicommutative unital semiring is `2`-primal. -/
theorem isTwoPrimal_of_isSemicommutative (R : Type*) [Semiring R] [Ring.IsSemicommutative R] :
    Ring.IsTwoPrimal R :=
  ⟨fun {_} ha ↦ Ring.mem_primeRadical_iff_isStronglyNilpotent.mpr
    (IsSemicommutative.isStronglyNilpotent_of_isNilpotent ha)⟩

/-- Every semicommutative unital semiring is `2`-primal. -/
instance IsSemicommutative.toIsTwoPrimal {R : Type*} [Semiring R] [Ring.IsSemicommutative R] :
    Ring.IsTwoPrimal R := isTwoPrimal_of_isSemicommutative R

/-- **Quotient Characterization of `2`-Primal Rings**: a unital ring `R` is `2`-primal if and only
if the quotient ring `R ⧸ Ring.primeRadical R` is reduced. -/
theorem isTwoPrimal_iff_isReduced_quotient {R : Type*} [Ring R] :
    Ring.IsTwoPrimal R ↔ IsReduced (R ⧸ Ring.primeRadical R) := by
  let π : R →+* R ⧸ Ring.primeRadical R := Ideal.Quotient.mk (Ring.primeRadical R)
  refine ⟨fun h ↦ ⟨fun q ⟨n, hqn⟩ ↦ ?_⟩, fun hred ↦ ⟨fun {_} hx ↦
    (Ideal.Quotient.eq_zero_iff_mem (I := Ring.primeRadical R)).mp (hred.eq_zero _ (hx.map π))⟩⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hxn : x ^ n ∈ Ring.primeRadical R :=
    (Ideal.Quotient.eq_zero_iff_mem (I := Ring.primeRadical R)).mp (by rwa [← map_pow] at hqn)
  obtain ⟨k, hxk⟩ := (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hxn).isNilpotent
  exact (Ideal.Quotient.eq_zero_iff_mem (I := Ring.primeRadical R)).mpr
    (h.mem_primeRadical_of_isNilpotent ⟨n * k, by rw [pow_mul, hxk]⟩)
end Ring

/-! ### Isomorphism Invariance and Direct Products -/

section EquivTransfer
section GenericEquiv
variable {R S F : Type*} [Mul R] [Zero R] [Mul S] [Zero S]
  [EquivLike F R S] [MulEquivClass F R S] [ZeroHomClass F R S]
private theorem isSymmetric_of_equiv (e : F) (hS : Ring.IsSymmetric S) : Ring.IsSymmetric R :=
  ⟨fun {a b c} h ↦ (map_eq_zero_iff e (EquivLike.injective e)).mp <| by
    simpa only [map_mul] using hS.mul_zero_symm (a := e a) (b := e b) (c := e c)
      (by rw [← map_mul, ← map_mul, h, map_zero])⟩

private theorem isReversible_of_equiv (e : F) (hS : Ring.IsReversible S) : Ring.IsReversible R :=
  ⟨fun {a b} h ↦ (map_eq_zero_iff e (EquivLike.injective e)).mp <| by
    simpa only [map_mul] using
      hS.mul_zero_comm (a := e a) (b := e b) (by rw [← map_mul, h, map_zero])⟩

private theorem isSemicommutative_of_equiv (e : F) (hS : Ring.IsSemicommutative S) :
    Ring.IsSemicommutative R :=
  ⟨fun {a b} h r ↦ (map_eq_zero_iff e (EquivLike.injective e)).mp <| by
    simpa only [map_mul] using
      hS.mul_zero_insert (a := e a) (b := e b) (by rw [← map_mul, h, map_zero]) (e r)⟩
end GenericEquiv

section MulZeroEquiv
variable {R S : Type*} [MulZeroClass R] [MulZeroClass S]
/-- Multiplicative equivalences preserve and reflect symmetry. -/
theorem MulEquiv.isSymmetric_iff (e : R ≃* S) : Ring.IsSymmetric R ↔ Ring.IsSymmetric S :=
  ⟨isSymmetric_of_equiv e.symm, isSymmetric_of_equiv e⟩

/-- Multiplicative equivalences preserve and reflect reversibility. -/
theorem MulEquiv.isReversible_iff (e : R ≃* S) : Ring.IsReversible R ↔ Ring.IsReversible S :=
  ⟨isReversible_of_equiv e.symm, isReversible_of_equiv e⟩

/-- Multiplicative equivalences preserve and reflect semicommutativity. -/
theorem MulEquiv.isSemicommutative_iff (e : R ≃* S) :
    Ring.IsSemicommutative R ↔ Ring.IsSemicommutative S :=
  ⟨isSemicommutative_of_equiv e.symm, isSemicommutative_of_equiv e⟩
end MulZeroEquiv

section AddZeroRingEquiv
variable {R S : Type*} [Mul R] [AddZeroClass R] [Mul S] [AddZeroClass S]
/-- Ring equivalences preserve and reflect symmetry. -/
theorem RingEquiv.isSymmetric_iff (e : R ≃+* S) : Ring.IsSymmetric R ↔ Ring.IsSymmetric S :=
  ⟨isSymmetric_of_equiv e.symm, isSymmetric_of_equiv e⟩

/-- Ring equivalences preserve and reflect reversibility. -/
theorem RingEquiv.isReversible_iff (e : R ≃+* S) : Ring.IsReversible R ↔ Ring.IsReversible S :=
  ⟨isReversible_of_equiv e.symm, isReversible_of_equiv e⟩

/-- Ring equivalences preserve and reflect semicommutativity. -/
theorem RingEquiv.isSemicommutative_iff (e : R ≃+* S) :
    Ring.IsSemicommutative R ↔ Ring.IsSemicommutative S :=
  ⟨isSemicommutative_of_equiv e.symm, isSemicommutative_of_equiv e⟩
end AddZeroRingEquiv

section SemiringEquiv
variable {R S : Type*} [Semiring R] [Semiring S]
/-- Ring equivalences preserve and reflect membership in the Baer–McCoy prime radical. -/
theorem RingEquiv.mem_primeRadical_iff (e : R ≃+* S) {a : R} :
    e a ∈ Ring.primeRadical S ↔ a ∈ Ring.primeRadical R := by
  rw [Ring.mem_primeRadical_iff_isStronglyNilpotent, Ring.mem_primeRadical_iff_isStronglyNilpotent]
  exact e.toMulEquiv.isStronglyNilpotent_iff

private theorem isTwoPrimal_of_ringEquiv {A B : Type*} [Semiring A] [Semiring B] (e : A ≃+* B)
    (hB : Ring.IsTwoPrimal B) : Ring.IsTwoPrimal A :=
  ⟨fun {a} ha ↦
    (e.mem_primeRadical_iff (a := a)).mp (hB.mem_primeRadical_of_isNilpotent (ha.map e))⟩

/-- Ring equivalences preserve and reflect the `2`-primal property. -/
theorem RingEquiv.isTwoPrimal_iff (e : R ≃+* S) : Ring.IsTwoPrimal R ↔ Ring.IsTwoPrimal S :=
  ⟨isTwoPrimal_of_ringEquiv e.symm, isTwoPrimal_of_ringEquiv e⟩

private theorem mem_upperNilradical_map_ringEquiv {A B : Type*} [Semiring A] [Semiring B]
    (e : A ≃+* B) {a : A} (ha : a ∈ Ring.upperNilradical A) : e a ∈ Ring.upperNilradical B := by
  obtain ⟨I, hI2, hInil, haI⟩ := Ring.mem_upperNilradical_iff.mp ha
  let J : Ideal B := Ideal.comap (e.symm : B →+* A) I
  have hJ2 : J.IsTwoSided := ⟨fun {s} t hs ↦ by
    change e.symm (s * t) ∈ I; rw [map_mul]
    exact @Ideal.mul_mem_right A (e.symm s) (e.symm t) _ I hI2 hs⟩
  exact Ring.mem_upperNilradical_iff.mpr ⟨J, hJ2, fun y hy ↦ by
    simpa only [e.apply_symm_apply] using (hInil (e.symm y) hy).map e, by simpa [J] using haI⟩

/-- Ring equivalences preserve and reflect membership in Kőthe's upper nilradical. -/
theorem RingEquiv.mem_upperNilradical_iff (e : R ≃+* S) {a : R} :
    e a ∈ Ring.upperNilradical S ↔ a ∈ Ring.upperNilradical R :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ mem_upperNilradical_map_ringEquiv e.symm h,
    mem_upperNilradical_map_ringEquiv e⟩

private theorem isNI_of_ringEquiv {A B : Type*} [Semiring A] [Semiring B] (e : A ≃+* B)
    (hB : Ring.IsNI B) : Ring.IsNI A :=
  ⟨fun {a} ha ↦
    (e.mem_upperNilradical_iff (a := a)).mp (hB.mem_upperNilradical_of_isNilpotent (ha.map e))⟩

/-- Ring equivalences preserve and reflect the NI property. -/
theorem RingEquiv.isNI_iff (e : R ≃+* S) : Ring.IsNI R ↔ Ring.IsNI S :=
  ⟨isNI_of_ringEquiv e.symm, isNI_of_ringEquiv e⟩
end SemiringEquiv
end EquivTransfer

section Products
section MulZeroProd
variable {R S : Type*}

namespace Ring
/-- Binary products of symmetric magmas with zero are symmetric. -/
instance instIsSymmetricProd [Mul R] [Zero R] [Mul S] [Zero S]
    [Ring.IsSymmetric R] [Ring.IsSymmetric S] : Ring.IsSymmetric (R × S) :=
  ⟨fun {_ _ _} h ↦ Prod.ext (Ring.IsSymmetric.mul_zero_symm (Prod.ext_iff.mp h).1)
    (Ring.IsSymmetric.mul_zero_symm (Prod.ext_iff.mp h).2)⟩

/-- Binary products of reversible magmas with zero are reversible. -/
instance instIsReversibleProd [Mul R] [Zero R] [Mul S] [Zero S]
    [Ring.IsReversible R] [Ring.IsReversible S] : Ring.IsReversible (R × S) :=
  ⟨fun {_ _} h ↦ Prod.ext (Ring.IsReversible.mul_zero_comm (Prod.ext_iff.mp h).1)
    (Ring.IsReversible.mul_zero_comm (Prod.ext_iff.mp h).2)⟩

/-- Binary products of semicommutative magmas with zero are semicommutative. -/
instance instIsSemicommutativeProd [Mul R] [Zero R] [Mul S] [Zero S]
    [Ring.IsSemicommutative R] [Ring.IsSemicommutative S] : Ring.IsSemicommutative (R × S) :=
  ⟨fun {_ _} h r ↦ Prod.ext (Ring.IsSemicommutative.mul_zero_insert (Prod.ext_iff.mp h).1 r.1)
    (Ring.IsSemicommutative.mul_zero_insert (Prod.ext_iff.mp h).2 r.2)⟩
end Ring

private def prodSwapMulEquiv (A B : Type*) [Mul A] [Mul B] : A × B ≃* B × A :=
  { Equiv.prodComm A B with map_mul' := fun _ _ ↦ rfl }

/-- A binary product `R × S` of `MulZeroClass`es is symmetric iff both factors are symmetric. -/
@[simp, grind =] theorem Prod.isSymmetric_iff [MulZeroClass R] [MulZeroClass S] :
    Ring.IsSymmetric (R × S) ↔ Ring.IsSymmetric R ∧ Ring.IsSymmetric S :=
  ⟨fun h ↦ ⟨⟨fun {a b c} habc ↦ (Prod.ext_iff.mp (h.mul_zero_symm (a := (a, 0)) (b := (b, 0))
      (c := (c, 0)) (Prod.ext habc (by simp)))).1⟩,
    ⟨fun {a b c} habc ↦ (Prod.ext_iff.mp (h.mul_zero_symm (a := (0, a)) (b := (0, b)) (c := (0, c))
      (Prod.ext (by simp) habc))).2⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A binary product `R × S` of `MulZeroClass`es is reversible iff both factors are reversible. -/
@[simp, grind =] theorem Prod.isReversible_iff [MulZeroClass R] [MulZeroClass S] :
    Ring.IsReversible (R × S) ↔ Ring.IsReversible R ∧ Ring.IsReversible S :=
  ⟨fun h ↦ ⟨⟨fun {a b} hab ↦ (Prod.ext_iff.mp (h.mul_zero_comm (a := (a, 0)) (b := (b, 0))
      (Prod.ext hab (by simp)))).1⟩,
    ⟨fun {a b} hab ↦ (Prod.ext_iff.mp (h.mul_zero_comm (a := (0, a)) (b := (0, b))
      (Prod.ext (by simp) hab))).2⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A binary product `R × S` of `MulZeroClass`es is semicommutative iff both factors are
semicommutative. -/
@[simp, grind =] theorem Prod.isSemicommutative_iff [MulZeroClass R] [MulZeroClass S] :
    Ring.IsSemicommutative (R × S) ↔ Ring.IsSemicommutative R ∧ Ring.IsSemicommutative S :=
  ⟨fun h ↦ ⟨⟨fun {a b} hab r ↦ (Prod.ext_iff.mp (h.mul_zero_insert (a := (a, 0)) (b := (b, 0))
      (Prod.ext hab (by simp)) (r, 0))).1⟩,
    ⟨fun {a b} hab r ↦ (Prod.ext_iff.mp (h.mul_zero_insert (a := (0, a)) (b := (0, b))
      (Prod.ext (by simp) hab) (0, r))).2⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
end MulZeroProd

section MulZeroPi
variable {ι : Type*} {R : ι → Type*}

namespace Ring
/-- Indexed products of symmetric magmas with zero are symmetric. -/
instance instIsSymmetricPi [∀ i, Mul (R i)] [∀ i, Zero (R i)] [∀ i, Ring.IsSymmetric (R i)] :
    Ring.IsSymmetric (∀ i, R i) :=
  ⟨fun {_ _ _} h ↦ funext fun i ↦ Ring.IsSymmetric.mul_zero_symm (congr_fun h i)⟩

/-- Indexed products of reversible magmas with zero are reversible. -/
instance instIsReversiblePi [∀ i, Mul (R i)] [∀ i, Zero (R i)] [∀ i, Ring.IsReversible (R i)] :
    Ring.IsReversible (∀ i, R i) :=
  ⟨fun {_ _} h ↦ funext fun i ↦ Ring.IsReversible.mul_zero_comm (congr_fun h i)⟩

/-- Indexed products of semicommutative magmas with zero are semicommutative. -/
instance instIsSemicommutativePi [∀ i, Mul (R i)] [∀ i, Zero (R i)]
    [∀ i, Ring.IsSemicommutative (R i)] : Ring.IsSemicommutative (∀ i, R i) :=
  ⟨fun {_ _} h r ↦ funext fun i ↦ Ring.IsSemicommutative.mul_zero_insert (congr_fun h i) (r i)⟩
end Ring

private theorem pi_single_mul_single [DecidableEq ι] [∀ i, MulZeroClass (R i)]
    (i : ι) (a b : R i) : Pi.single i a * Pi.single i b = Pi.single i (a * b) := by
  ext j; simp only [Pi.mul_apply]; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- An indexed product `∀ i, R i` of `MulZeroClass`es is symmetric iff every factor `R i` is
symmetric. -/
@[simp] theorem Pi.isSymmetric_iff [∀ i, MulZeroClass (R i)] :
    Ring.IsSymmetric (∀ i, R i) ↔ ∀ i, Ring.IsSymmetric (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a b c} habc ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hp : Pi.single i a * Pi.single i b * Pi.single i c = 0 := by
    rw [pi_single_mul_single, pi_single_mul_single, habc, Pi.single_zero]
  simpa only [pi_single_mul_single, Pi.single_eq_same, Pi.zero_apply] using
    congr_fun (h.mul_zero_symm hp) i

/-- An indexed product `∀ i, R i` of `MulZeroClass`es is reversible iff every factor `R i` is
reversible. -/
@[simp] theorem Pi.isReversible_iff [∀ i, MulZeroClass (R i)] :
    Ring.IsReversible (∀ i, R i) ↔ ∀ i, Ring.IsReversible (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a b} hab ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hp : Pi.single i a * Pi.single i b = 0 := by rw [pi_single_mul_single, hab, Pi.single_zero]
  simpa only [pi_single_mul_single, Pi.single_eq_same, Pi.zero_apply] using
    congr_fun (h.mul_zero_comm hp) i

/-- An indexed product `∀ i, R i` of `MulZeroClass`es is semicommutative iff every factor `R i` is
semicommutative. -/
@[simp] theorem Pi.isSemicommutative_iff [∀ i, MulZeroClass (R i)] :
    Ring.IsSemicommutative (∀ i, R i) ↔ ∀ i, Ring.IsSemicommutative (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a b} hab r ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hp : Pi.single i a * Pi.single i b = 0 := by rw [pi_single_mul_single, hab, Pi.single_zero]
  simpa only [pi_single_mul_single, Pi.single_eq_same, Pi.zero_apply] using
    congr_fun (h.mul_zero_insert hp (Pi.single i r)) i
end MulZeroPi

private theorem isMSequence_eq_zero_of_le {M : Type*} [MulZeroClass M] {f : ℕ → M}
    (hf : Ring.IsMSequence f) {n : ℕ} (hn : f n = 0) : ∀ {m : ℕ}, n ≤ m → f m = 0 := by
  intro m hnm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    obtain ⟨x, hx⟩ := Ring.isMSequence_iff.mp hf (n + k)
    rw [← Nat.add_assoc, hx, ih le_self_add, zero_mul, zero_mul]

private theorem isStronglyNilpotent_fst_of_prod {R S : Type*} [MonoidWithZero R] [MonoidWithZero S]
    {p : R × S} (hp : IsStronglyNilpotent p) : IsStronglyNilpotent p.1 :=
  _root_.isStronglyNilpotent_iff.mpr fun f₁ hf₁0 hf₁ ↦ by
    let g : ℕ → R × S := fun | 0 => p | n + 1 => (f₁ (n + 1), 0)
    have hg1 : ∀ m, (g m).1 = f₁ m := fun | 0 => hf₁0.symm | _ + 1 => rfl
    have hg : Ring.IsMSequence g := Ring.isMSequence_iff.mpr fun m ↦ by
      obtain ⟨x, hx⟩ := Ring.isMSequence_iff.mp hf₁ m
      exact ⟨(x, 0), Prod.ext (by simp [g, hg1 m, hx]) (by simp [g])⟩
    obtain ⟨n, hn⟩ := _root_.isStronglyNilpotent_iff.mp hp g rfl hg
    exact ⟨n, (hg1 n).symm.trans (Prod.ext_iff.mp hn).1⟩

/-- A pair `p : R × S` in a binary product of monoids with zero is strongly nilpotent if and only
if both coordinates are strongly nilpotent. -/
@[grind =] theorem Prod.isStronglyNilpotent_iff {R S : Type*} [MonoidWithZero R]
    [MonoidWithZero S] {p : R × S} :
    IsStronglyNilpotent p ↔ IsStronglyNilpotent p.1 ∧ IsStronglyNilpotent p.2 := by
  refine ⟨fun hp ↦ ⟨isStronglyNilpotent_fst_of_prod hp, isStronglyNilpotent_fst_of_prod
      ((prodSwapMulEquiv R S).isStronglyNilpotent_iff.mpr hp)⟩,
    fun ⟨hp₁, hp₂⟩ ↦ _root_.isStronglyNilpotent_iff.mpr fun f hf0 hf ↦ ?_⟩
  have hf₁ : Ring.IsMSequence (fun n ↦ (f n).1) := Ring.isMSequence_iff.mpr fun n ↦ by
    obtain ⟨x, hx⟩ := Ring.isMSequence_iff.mp hf n; exact ⟨x.1, congr_arg Prod.fst hx⟩
  have hf₂ : Ring.IsMSequence (fun n ↦ (f n).2) := Ring.isMSequence_iff.mpr fun n ↦ by
    obtain ⟨x, hx⟩ := Ring.isMSequence_iff.mp hf n; exact ⟨x.2, congr_arg Prod.snd hx⟩
  obtain ⟨n₁, hn₁⟩ := _root_.isStronglyNilpotent_iff.mp hp₁ _ (congr_arg Prod.fst hf0) hf₁
  obtain ⟨n₂, hn₂⟩ := _root_.isStronglyNilpotent_iff.mp hp₂ _ (congr_arg Prod.snd hf0) hf₂
  exact ⟨max n₁ n₂, Prod.ext (isMSequence_eq_zero_of_le hf₁ hn₁ (le_max_left n₁ n₂))
    (isMSequence_eq_zero_of_le hf₂ hn₂ (le_max_right n₁ n₂))⟩

/-- An element `p : ∀ i, R i` in a finite indexed product of monoids with zero is strongly
nilpotent if and only if every coordinate `p i` is strongly nilpotent. -/
theorem Pi.isStronglyNilpotent_iff {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, MonoidWithZero (R i)] {p : ∀ i, R i} :
    IsStronglyNilpotent p ↔ ∀ i, IsStronglyNilpotent (p i) := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun hp i ↦ _root_.isStronglyNilpotent_iff.mpr fun fi hfi0 hfi ↦ ?_,
    fun hp ↦ _root_.isStronglyNilpotent_iff.mpr fun f hf0 hf ↦ ?_⟩
  · let g : ℕ → ∀ j, R j := fun | 0 => p | n + 1 => Pi.single i (fi (n + 1))
    have hgi : ∀ m, g m i = fi m := fun | 0 => hfi0.symm | _ + 1 => Pi.single_eq_same i _
    have hg : Ring.IsMSequence g := Ring.isMSequence_iff.mpr fun m ↦ by
      obtain ⟨x, hx⟩ := Ring.isMSequence_iff.mp hfi m
      refine ⟨Pi.single i x, funext fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp [g, hgi m, hx]
      · simp [g, hj]
    obtain ⟨n, hn⟩ := _root_.isStronglyNilpotent_iff.mp hp g rfl hg
    exact ⟨n, (hgi n).symm.trans (congr_fun hn i)⟩
  · have hcoord : ∀ i, Ring.IsMSequence (fun n ↦ f n i) := fun i ↦
      Ring.isMSequence_iff.mpr fun n ↦ by
        obtain ⟨x, hx⟩ := Ring.isMSequence_iff.mp hf n; exact ⟨x i, congr_fun hx i⟩
    choose idx hidx using fun i ↦
      _root_.isStronglyNilpotent_iff.mp (hp i) (fun n ↦ f n i) (congr_fun hf0 i) (hcoord i)
    exact ⟨Finset.univ.sup idx, funext fun i ↦
      isMSequence_eq_zero_of_le (hcoord i) (hidx i) (Finset.le_sup (Finset.mem_univ i))⟩

section SemiringProd
variable {R S : Type*} [Semiring R] [Semiring S]

namespace Ring
/-- Binary products of `2`-primal semirings are `2`-primal. -/
instance instIsTwoPrimalProd [Ring.IsTwoPrimal R] [Ring.IsTwoPrimal S] :
    Ring.IsTwoPrimal (R × S) :=
  ⟨fun {_} hp ↦ by
    obtain ⟨hp₁, hp₂⟩ := Prod.isNilpotent_iff.mp hp
    rw [Ring.mem_primeRadical_iff_isStronglyNilpotent, Prod.isStronglyNilpotent_iff]
    exact ⟨Ring.mem_primeRadical_iff_isStronglyNilpotent.mp
        (Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent hp₁),
      Ring.mem_primeRadical_iff_isStronglyNilpotent.mp
        (Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent hp₂)⟩⟩
end Ring

private theorem isTwoPrimal_fst_of_prod (h : Ring.IsTwoPrimal (R × S)) : Ring.IsTwoPrimal R :=
  ⟨fun {a} ha ↦ by
    have hp : (a, (0 : S)) ∈ Ring.primeRadical (R × S) :=
      h.mem_primeRadical_of_isNilpotent (Prod.isNilpotent_iff.mpr ⟨ha, IsNilpotent.zero⟩)
    rw [Ring.mem_primeRadical_iff_isStronglyNilpotent, Prod.isStronglyNilpotent_iff] at hp
    exact Ring.mem_primeRadical_iff_isStronglyNilpotent.mpr hp.1⟩

/-- A binary product `R × S` of unital semirings is `2`-primal iff both factors are `2`-primal. -/
@[simp, grind =] theorem Prod.isTwoPrimal_iff :
    Ring.IsTwoPrimal (R × S) ↔ Ring.IsTwoPrimal R ∧ Ring.IsTwoPrimal S :=
  ⟨fun h ↦ ⟨isTwoPrimal_fst_of_prod h,
    isTwoPrimal_fst_of_prod ((RingEquiv.prodComm : R × S ≃+* S × R).isTwoPrimal_iff.mp h)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

namespace Ring
/-- Binary products of NI semirings are NI semirings. -/
instance instIsNIProd [Ring.IsNI R] [Ring.IsNI S] : Ring.IsNI (R × S) := by
  obtain ⟨haddR, hleftR, hrightR⟩ := Ring.isNI_iff_add_and_mul_mem (R := R).mp inferInstance
  obtain ⟨haddS, hleftS, hrightS⟩ := Ring.isNI_iff_add_and_mul_mem (R := S).mp inferInstance
  exact Ring.isNI_iff_add_and_mul_mem.mpr
    ⟨fun {_ _} ha hb ↦ Prod.isNilpotent_iff.mpr ⟨haddR (Prod.isNilpotent_iff.mp ha).1
        (Prod.isNilpotent_iff.mp hb).1, haddS (Prod.isNilpotent_iff.mp ha).2
        (Prod.isNilpotent_iff.mp hb).2⟩,
     fun r {_} ha ↦ Prod.isNilpotent_iff.mpr ⟨hleftR r.1 (Prod.isNilpotent_iff.mp ha).1,
        hleftS r.2 (Prod.isNilpotent_iff.mp ha).2⟩,
     fun r {_} ha ↦ Prod.isNilpotent_iff.mpr ⟨hrightR r.1 (Prod.isNilpotent_iff.mp ha).1,
        hrightS r.2 (Prod.isNilpotent_iff.mp ha).2⟩⟩
end Ring

private theorem isNI_fst_of_prod (h : Ring.IsNI (R × S)) : Ring.IsNI R := by
  obtain ⟨hadd, hleft, hright⟩ := Ring.isNI_iff_add_and_mul_mem.mp h
  have hinl : ∀ {x : R}, IsNilpotent x → IsNilpotent (x, (0 : S)) :=
    fun hx ↦ Prod.isNilpotent_iff.mpr ⟨hx, IsNilpotent.zero⟩
  exact Ring.isNI_iff_add_and_mul_mem.mpr
    ⟨fun {_ _} ha hb ↦ (Prod.isNilpotent_iff.mp (hadd (hinl ha) (hinl hb))).1,
     fun r {_} ha ↦ (Prod.isNilpotent_iff.mp (hleft (r, 0) (hinl ha))).1,
     fun r {_} ha ↦ (Prod.isNilpotent_iff.mp (hright (r, 0) (hinl ha))).1⟩

/-- A binary product `R × S` of unital semirings is NI iff both factors are NI. -/
@[simp, grind =] theorem Prod.isNI_iff : Ring.IsNI (R × S) ↔ Ring.IsNI R ∧ Ring.IsNI S :=
  ⟨fun h ↦ ⟨isNI_fst_of_prod h,
    isNI_fst_of_prod ((RingEquiv.prodComm : R × S ≃+* S × R).isNI_iff.mp h)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
end SemiringProd

section SemiringPi
variable {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Semiring (R i)]

namespace Ring
/-- Finite indexed products of `2`-primal semirings are `2`-primal. -/
instance instIsTwoPrimalPi [∀ i, Ring.IsTwoPrimal (R i)] : Ring.IsTwoPrimal (∀ i, R i) :=
  ⟨fun {_} hp ↦ by
    rw [Ring.mem_primeRadical_iff_isStronglyNilpotent, Pi.isStronglyNilpotent_iff]
    exact fun i ↦ Ring.mem_primeRadical_iff_isStronglyNilpotent.mp <|
      Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent (Pi.isNilpotent_iff.mp hp i)⟩
end Ring

private theorem isNilpotent_pi_single [DecidableEq ι] (i : ι) {a : R i} (ha : IsNilpotent a) :
    IsNilpotent (Pi.single i a : ∀ j, R j) :=
  Pi.isNilpotent_iff.mpr fun j ↦ by by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- A finite indexed product `∀ i, R i` of unital semirings is `2`-primal iff every factor `R i`
is `2`-primal. -/
@[simp] theorem Pi.isTwoPrimal_iff :
    Ring.IsTwoPrimal (∀ i, R i) ↔ ∀ i, Ring.IsTwoPrimal (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a} ha ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hp := Ring.mem_primeRadical_iff_isStronglyNilpotent.mp
    (h.mem_primeRadical_of_isNilpotent (isNilpotent_pi_single i ha))
  exact Ring.mem_primeRadical_iff_isStronglyNilpotent.mpr
    (by simpa using Pi.isStronglyNilpotent_iff.mp hp i)

namespace Ring
/-- Finite indexed products of NI semirings are NI semirings. -/
instance instIsNIPi [∀ i, Ring.IsNI (R i)] : Ring.IsNI (∀ i, R i) :=
  Ring.isNI_iff_add_and_mul_mem.mpr
    ⟨fun {_ _} ha hb ↦ Pi.isNilpotent_iff.mpr fun i ↦
        (Ring.isNI_iff_add_and_mul_mem.mp inferInstance).1
          (Pi.isNilpotent_iff.mp ha i) (Pi.isNilpotent_iff.mp hb i),
     fun r {_} ha ↦ Pi.isNilpotent_iff.mpr fun i ↦
        (Ring.isNI_iff_add_and_mul_mem.mp inferInstance).2.1 (r i) (Pi.isNilpotent_iff.mp ha i),
     fun r {_} ha ↦ Pi.isNilpotent_iff.mpr fun i ↦
        (Ring.isNI_iff_add_and_mul_mem.mp inferInstance).2.2 (r i) (Pi.isNilpotent_iff.mp ha i)⟩
end Ring

/-- A finite indexed product `∀ i, R i` of unital semirings is NI iff every factor `R i` is NI. -/
@[simp] theorem Pi.isNI_iff : Ring.IsNI (∀ i, R i) ↔ ∀ i, Ring.IsNI (R i) := by
  classical
  refine ⟨fun h i ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨hadd, hleft, hright⟩ := Ring.isNI_iff_add_and_mul_mem.mp h
  refine Ring.isNI_iff_add_and_mul_mem.mpr ⟨fun {_ _} ha hb ↦ ?_,
    fun r {_} ha ↦ ?_, fun r {_} ha ↦ ?_⟩
  · simpa using Pi.isNilpotent_iff.mp (hadd (isNilpotent_pi_single i ha)
      (isNilpotent_pi_single i hb)) i
  · simpa using Pi.isNilpotent_iff.mp (hleft (Pi.single i r) (isNilpotent_pi_single i ha)) i
  · simpa using Pi.isNilpotent_iff.mp (hright (Pi.single i r) (isNilpotent_pi_single i ha)) i
end SemiringPi
end Products

/-! ### Strict Separation Witnesses Across the Hierarchy -/
/-- `DualNumber ℤ` is symmetric (hence reversible, semicommutative, `2`-primal, and NI). -/
theorem DualNumber.isSymmetric_int : Ring.IsSymmetric (DualNumber ℤ) := inferInstance

/-- `DualNumber ℤ` is not reduced (`DualNumber.eps ≠ 0` with `DualNumber.eps ^ 2 = 0`). -/
theorem DualNumber.not_isReduced_int : ¬ IsReduced (DualNumber ℤ) := fun hred ↦ by
  have heps0 : (DualNumber.eps : DualNumber ℤ) = 0 := hred.eq_zero _ ⟨2, DualNumber.eps_pow_two⟩
  exact one_ne_zero (show (1 : ℤ) = 0 by simpa using congr_arg TrivSqZeroExt.snd heps0)

/-- `DualNumber ℤ` is symmetric on a `[Nontrivial]` carrier, yet is not reduced. -/
theorem DualNumber.isSymmetric_and_not_isReduced_int :
    Ring.IsSymmetric (DualNumber ℤ) ∧ ¬ IsReduced (DualNumber ℤ) :=
  ⟨DualNumber.isSymmetric_int, DualNumber.not_isReduced_int⟩

namespace Matrix
local notation "T₂ℚ" => Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)
/-- The upper-triangular `2 × 2` matrix algebra `T₂ℚ` over `ℚ` is nontrivial. -/
theorem nontrivial_blockTriangularSubalgebra_fin_two_rat : Nontrivial T₂ℚ := inferInstance

/-- An upper-triangular `2 × 2` matrix `A : T₂ℚ` is nilpotent iff `A.1 0 0 = 0 ∧ A.1 1 1 = 0`. -/
theorem isNilpotent_blockTriangularSubalgebra_fin_two_rat_iff {A : T₂ℚ} :
    IsNilpotent A ↔ A.val 0 0 = 0 ∧ A.val 1 1 = 0 := by
  have hval : IsNilpotent A ↔ IsNilpotent A.val :=
    (IsNilpotent.map_iff (f := (T₂ℚ).val) Subtype.val_injective).symm
  rw [hval, (Matrix.mem_blockTriangularSubalgebra.mp A.property).isNilpotent_iff_forall_diag,
    Fin.forall_fin_two, isNilpotent_iff_eq_zero, isNilpotent_iff_eq_zero]

/-- The ideal of strictly upper-triangular matrices (`A.1 0 0 = 0 ∧ A.1 1 1 = 0`) in `T₂ℚ`. -/
def strictUpperTriangularIdealRat : Ideal T₂ℚ where
  carrier := {A | A.val 0 0 = 0 ∧ A.val 1 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  smul_mem' X {A} hA := smul_eq_mul X A ▸
    ⟨by rw [Subalgebra.coe_mul, mul_apply_diag_of_isUpperTriangular X.property A.property 0, hA.1,
        mul_zero],
     by rw [Subalgebra.coe_mul, mul_apply_diag_of_isUpperTriangular X.property A.property 1, hA.2,
         mul_zero]⟩

/-- Definitional carrier equality for `Matrix.strictUpperTriangularIdealRat`. -/
theorem strictUpperTriangularIdealRat_def :
    (strictUpperTriangularIdealRat : Set T₂ℚ) = {A | A.val 0 0 = 0 ∧ A.val 1 1 = 0} := rfl

/-- An element `A : T₂ℚ` lies in `Matrix.strictUpperTriangularIdealRat` iff its diagonal entries
vanish. -/
@[simp, grind =] theorem mem_strictUpperTriangularIdealRat_iff {A : T₂ℚ} :
    A ∈ strictUpperTriangularIdealRat ↔ A.val 0 0 = 0 ∧ A.val 1 1 = 0 := Iff.rfl

/-- `Matrix.strictUpperTriangularIdealRat` is a two-sided ideal of `T₂ℚ`. -/
instance instIsTwoSidedStrictUpperTriangularIdealRat :
    strictUpperTriangularIdealRat.IsTwoSided :=
  ⟨fun {A} X hA ↦
    ⟨by rw [Subalgebra.coe_mul, mul_apply_diag_of_isUpperTriangular A.property X.property 0, hA.1,
        zero_mul],
     by rw [Subalgebra.coe_mul, mul_apply_diag_of_isUpperTriangular A.property X.property 1, hA.2,
         zero_mul]⟩⟩

private theorem mul_eq_zero_of_mem_strictUpperTriangularIdealRat {A B : T₂ℚ}
    (hA : A ∈ strictUpperTriangularIdealRat) (hB : B ∈ strictUpperTriangularIdealRat) :
    A * B = 0 := by
  have hA10 : A.val 1 0 = 0 := A.property (by decide : id (0 : Fin 2) < id 1)
  have hB10 : B.val 1 0 = 0 := B.property (by decide : id (0 : Fin 2) < id 1)
  ext i j; rw [Subalgebra.coe_mul, Subalgebra.coe_zero, Matrix.zero_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [hA.1, hA.2, hB.1, hB.2, hA10, hB10]

/-- The square of `Matrix.strictUpperTriangularIdealRat` equals `⊥`. -/
@[simp] theorem strictUpperTriangularIdealRat_sq_eq_bot :
    strictUpperTriangularIdealRat ^ 2 = ⊥ := by
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one, ← le_bot_iff]
  exact Ideal.mul_le.mpr fun _ hA _ hB ↦
    Ideal.mem_bot.mpr (mul_eq_zero_of_mem_strictUpperTriangularIdealRat hA hB)

/-- `Matrix.strictUpperTriangularIdealRat` is a nilpotent ideal (of index `2`). -/
theorem isNilpotent_strictUpperTriangularIdealRat : IsNilpotent strictUpperTriangularIdealRat :=
  ⟨2, by rw [strictUpperTriangularIdealRat_sq_eq_bot, Ideal.zero_eq_bot]⟩

/-- The Baer–McCoy prime radical of `T₂ℚ` equals `Matrix.strictUpperTriangularIdealRat`. -/
@[simp] theorem primeRadical_blockTriangularSubalgebra_fin_two_rat :
    Ring.primeRadical T₂ℚ = strictUpperTriangularIdealRat :=
  le_antisymm (fun _ hA ↦ mem_strictUpperTriangularIdealRat_iff.mpr <|
    isNilpotent_blockTriangularSubalgebra_fin_two_rat_iff.mp
      (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hA).isNilpotent)
    (Ring.le_primeRadical_of_isNilpotent isNilpotent_strictUpperTriangularIdealRat)

/-- Explicit underlying set of the prime radical of `T₂ℚ`. -/
theorem coe_primeRadical_blockTriangularSubalgebra_fin_two_rat :
    (Ring.primeRadical T₂ℚ : Set T₂ℚ) = {A | A.val 0 0 = 0 ∧ A.val 1 1 = 0} := by
  rw [primeRadical_blockTriangularSubalgebra_fin_two_rat, strictUpperTriangularIdealRat_def]

/-- `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)` is `2`-primal. -/
theorem isTwoPrimal_blockTriangularSubalgebra_fin_two_rat : Ring.IsTwoPrimal T₂ℚ :=
  ⟨fun {_} hA ↦ by
    rw [primeRadical_blockTriangularSubalgebra_fin_two_rat, mem_strictUpperTriangularIdealRat_iff]
    exact isNilpotent_blockTriangularSubalgebra_fin_two_rat_iff.mp hA⟩

/-- `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)` is an NI ring. -/
theorem isNI_blockTriangularSubalgebra_fin_two_rat : Ring.IsNI T₂ℚ := by
  have := isTwoPrimal_blockTriangularSubalgebra_fin_two_rat; infer_instance

private def upperTriUnit (i j : Fin 2) (h : id i ≤ id j) : T₂ℚ :=
  ⟨Matrix.single i j 1, Matrix.blockTriangular_single (b := id) h 1⟩

private theorem upperTriUnit_zero_one_ne_zero :
    upperTriUnit 0 1 (by decide : (0 : Fin 2) ≤ 1) ≠ 0 := fun h0 ↦
  zero_ne_one (α := ℚ) <| by
    simpa [upperTriUnit] using
      (congr_fun (congr_fun (congr_arg Subtype.val h0) (0 : Fin 2)) (1 : Fin 2)).symm

/-- Matrix units `E₁₁, E₁₂, E₂₂ : T₂ℚ` with `E₁₁ * E₂₂ = 0` and `E₁₁ * E₁₂ * E₂₂ = E₁₂ ≠ 0`. -/
theorem exists_mul_zero_not_insert_blockTriangular_fin_two_rat :
    ∃ E₁₁ E₁₂ E₂₂ : T₂ℚ, E₁₁ * E₂₂ = 0 ∧ E₁₁ * E₁₂ * E₂₂ = E₁₂ ∧ E₁₂ ≠ 0 := by
  refine ⟨upperTriUnit 0 0 (by decide), upperTriUnit 0 1 (by decide), upperTriUnit 1 1 (by decide),
    Subtype.ext ?_, Subtype.ext ?_, upperTriUnit_zero_one_ne_zero⟩
  · simp only [upperTriUnit, Subalgebra.coe_mul, Subalgebra.coe_zero]
    rw [Matrix.single_mul_single_of_ne (h := by decide)]
  · simp only [upperTriUnit, Subalgebra.coe_mul, Matrix.single_mul_single_same, one_mul]

/-- Matrix units `E₁₁, E₁₂ : T₂ℚ` with `E₁₂ * E₁₁ = 0` and `E₁₁ * E₁₂ = E₁₂ ≠ 0`. -/
theorem exists_mul_zero_not_comm_blockTriangular_fin_two_rat :
    ∃ E₁₁ E₁₂ : T₂ℚ, E₁₂ * E₁₁ = 0 ∧ E₁₁ * E₁₂ = E₁₂ ∧ E₁₂ ≠ 0 := by
  refine ⟨upperTriUnit 0 0 (by decide), upperTriUnit 0 1 (by decide),
    Subtype.ext ?_, Subtype.ext ?_, upperTriUnit_zero_one_ne_zero⟩
  · simp only [upperTriUnit, Subalgebra.coe_mul, Subalgebra.coe_zero]
    rw [Matrix.single_mul_single_of_ne (h := by decide)]
  · simp only [upperTriUnit, Subalgebra.coe_mul, Matrix.single_mul_single_same, one_mul]

/-- `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)` is not semicommutative. -/
theorem not_isSemicommutative_blockTriangular_fin_two_rat : ¬ Ring.IsSemicommutative T₂ℚ :=
  fun hsemi ↦ by
    obtain ⟨E₁₁, E₁₂, E₂₂, h0, hprod, hne⟩ := exists_mul_zero_not_insert_blockTriangular_fin_two_rat
    exact hne (hprod.symm.trans (hsemi.mul_zero_insert h0 E₁₂))

/-- `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)` is not reversible. -/
theorem not_isReversible_blockTriangular_fin_two_rat : ¬ Ring.IsReversible T₂ℚ := fun hrev ↦ by
  obtain ⟨E₁₁, E₁₂, h0, hprod, hne⟩ := exists_mul_zero_not_comm_blockTriangular_fin_two_rat
  exact hne (hprod.symm.trans (hrev.mul_zero_comm h0))

/-- `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)` is not symmetric. -/
theorem not_isSymmetric_blockTriangular_fin_two_rat : ¬ Ring.IsSymmetric T₂ℚ :=
  fun h ↦ not_isReversible_blockTriangular_fin_two_rat (by have := h; infer_instance)

/-- `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)` is not reduced. -/
theorem not_isReduced_blockTriangular_fin_two_rat : ¬ IsReduced T₂ℚ :=
  fun h ↦ not_isSymmetric_blockTriangular_fin_two_rat (by have := h; infer_instance)

/-- Strict separation between `2`-primal (and NI) rings and semicommutative rings on `T₂ℚ`. -/
theorem isTwoPrimal_and_not_isSemicommutative_fin_two_rat :
    Ring.IsTwoPrimal T₂ℚ ∧ Ring.IsNI T₂ℚ ∧ ¬ Ring.IsSemicommutative T₂ℚ :=
  ⟨isTwoPrimal_blockTriangularSubalgebra_fin_two_rat, isNI_blockTriangularSubalgebra_fin_two_rat,
    not_isSemicommutative_blockTriangular_fin_two_rat⟩

/-- Explicit off-diagonal matrix units `E₁₂, E₂₁ : Matrix (Fin 2) (Fin 2) ℚ` satisfying
`E₁₂ ^ 2 = 0`, `E₂₁ ^ 2 = 0`, `(E₁₂ + E₂₁) ^ 2 = 1`, and `¬ IsNilpotent (E₁₂ + E₂₁)`. -/
theorem exists_isNilpotent_add_not_isNilpotent_fin_two_rat :
    ∃ E₁₂ E₂₁ : Matrix (Fin 2) (Fin 2) ℚ,
      E₁₂ ^ 2 = 0 ∧ E₂₁ ^ 2 = 0 ∧ (E₁₂ + E₂₁) ^ 2 = 1 ∧ ¬ IsNilpotent (E₁₂ + E₂₁) := by
  let E₁₂ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let E₂₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  have h12 : E₁₂ ^ 2 = 0 := by
    rw [sq]; dsimp only [E₁₂]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have h21 : E₂₁ ^ 2 = 0 := by
    rw [sq]; dsimp only [E₂₁]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have hsum : (E₁₂ + E₂₁) ^ 2 = 1 := by
    calc (E₁₂ + E₂₁) ^ 2 = E₁₂ * E₁₂ + E₁₂ * E₂₁ + (E₂₁ * E₁₂ + E₂₁ * E₂₁) := by
          rw [sq, add_mul, mul_add, mul_add]
      _ = Matrix.single 0 0 1 + Matrix.single 1 1 1 := by
          rw [← sq, ← sq, h12, h21, zero_add, add_zero]
          simp only [E₁₂, E₂₁, Matrix.single_mul_single_same, one_mul]
      _ = ∑ i : Fin 2, Matrix.single i i (1 : ℚ) :=
          (Fin.sum_univ_two fun i : Fin 2 ↦ Matrix.single i i (1 : ℚ)).symm
      _ = 1 := Matrix.sum_single_one
  have hunit : IsUnit (E₁₂ + E₂₁) := ⟨⟨E₁₂ + E₂₁, E₁₂ + E₂₁, by rwa [← sq], by rwa [← sq]⟩, rfl⟩
  exact ⟨E₁₂, E₂₁, h12, h21, hsum, hunit.not_isNilpotent⟩

/-- The full `2 × 2` matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not an NI ring. -/
theorem not_isNI_fin_two_rat : ¬ Ring.IsNI (Matrix (Fin 2) (Fin 2) ℚ) := fun hNI ↦ by
  obtain ⟨E₁₂, E₂₁, h12, h21, _, hnot⟩ := exists_isNilpotent_add_not_isNilpotent_fin_two_rat
  exact hnot ((Ring.isNI_iff_add_and_mul_mem.mp hNI).1 ⟨2, h12⟩ ⟨2, h21⟩)

/-- The full `2 × 2` matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not `2`-primal. -/
theorem not_isTwoPrimal_fin_two_rat : ¬ Ring.IsTwoPrimal (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun h ↦ not_isNI_fin_two_rat (by have := h; infer_instance)

/-- The full `2 × 2` matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not semicommutative. -/
theorem not_isSemicommutative_fin_two_rat : ¬ Ring.IsSemicommutative (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun h ↦ not_isTwoPrimal_fin_two_rat (by have := h; infer_instance)

/-- The full `2 × 2` matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not reversible. -/
theorem not_isReversible_fin_two_rat : ¬ Ring.IsReversible (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun h ↦ not_isSemicommutative_fin_two_rat (by have := h; infer_instance)

/-- The full `2 × 2` matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not symmetric. -/
theorem not_isSymmetric_fin_two_rat : ¬ Ring.IsSymmetric (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun h ↦ not_isReversible_fin_two_rat (by have := h; infer_instance)

/-- The full `2 × 2` matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not reduced. -/
theorem not_isReduced_fin_two_rat : ¬ IsReduced (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun h ↦ not_isSymmetric_fin_two_rat (by have := h; infer_instance)
end Matrix

end
