module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Nilpotent.Pi

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Nilpotency Class, Unipotent Geometric Inverses, and Corner Compatibility

This module develops the order-theoretic, functorial, and arithmetic theory of Mathlib's
nilpotency index `nilpotencyClass`, explicit truncated geometric-series inverses for unipotent
perturbations `1 - x` and `1 + x`, nilpotency compatibility on Pierce corner rings
`IsIdempotentElem.Corner`, and concrete `[Nontrivial]` arithmetic witnesses over `ZMod (p ^ m)`:

1. **Guarded characterization, functoriality, and symmetries of `nilpotencyClass`**:
   - Characterization of the junk value `0` on non-nilpotent elements
     (`nilpotencyClass_eq_zero_of_not_isNilpotent`, `nilpotencyClass_eq_zero_iff_not_isNilpotent`,
     `nilpotencyClass_one_eq_zero`, `IsUnit.nilpotencyClass_eq_zero`) together with the explicit
     totalized-default guard witness `nilpotencyClass_one_int_le_two` on `ℤ`.
   - Guarded order characterizations `IsNilpotent.nilpotencyClass_le_iff` and
     `IsNilpotent.lt_nilpotencyClass_iff` for nilpotent elements in a `MonoidWithZero`.
   - Monotonicity along zero-preserving monoid homomorphisms (`IsNilpotent.nilpotencyClass_map_le`),
     unconditional invariance along injective homomorphisms and multiplicative/ring equivalences
     (`nilpotencyClass_map_eq_of_injective`, `MulEquiv.nilpotencyClass_eq`,
     `RingEquiv.nilpotencyClass_eq`), opposite-monoid and negation invariance
     (`nilpotencyClass_op`, `nilpotencyClass_unop`, `nilpotencyClass_neg`), and invariance under
     multiplication by commuting units (`IsUnit.nilpotencyClass_mul_of_commute`,
     `IsUnit.nilpotencyClass_unit_mul_of_commute`).
2. **Commuting arithmetic, Jacobson cyclic shifts, powers, and products**:
   - Multiplicative and additive bounds under `Commute x y` (`Commute.nilpotencyClass_mul_le_left`,
     `Commute.nilpotencyClass_mul_le_right`, `Commute.nilpotencyClass_mul_le_min`,
     `Commute.nilpotencyClass_add_le`, `Commute.nilpotencyClass_sub_le`).
   - Jacobson's cyclic symmetry `IsNilpotent (x * y) ↔ IsNilpotent (y * x)`
     (`IsNilpotent.mul_comm`, `isNilpotent_mul_comm_iff`) with the sharp `+ 1` index bound
     `IsNilpotent.nilpotencyClass_mul_comm_le`.
   - Exact ceiling division formula `IsNilpotent.nilpotencyClass_pow` for positive powers `x ^ m`
     (`0 < m`), and exact supremum formulas on binary and finite indexed products
     (`IsNilpotent.nilpotencyClass_prod`, `IsNilpotent.nilpotencyClass_pi`, using
     `Prod.isNilpotent_iff` and `Pi.isNilpotent_iff` from `TauCeti.RingTheory.Nilpotent.Pi`).
3. **Truncated geometric-series inverses and Pierce corner compatibility**:
   - The canonical truncated geometric series `Ring.oneSubNilpotentInv` with its evaluation,
     truncation-invariance, and homomorphism API (`Ring.oneSubNilpotentInv_def`,
     `Ring.oneSubNilpotentInv_zero`, `Ring.oneSubNilpotentInv_one`,
     `Ring.oneSubNilpotentInv_of_not_isNilpotent`, `Ring.oneSubNilpotentInv_eq_geom_sum`,
     `Ring.map_oneSubNilpotentInv`, `Ring.commute_oneSubNilpotentInv`), two-sided inverse
     identities (`Ring.one_sub_mul_oneSubNilpotentInv`, `Ring.oneSubNilpotentInv_mul_one_sub`,
     `Ring.one_add_mul_oneSubNilpotentInv_neg`, `Ring.oneSubNilpotentInv_neg_mul_one_add`), and
     explicit bundled units `IsNilpotent.oneSubUnit` and `IsNilpotent.oneAddUnit`.
   - Compatibility of nontriviality, powers, `IsNilpotent`, `nilpotencyClass`, and
     `Ring.oneSubNilpotentInv` with `IsIdempotentElem.Corner`
     (`IsIdempotentElem.nontrivial_corner_iff`, `IsIdempotentElem.Corner.val_pow_succ`,
     `IsIdempotentElem.Corner.val_pow_of_ne_zero`, `IsIdempotentElem.isNilpotent_corner_iff`,
     `IsIdempotentElem.isNilpotent_compress_iff`,
     `IsIdempotentElem.nilpotencyClass_corner_of_ne_zero`,
     `IsIdempotentElem.nilpotencyClass_corner`, `IsIdempotentElem.oneSubNilpotentInv_corner`,
     using `IsIdempotentElem.Corner.val_sum` and `IsIdempotentElem.Corner.nontrivial` from
     `TauCeti.RingTheory.Idempotents.Corner.Basic`).
4. **Concrete `[Nontrivial]` arithmetic witnesses on `ZMod (p ^ m)`**:
   - Exact nilpotency class `m` for `(b : ZMod (b ^ m))` (`1 < b`, `0 < m`) and prime-power
     specialization `(p : ZMod (p ^ m))` (`ZMod.nontrivial_pow`, `ZMod.nontrivial_prime_pow`,
     `ZMod.isNilpotent_natCast_self_pow`, `ZMod.not_isNilpotent_one_pow`,
     `ZMod.nilpotencyClass_natCast_pow`, `ZMod.nilpotencyClass_natCast_prime_pow`), together with
     concrete `ZMod 8` witnesses (`ZMod.isNilpotent_two_eight`, `ZMod.not_isNilpotent_one_eight`,
     `ZMod.nilpotencyClass_two_eight`, `ZMod.oneSubNilpotentInv_two_eight`,
     `ZMod.one_sub_two_mul_oneSubNilpotentInv_eight`).

## Main declarations

- `nilpotencyClass_eq_zero_of_not_isNilpotent`, `nilpotencyClass_eq_zero_iff_not_isNilpotent`,
  `nilpotencyClass_one_eq_zero`, `IsUnit.nilpotencyClass_eq_zero`,
  `nilpotencyClass_one_int_le_two`: junk-value characterizations and totalized-default guard
  witness for `nilpotencyClass`.
- `IsNilpotent.nilpotencyClass_le_iff`, `IsNilpotent.lt_nilpotencyClass_iff`: guarded order
  characterizations of `nilpotencyClass`.
- `IsNilpotent.nilpotencyClass_map_le`, `nilpotencyClass_map_eq_of_injective`,
  `MulEquiv.nilpotencyClass_eq`, `RingEquiv.nilpotencyClass_eq`, `nilpotencyClass_op`,
  `nilpotencyClass_unop`, `nilpotencyClass_neg`, `IsUnit.nilpotencyClass_mul_of_commute`,
  `IsUnit.nilpotencyClass_unit_mul_of_commute`: functoriality and symmetry laws.
- `Commute.nilpotencyClass_mul_le_left`, `Commute.nilpotencyClass_mul_le_right`,
  `Commute.nilpotencyClass_mul_le_min`, `Commute.nilpotencyClass_add_le`,
  `Commute.nilpotencyClass_sub_le`: bounds on `nilpotencyClass` for commuting elements.
- `IsNilpotent.mul_comm`, `isNilpotent_mul_comm_iff`, `IsNilpotent.nilpotencyClass_mul_comm_le`,
  `IsNilpotent.nilpotencyClass_pow`, `IsNilpotent.nilpotencyClass_prod`,
  `IsNilpotent.nilpotencyClass_pi`: cyclic symmetry, power ceiling formula,
  and product supremum formulas.
- `Ring.oneSubNilpotentInv`, `IsNilpotent.oneSubUnit`, `IsNilpotent.oneAddUnit`: explicit
  geometric-series inverses and bundled unipotent units.
- `IsIdempotentElem.nontrivial_corner_iff`, `IsIdempotentElem.isNilpotent_corner_iff`,
  `IsIdempotentElem.nilpotencyClass_corner_of_ne_zero`, `IsIdempotentElem.nilpotencyClass_corner`,
  `IsIdempotentElem.oneSubNilpotentInv_corner`: Pierce corner ring compatibility.
- `ZMod.isNilpotent_natCast_self_pow` (from `TauCeti.Data.ZMod.Nilpotent`),
  `ZMod.nilpotencyClass_natCast_pow`, `ZMod.nilpotencyClass_natCast_prime_pow`,
  `ZMod.nilpotencyClass_two_eight`, `ZMod.one_sub_two_mul_oneSubNilpotentInv_eight`: arithmetic
  witnesses over `ZMod (p ^ m)`.
-/

public section

/-! ### Guarded characterization, functoriality, and symmetries of `nilpotencyClass` -/

section ZeroPow

variable {R : Type*} [Zero R] [Pow R ℕ]

/-- A non-nilpotent element receives the totalized value `0` under `nilpotencyClass`. -/
theorem nilpotencyClass_eq_zero_of_not_isNilpotent {x : R} (hx : ¬ IsNilpotent x) :
    nilpotencyClass x = 0 :=
  Nat.eq_zero_of_not_pos (mt isNilpotent_of_pos_nilpotencyClass hx)

end ZeroPow

section MonoidWithZero

variable {R S : Type*} [MonoidWithZero R]

/-- In a nontrivial monoid with zero, `nilpotencyClass x = 0` holds if and only if `x` is not
nilpotent. -/
theorem nilpotencyClass_eq_zero_iff_not_isNilpotent [Nontrivial R] {x : R} :
    nilpotencyClass x = 0 ↔ ¬ IsNilpotent x := by
  rw [← pos_nilpotencyClass_iff, Nat.pos_iff_ne_zero, not_not]

/-- In any monoid with zero, the multiplicative identity has `nilpotencyClass (1 : R) = 0`: in a
subsingleton monoid every element has class `0`, whereas in a nontrivial monoid `1` is not
nilpotent. -/
@[simp, grind =]
theorem nilpotencyClass_one_eq_zero : nilpotencyClass (1 : R) = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact nilpotencyClass_eq_zero_of_subsingleton
  · exact nilpotencyClass_eq_zero_of_not_isNilpotent not_isNilpotent_one

/-- Every unit in a monoid with zero has `nilpotencyClass u = 0`. -/
theorem IsUnit.nilpotencyClass_eq_zero {u : R} (hu : IsUnit u) : nilpotencyClass u = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact nilpotencyClass_eq_zero_of_subsingleton
  · exact nilpotencyClass_eq_zero_of_not_isNilpotent fun ⟨n, hn⟩ ↦ (hu.pow n).ne_zero hn

/-- Guarded upper-bound characterization of `nilpotencyClass`: for a nilpotent element `x` in a
monoid with zero, `nilpotencyClass x ≤ n` holds if and only if `x ^ n = 0`. -/
theorem IsNilpotent.nilpotencyClass_le_iff {x : R} (hx : IsNilpotent x) {n : ℕ} :
    nilpotencyClass x ≤ n ↔ x ^ n = 0 :=
  ⟨fun h ↦ pow_eq_zero_of_le h (pow_nilpotencyClass hx),
    TauCeti.nilpotencyClass_le_of_pow_eq_zero⟩

/-- Guarded strict lower-bound characterization of `nilpotencyClass`: for a nilpotent element `x`
in a monoid with zero, `n < nilpotencyClass x` holds if and only if `x ^ n ≠ 0`. -/
theorem IsNilpotent.lt_nilpotencyClass_iff {x : R} (hx : IsNilpotent x) {n : ℕ} :
    n < nilpotencyClass x ↔ x ^ n ≠ 0 := by
  rw [← not_le, hx.nilpotencyClass_le_iff]

/-- Applying a zero-preserving monoid homomorphism to a nilpotent element cannot increase its
`nilpotencyClass`. The nilpotency guard on `x` is essential because a non-nilpotent element has
junk class `0` while its image may become nilpotent of positive class. -/
theorem IsNilpotent.nilpotencyClass_map_le [MonoidWithZero S] {F : Type*} [FunLike F R S]
    [MonoidWithZeroHomClass F R S] {x : R} (hx : IsNilpotent x) (f : F) :
    nilpotencyClass (f x) ≤ nilpotencyClass x := by
  refine TauCeti.nilpotencyClass_le_of_pow_eq_zero ?_
  rw [← map_pow, pow_nilpotencyClass hx, map_zero]

/-- An injective zero-preserving monoid homomorphism preserves `nilpotencyClass` unconditionally
for all elements (both nilpotent and non-nilpotent). -/
theorem nilpotencyClass_map_eq_of_injective [MonoidWithZero S] {F : Type*} [FunLike F R S]
    [MonoidWithZeroHomClass F R S] {f : F} (hf : Function.Injective f) (x : R) :
    nilpotencyClass (f x) = nilpotencyClass x := by
  by_cases hx : IsNilpotent x
  · refine le_antisymm (hx.nilpotencyClass_map_le f) (hx.nilpotencyClass_le_iff.mpr ?_)
    exact (map_eq_zero_iff f hf).mp (by rw [map_pow]; exact pow_nilpotencyClass (hx.map f))
  · have hfx : ¬ IsNilpotent (f x) := mt (IsNilpotent.map_iff hf).mp hx
    rw [nilpotencyClass_eq_zero_of_not_isNilpotent hfx,
      nilpotencyClass_eq_zero_of_not_isNilpotent hx]

/-- A multiplicative equivalence between monoids with zero preserves `nilpotencyClass`. -/
@[simp, grind =]
theorem MulEquiv.nilpotencyClass_eq [MonoidWithZero S] (e : R ≃* S) (x : R) :
    nilpotencyClass (e x) = nilpotencyClass x :=
  nilpotencyClass_map_eq_of_injective e.injective x

/-- Passage to the opposite monoid preserves `nilpotencyClass`. -/
@[simp, grind =]
theorem nilpotencyClass_op (x : R) : nilpotencyClass (MulOpposite.op x) = nilpotencyClass x := by
  by_cases hx : IsNilpotent x
  · refine le_antisymm ?_ ?_
    · exact hx.op.nilpotencyClass_le_iff.mpr
        (by rw [← MulOpposite.op_pow, pow_nilpotencyClass hx, MulOpposite.op_zero])
    · refine hx.nilpotencyClass_le_iff.mpr (MulOpposite.op_injective ?_)
      rw [MulOpposite.op_pow, MulOpposite.op_zero]
      exact pow_nilpotencyClass hx.op
  · rw [nilpotencyClass_eq_zero_of_not_isNilpotent (mt isNilpotent_op.mp hx),
      nilpotencyClass_eq_zero_of_not_isNilpotent hx]

/-- Unwrapping from the opposite monoid preserves `nilpotencyClass`. -/
@[simp, grind =]
theorem nilpotencyClass_unop (x : Rᵐᵒᵖ) :
    nilpotencyClass (MulOpposite.unop x) = nilpotencyClass x := by
  rw [← nilpotencyClass_op (MulOpposite.unop x), MulOpposite.op_unop]

/-- Multiplying on the right by a commuting unit preserves `nilpotencyClass` unconditionally. -/
theorem IsUnit.nilpotencyClass_mul_of_commute {x u : R} (hu : IsUnit u) (h_comm : Commute x u) :
    nilpotencyClass (x * u) = nilpotencyClass x := by
  by_cases hx : IsNilpotent x
  · have hxu : IsNilpotent (x * u) := (hu.isNilpotent_mul_unit_of_commute_iff h_comm).mpr hx
    refine le_antisymm (hxu.nilpotencyClass_le_iff.mpr ?_) (hx.nilpotencyClass_le_iff.mpr ?_)
    · rw [h_comm.mul_pow, pow_nilpotencyClass hx, zero_mul]
    · have hpow := pow_nilpotencyClass hxu
      rw [h_comm.mul_pow] at hpow
      exact (hu.pow _).mul_left_eq_zero.mp hpow
  · have hxu : ¬ IsNilpotent (x * u) := mt (hu.isNilpotent_mul_unit_of_commute_iff h_comm).mp hx
    rw [nilpotencyClass_eq_zero_of_not_isNilpotent hxu,
      nilpotencyClass_eq_zero_of_not_isNilpotent hx]

/-- Multiplying on the left by a commuting unit preserves `nilpotencyClass` unconditionally. -/
theorem IsUnit.nilpotencyClass_unit_mul_of_commute {x u : R} (hu : IsUnit u)
    (h_comm : Commute x u) : nilpotencyClass (u * x) = nilpotencyClass x := by
  rw [← h_comm.eq]
  exact hu.nilpotencyClass_mul_of_commute h_comm

end MonoidWithZero

section RingEquiv

/-- A ring equivalence between semirings preserves `nilpotencyClass`. -/
@[simp, grind =]
theorem RingEquiv.nilpotencyClass_eq {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    (x : R) : nilpotencyClass (e x) = nilpotencyClass x :=
  nilpotencyClass_map_eq_of_injective e.injective x

end RingEquiv

section Neg

variable {R : Type*} [Ring R]

/-- Negation in a ring preserves `nilpotencyClass` unconditionally. -/
@[simp, grind =]
theorem nilpotencyClass_neg (x : R) : nilpotencyClass (-x) = nilpotencyClass x := by
  rw [← neg_one_mul]
  exact isUnit_one.neg.nilpotencyClass_unit_mul_of_commute (Commute.one_right x).neg_right

end Neg

/-- Explicit guard witness over `ℤ` demonstrating why `IsNilpotent.nilpotencyClass_le_iff`
requires `IsNilpotent x`: the non-nilpotent element `1 : ℤ` satisfies
`nilpotencyClass (1 : ℤ) ≤ 2` via the junk value `0`, even though `¬ IsNilpotent (1 : ℤ)`. -/
theorem nilpotencyClass_one_int_le_two :
    nilpotencyClass (1 : ℤ) ≤ 2 ∧ ¬ IsNilpotent (1 : ℤ) :=
  ⟨by simp, not_isNilpotent_one⟩

/-! ### Commuting arithmetic, Jacobson cyclic shifts, powers, and products -/

namespace Commute

section MonoidWithZero

variable {R : Type*} [MonoidWithZero R] {x y : R}

/-- If `x` and `y` commute and `x` is nilpotent, then
`nilpotencyClass (x * y) ≤ nilpotencyClass x`. -/
theorem nilpotencyClass_mul_le_left (h : Commute x y) (hx : IsNilpotent x) :
    nilpotencyClass (x * y) ≤ nilpotencyClass x := by
  refine TauCeti.nilpotencyClass_le_of_pow_eq_zero ?_
  rw [h.mul_pow, pow_nilpotencyClass hx, zero_mul]

/-- If `x` and `y` commute and `y` is nilpotent, then
`nilpotencyClass (x * y) ≤ nilpotencyClass y`. -/
theorem nilpotencyClass_mul_le_right (h : Commute x y) (hy : IsNilpotent y) :
    nilpotencyClass (x * y) ≤ nilpotencyClass y := by
  rw [h.eq]
  exact h.symm.nilpotencyClass_mul_le_left hy

/-- If `x` and `y` are commuting nilpotent elements, then `nilpotencyClass (x * y)` is bounded by
`min (nilpotencyClass x) (nilpotencyClass y)`. -/
theorem nilpotencyClass_mul_le_min (h : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilpotencyClass (x * y) ≤ min (nilpotencyClass x) (nilpotencyClass y) :=
  le_min (h.nilpotencyClass_mul_le_left hx) (h.nilpotencyClass_mul_le_right hy)

end MonoidWithZero

section Semiring

variable {R : Type*} [Semiring R] {x y : R}

/-- Binomial index bound for commuting nilpotent elements in a semiring:
`nilpotencyClass (x + y) ≤ nilpotencyClass x + nilpotencyClass y - 1`. -/
theorem nilpotencyClass_add_le (h : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilpotencyClass (x + y) ≤ nilpotencyClass x + nilpotencyClass y - 1 :=
  TauCeti.nilpotencyClass_le_of_pow_eq_zero
    (h.add_pow_add_eq_zero_of_pow_eq_zero (pow_nilpotencyClass hx) (pow_nilpotencyClass hy))

end Semiring

section Ring

variable {R : Type*} [Ring R] {x y : R}

/-- Binomial index bound for the difference of commuting nilpotent elements in a ring:
`nilpotencyClass (x - y) ≤ nilpotencyClass x + nilpotencyClass y - 1`. -/
theorem nilpotencyClass_sub_le (h : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilpotencyClass (x - y) ≤ nilpotencyClass x + nilpotencyClass y - 1 := by
  rw [sub_eq_add_neg, ← nilpotencyClass_neg y]
  exact h.neg_right.nilpotencyClass_add_le hx hy.neg

end Ring

end Commute

section CyclicAndPow

private lemma mul_pow_succ_eq {M : Type*} [Monoid M] (x y : M) (n : ℕ) :
    (y * x) ^ (n + 1) = y * (x * y) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, ih, mul_assoc]

private lemma ceil_div_le_iff {n m k : ℕ} (hm : 0 < m) :
    (n + m - 1) / m ≤ k ↔ n ≤ m * k := by
  constructor
  · intro h
    have hmul : m * ((n + m - 1) / m) ≤ m * k := Nat.mul_le_mul_left m h
    have hdiv : m * ((n + m - 1) / m) + (n + m - 1) % m = n + m - 1 :=
      Nat.div_add_mod (n + m - 1) m
    have hmod : (n + m - 1) % m < m := Nat.mod_lt (n + m - 1) hm
    omega
  · intro h
    have hle : n + m - 1 ≤ (m - 1) + k * m := by
      rw [mul_comm] at h
      omega
    calc
      (n + m - 1) / m ≤ ((m - 1) + k * m) / m := Nat.div_le_div_right hle
      _ = (m - 1) / m + k := Nat.add_mul_div_right (m - 1) k hm
      _ = k := by rw [Nat.div_eq_of_lt (by omega : m - 1 < m), zero_add]

variable {R : Type*} [MonoidWithZero R]

/-- Jacobson's cyclic shift for nilpotent elements: if `x * y` is nilpotent, then `y * x` is
nilpotent. -/
theorem IsNilpotent.mul_comm {x y : R} (h : IsNilpotent (x * y)) : IsNilpotent (y * x) :=
  ⟨nilpotencyClass (x * y) + 1, by
    rw [mul_pow_succ_eq, pow_nilpotencyClass h, mul_zero, zero_mul]⟩

/-- Jacobson's cyclic symmetry of nilpotency in any monoid with zero: `x * y` is nilpotent if and
only if `y * x` is nilpotent. -/
theorem isNilpotent_mul_comm_iff {x y : R} : IsNilpotent (x * y) ↔ IsNilpotent (y * x) :=
  ⟨IsNilpotent.mul_comm, IsNilpotent.mul_comm⟩

/-- Cyclic shift bound on `nilpotencyClass`: if `x * y` is nilpotent, then
`nilpotencyClass (y * x) ≤ nilpotencyClass (x * y) + 1`. -/
theorem IsNilpotent.nilpotencyClass_mul_comm_le {x y : R} (h : IsNilpotent (x * y)) :
    nilpotencyClass (y * x) ≤ nilpotencyClass (x * y) + 1 := by
  refine TauCeti.nilpotencyClass_le_of_pow_eq_zero ?_
  rw [mul_pow_succ_eq, pow_nilpotencyClass h, mul_zero, zero_mul]

/-- Exact ceiling division formula for the nilpotency class of a positive power: for a nilpotent
element `x` and `0 < m`, `nilpotencyClass (x ^ m) = (nilpotencyClass x + m - 1) / m`. -/
theorem IsNilpotent.nilpotencyClass_pow {x : R} (hx : IsNilpotent x) {m : ℕ} (hm : 0 < m) :
    nilpotencyClass (x ^ m) = (nilpotencyClass x + m - 1) / m := by
  have hx_pow : IsNilpotent (x ^ m) := hx.pow_of_pos hm.ne'
  have hiff : ∀ k, nilpotencyClass (x ^ m) ≤ k ↔
      (nilpotencyClass x + m - 1) / m ≤ k := fun k ↦ by
    rw [hx_pow.nilpotencyClass_le_iff, ← pow_mul, ← hx.nilpotencyClass_le_iff,
      ceil_div_le_iff hm]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

end CyclicAndPow

section ProdAndPi

/-- Exact product formula for `nilpotencyClass`: for any nilpotent pair `p : R × S` in a product
of monoids with zero (without nontriviality assumptions on either factor),
`nilpotencyClass p = max (nilpotencyClass p.1) (nilpotencyClass p.2)`. -/
theorem IsNilpotent.nilpotencyClass_prod {R S : Type*} [MonoidWithZero R] [MonoidWithZero S]
    {p : R × S} (hp : IsNilpotent p) :
    nilpotencyClass p = max (nilpotencyClass p.1) (nilpotencyClass p.2) := by
  obtain ⟨hp₁, hp₂⟩ := Prod.isNilpotent_iff.mp hp
  have hiff : ∀ k, nilpotencyClass p ≤ k ↔
      max (nilpotencyClass p.1) (nilpotencyClass p.2) ≤ k := fun k ↦ by
    rw [hp.nilpotencyClass_le_iff, Prod.ext_iff]
    change p.1 ^ k = 0 ∧ p.2 ^ k = 0 ↔ _
    rw [← hp₁.nilpotencyClass_le_iff, ← hp₂.nilpotencyClass_le_iff, max_le_iff]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Exact finite-product supremum formula for `nilpotencyClass`: for any nilpotent tuple
`f : ∀ i, R i` over a `Fintype` index `ι`, `nilpotencyClass f` equals the supremum of the
coordinate nilpotency classes. -/
theorem IsNilpotent.nilpotencyClass_pi {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, MonoidWithZero (R i)] {f : ∀ i, R i} (hf : IsNilpotent f) :
    nilpotencyClass f = Finset.univ.sup fun i ↦ nilpotencyClass (f i) := by
  have hfi : ∀ i, IsNilpotent (f i) := Pi.isNilpotent_iff.mp hf
  have hiff : ∀ k, nilpotencyClass f ≤ k ↔
      (Finset.univ.sup fun i ↦ nilpotencyClass (f i)) ≤ k := fun k ↦ by
    rw [hf.nilpotencyClass_le_iff, funext_iff, Finset.sup_le_iff]
    refine ⟨fun h i _ ↦ (hfi i).nilpotencyClass_le_iff.mpr (h i),
      fun h i ↦ (hfi i).nilpotencyClass_le_iff.mp (h i (Finset.mem_univ i))⟩
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

end ProdAndPi

/-! ### Truncated geometric-series inverses and Pierce corner compatibility -/

namespace Ring

section Semiring

variable {R S : Type*} [Semiring R]

/-- Truncated geometric series `∑ i < nilpotencyClass x, x ^ i`, providing the canonical two-sided
inverse of `1 - x` whenever `x` is nilpotent in a ring. -/
noncomputable def oneSubNilpotentInv (x : R) : R :=
  ∑ i ∈ Finset.range (nilpotencyClass x), x ^ i

/-- Definitional expansion of `Ring.oneSubNilpotentInv`. -/
theorem oneSubNilpotentInv_def (x : R) :
    oneSubNilpotentInv x = ∑ i ∈ Finset.range (nilpotencyClass x), x ^ i :=
  (rfl)

/-- Evaluating `Ring.oneSubNilpotentInv` at `0` yields `1`. -/
@[simp, grind =]
theorem oneSubNilpotentInv_zero : oneSubNilpotentInv (0 : R) = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [oneSubNilpotentInv_def, nilpotencyClass_zero, Finset.sum_range_one, pow_zero]

/-- Evaluating `Ring.oneSubNilpotentInv` at `1` yields the empty sum `0`. -/
@[simp, grind =]
theorem oneSubNilpotentInv_one : oneSubNilpotentInv (1 : R) = 0 := by
  rw [oneSubNilpotentInv_def, nilpotencyClass_one_eq_zero, Finset.sum_range_zero]

/-- On a non-nilpotent element, `Ring.oneSubNilpotentInv` takes the empty-sum value `0`. -/
theorem oneSubNilpotentInv_of_not_isNilpotent {x : R} (hx : ¬ IsNilpotent x) :
    oneSubNilpotentInv x = 0 := by
  rw [oneSubNilpotentInv_def, nilpotencyClass_eq_zero_of_not_isNilpotent hx, Finset.sum_range_zero]

/-- Truncation invariance of `Ring.oneSubNilpotentInv`: if `x ^ n = 0`, the sum up to
`nilpotencyClass x` agrees with the geometric sum up to `n`. -/
theorem oneSubNilpotentInv_eq_geom_sum {x : R} {n : ℕ} (h : x ^ n = 0) :
    oneSubNilpotentInv x = ∑ i ∈ Finset.range n, x ^ i := by
  have hx : IsNilpotent x := ⟨n, h⟩
  rw [oneSubNilpotentInv_def]
  refine Finset.sum_subset (Finset.range_mono (TauCeti.nilpotencyClass_le_of_pow_eq_zero h)) ?_
  intro i _ hi
  exact hx.nilpotencyClass_le_iff.mp (not_lt.mp (Finset.mem_range.not.mp hi))

/-- Ring homomorphisms preserve `Ring.oneSubNilpotentInv` on nilpotent elements. -/
theorem map_oneSubNilpotentInv [Semiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    {x : R} (hx : IsNilpotent x) (f : F) :
    f (oneSubNilpotentInv x) = oneSubNilpotentInv (f x) := by
  have hfx : (f x) ^ nilpotencyClass x = 0 := by
    rw [← map_pow, pow_nilpotencyClass hx, map_zero]
  rw [oneSubNilpotentInv_def, oneSubNilpotentInv_eq_geom_sum hfx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_pow f x i

/-- Any element commuting with `x` also commutes with `Ring.oneSubNilpotentInv x`. -/
theorem commute_oneSubNilpotentInv {x y : R} (h : Commute x y) :
    Commute (oneSubNilpotentInv x) y := by
  rw [oneSubNilpotentInv_def]
  exact Commute.sum_left _ _ _ fun i _ ↦ h.pow_left i

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Right-inverse identity `(1 - x) * Ring.oneSubNilpotentInv x = 1` for nilpotent `x`. -/
theorem one_sub_mul_oneSubNilpotentInv {x : R} (hx : IsNilpotent x) :
    (1 - x) * oneSubNilpotentInv x = 1 := by
  rw [oneSubNilpotentInv_def, mul_neg_geom_sum, pow_nilpotencyClass hx, sub_zero]

/-- Left-inverse identity `Ring.oneSubNilpotentInv x * (1 - x) = 1` for nilpotent `x`. -/
theorem oneSubNilpotentInv_mul_one_sub {x : R} (hx : IsNilpotent x) :
    oneSubNilpotentInv x * (1 - x) = 1 := by
  rw [oneSubNilpotentInv_def, geom_sum_mul_neg, pow_nilpotencyClass hx, sub_zero]

/-- Right-inverse identity `(1 + x) * Ring.oneSubNilpotentInv (-x) = 1` for nilpotent `x`. -/
theorem one_add_mul_oneSubNilpotentInv_neg {x : R} (hx : IsNilpotent x) :
    (1 + x) * oneSubNilpotentInv (-x) = 1 := by
  simpa [sub_neg_eq_add] using one_sub_mul_oneSubNilpotentInv hx.neg

/-- Left-inverse identity `Ring.oneSubNilpotentInv (-x) * (1 + x) = 1` for nilpotent `x`. -/
theorem oneSubNilpotentInv_neg_mul_one_add {x : R} (hx : IsNilpotent x) :
    oneSubNilpotentInv (-x) * (1 + x) = 1 := by
  simpa [sub_neg_eq_add] using oneSubNilpotentInv_mul_one_sub hx.neg

end Ring

end Ring

namespace IsNilpotent

section Ring

variable {R : Type*} [Ring R]

/-- Explicit bundled unit for `1 - x` when `x` is nilpotent, with explicit geometric-series inverse
`Ring.oneSubNilpotentInv x`. -/
noncomputable def oneSubUnit {x : R} (hx : IsNilpotent x) : Rˣ where
  val := 1 - x
  inv := Ring.oneSubNilpotentInv x
  val_inv := Ring.one_sub_mul_oneSubNilpotentInv hx
  inv_val := Ring.oneSubNilpotentInv_mul_one_sub hx

/-- The underlying ring element of `hx.oneSubUnit` is `1 - x`. -/
@[simp, grind =]
theorem val_oneSubUnit {x : R} (hx : IsNilpotent x) : (hx.oneSubUnit : R) = 1 - x :=
  (rfl)

/-- The underlying ring element of `hx.oneSubUnit⁻¹` is `Ring.oneSubNilpotentInv x`. -/
@[simp, grind =]
theorem val_inv_oneSubUnit {x : R} (hx : IsNilpotent x) :
    ((hx.oneSubUnit⁻¹ : Rˣ) : R) = Ring.oneSubNilpotentInv x :=
  (rfl)

/-- For `x = 0`, the unipotent unit `oneSubUnit` equals `1`. -/
@[simp, grind =]
theorem oneSubUnit_zero : (IsNilpotent.zero : IsNilpotent (0 : R)).oneSubUnit = 1 :=
  Units.ext (by simp)

/-- Explicit bundled unit for `1 + x` when `x` is nilpotent, with explicit alternating
geometric-series inverse `Ring.oneSubNilpotentInv (-x)`. -/
noncomputable def oneAddUnit {x : R} (hx : IsNilpotent x) : Rˣ where
  val := 1 + x
  inv := Ring.oneSubNilpotentInv (-x)
  val_inv := Ring.one_add_mul_oneSubNilpotentInv_neg hx
  inv_val := Ring.oneSubNilpotentInv_neg_mul_one_add hx

/-- The underlying ring element of `hx.oneAddUnit` is `1 + x`. -/
@[simp, grind =]
theorem val_oneAddUnit {x : R} (hx : IsNilpotent x) : (hx.oneAddUnit : R) = 1 + x :=
  (rfl)

/-- The underlying ring element of `hx.oneAddUnit⁻¹` is `Ring.oneSubNilpotentInv (-x)`. -/
@[simp, grind =]
theorem val_inv_oneAddUnit {x : R} (hx : IsNilpotent x) :
    ((hx.oneAddUnit⁻¹ : Rˣ) : R) = Ring.oneSubNilpotentInv (-x) :=
  (rfl)

/-- For `x = 0`, the unipotent unit `oneAddUnit` equals `1`. -/
@[simp, grind =]
theorem oneAddUnit_zero : (IsNilpotent.zero : IsNilpotent (0 : R)).oneAddUnit = 1 :=
  Units.ext (by simp)

end Ring

end IsNilpotent

namespace IsIdempotentElem

section NonUnitalSemiring

variable {R : Type*} [NonUnitalSemiring R] {e : R} (he : IsIdempotentElem e)

/-- The Pierce corner ring `he.Corner` of an idempotent `e` is nontrivial if and only if
`e ≠ 0`. -/
theorem nontrivial_corner_iff : Nontrivial he.Corner ↔ e ≠ 0 := by
  refine ⟨fun h he0 ↦ ?_, Corner.nontrivial he⟩
  obtain ⟨x, y, hxy⟩ := h
  have hx0 : x.val = 0 := by
    calc
      x.val = e * x.val := (he.mul_corner_val x).symm
      _ = 0 * x.val := congrArg (· * x.val) he0
      _ = 0 := zero_mul x.val
  have hy0 : y.val = 0 := by
    calc
      y.val = e * y.val := (he.mul_corner_val y).symm
      _ = 0 * y.val := congrArg (· * y.val) he0
      _ = 0 := zero_mul y.val
  exact hxy (Subtype.ext (hx0.trans hy0.symm))

end NonUnitalSemiring

section Semiring

variable {R : Type*} [Semiring R] {e : R} (he : IsIdempotentElem e)

/-- Successor powers in `he.Corner` agree with powers of the underlying element in `R`. -/
@[simp, grind =]
theorem Corner.val_pow_succ {he : IsIdempotentElem e} (x : he.Corner) (n : ℕ) :
    (x ^ (n + 1)).val = x.val ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ x (n + 1), Corner.val_mul, ih, ← pow_succ x.val (n + 1)]

/-- Positive powers in `he.Corner` agree with powers of the underlying element in `R`. -/
theorem Corner.val_pow_of_ne_zero {he : IsIdempotentElem e} (x : he.Corner) {n : ℕ}
    (hn : n ≠ 0) : (x ^ n).val = x.val ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact Corner.val_pow_succ x k

/-- An element of the Pierce corner `he.Corner` is nilpotent if and only if its ambient value in
`R` is nilpotent. -/
@[simp, grind =]
theorem isNilpotent_corner_iff {x : he.Corner} : IsNilpotent x ↔ IsNilpotent x.val := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩⟩
  · have hpow : x ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
    simpa only [Corner.val_pow_succ, Corner.val_zero] using congrArg Subtype.val hpow
  · apply Subtype.ext
    rw [Corner.val_pow_succ, pow_succ, hn, zero_mul, Corner.val_zero]

/-- The compression `he.compress r` is nilpotent in `he.Corner` if and only if `e * r * e` is
nilpotent in `R`. -/
theorem isNilpotent_compress_iff {r : R} :
    IsNilpotent (he.compress r) ↔ IsNilpotent (e * r * e) := by
  rw [he.isNilpotent_corner_iff, val_compress]

/-- When `e ≠ 0`, the nilpotency class of any element `x : he.Corner` equals the ambient
nilpotency class `nilpotencyClass x.1` in `R`. -/
theorem nilpotencyClass_corner_of_ne_zero (he_ne : e ≠ 0) (x : he.Corner) :
    nilpotencyClass x = nilpotencyClass x.val := by
  have hR : Nontrivial R := ⟨⟨e, 0, he_ne⟩⟩
  have hC : Nontrivial he.Corner := he.nontrivial_corner_iff.mpr he_ne
  by_cases hx : IsNilpotent x
  · have hx1 : IsNilpotent x.val := he.isNilpotent_corner_iff.mp hx
    have hpos : 0 < nilpotencyClass x := pos_nilpotencyClass_iff.mpr hx
    have hpos1 : 0 < nilpotencyClass x.val := pos_nilpotencyClass_iff.mpr hx1
    refine le_antisymm ?_ ?_
    · refine hx.nilpotencyClass_le_iff.mpr (Subtype.ext ?_)
      rw [Corner.val_pow_of_ne_zero x hpos1.ne', pow_nilpotencyClass hx1, Corner.val_zero]
    · refine hx1.nilpotencyClass_le_iff.mpr ?_
      rw [← Corner.val_pow_of_ne_zero x hpos.ne', pow_nilpotencyClass hx, Corner.val_zero]
  · have hx1 : ¬ IsNilpotent x.val := mt he.isNilpotent_corner_iff.mpr hx
    rw [nilpotencyClass_eq_zero_of_not_isNilpotent hx,
      nilpotencyClass_eq_zero_of_not_isNilpotent hx1]

/-- In a nontrivial Pierce corner ring `he.Corner`, `nilpotencyClass` agrees with the ambient
`nilpotencyClass` on all elements. -/
@[simp, grind =]
theorem nilpotencyClass_corner [Nontrivial he.Corner] (x : he.Corner) :
    nilpotencyClass x = nilpotencyClass x.val :=
  he.nilpotencyClass_corner_of_ne_zero (he.nontrivial_corner_iff.mp ‹_›) x

/-- For a nilpotent element `x` of `he.Corner`, the geometric-series inverse in `he.Corner` is the
compression of `Ring.oneSubNilpotentInv x.1` from the ambient semiring. -/
theorem oneSubNilpotentInv_corner {x : he.Corner} (hx : IsNilpotent x) :
    Ring.oneSubNilpotentInv x = he.compress (Ring.oneSubNilpotentInv x.val) := by
  obtain ⟨n, hn⟩ := he.isNilpotent_corner_iff.mp hx
  have hxn : x ^ (n + 1) = 0 := Subtype.ext <| by
    rw [Corner.val_pow_succ, pow_succ, hn, zero_mul, Corner.val_zero]
  have hx1n : x.val ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  rw [Ring.oneSubNilpotentInv_eq_geom_sum hxn, Ring.oneSubNilpotentInv_eq_geom_sum hx1n]
  apply Subtype.ext
  rw [Corner.val_sum, val_compress, Finset.mul_sum, Finset.sum_mul, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [pow_zero, Corner.val_one, mul_one, he.eq, Corner.val_pow_succ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Corner.val_pow_succ, he.mul_corner_val, he.corner_val_mul, Corner.val_pow_succ]

end Semiring

end IsIdempotentElem

/-! ### Concrete `[Nontrivial]` arithmetic witnesses on `ZMod (p ^ m)` -/

namespace ZMod

/-- For `1 < b` and `0 < m`, `ZMod (b ^ m)` is nontrivial. -/
theorem nontrivial_pow {b m : ℕ} (hb : 1 < b) (hm : 0 < m) : Nontrivial (ZMod (b ^ m)) :=
  ZMod.nontrivial_iff.mpr (one_lt_pow₀ hb hm.ne').ne'

/-- For a prime `p` and `0 < m`, `ZMod (p ^ m)` is nontrivial. -/
theorem nontrivial_prime_pow (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    Nontrivial (ZMod (p ^ m)) :=
  nontrivial_pow (Fact.out : p.Prime).one_lt hm

/-- For `1 < b` and `0 < m`, `(1 : ZMod (b ^ m))` is not nilpotent. -/
theorem not_isNilpotent_one_pow {b m : ℕ} (hb : 1 < b) (hm : 0 < m) :
    ¬ IsNilpotent (1 : ZMod (b ^ m)) := by
  have := nontrivial_pow hb hm
  exact not_isNilpotent_one

/-- For `1 < b` and `0 < m`, the nilpotency class of `(b : ZMod (b ^ m))` is `m`. -/
theorem nilpotencyClass_natCast_pow {b m : ℕ} (hb : 1 < b) (hm : 0 < m) :
    nilpotencyClass (b : ZMod (b ^ m)) = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine nilpotencyClass_eq_succ_iff.mpr ⟨by rw [← Nat.cast_pow, ZMod.natCast_self], ?_⟩
  rw [← Nat.cast_pow, ne_eq, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle : b ^ (k + 1) ≤ b ^ k := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdvd
  have hlt : b ^ k < b ^ (k + 1) := Nat.pow_lt_pow_right hb (Nat.lt_succ_self k)
  omega

/-- For a prime `p` and `0 < m`, `(p : ZMod (p ^ m))` has exact nilpotency class `m`. -/
theorem nilpotencyClass_natCast_prime_pow (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    nilpotencyClass (p : ZMod (p ^ m)) = m :=
  nilpotencyClass_natCast_pow (Fact.out : p.Prime).one_lt hm

/-- Positive nilpotency witness `(2 : ZMod 8)` in the nontrivial ring `ZMod 8`. -/
theorem isNilpotent_two_eight : IsNilpotent (2 : ZMod 8) := by
  simpa using isNilpotent_natCast_self_pow (p := 2) (n := 3)

/-- Negative nilpotency witness `(1 : ZMod 8)` in the nontrivial ring `ZMod 8`. -/
theorem not_isNilpotent_one_eight : ¬ IsNilpotent (1 : ZMod 8) :=
  not_isNilpotent_one_pow (b := 2) (m := 3) (by omega) (by omega)

/-- Concrete specialization: `(2 : ZMod 8)` has exact nilpotency class `3`. -/
theorem nilpotencyClass_two_eight : nilpotencyClass (2 : ZMod 8) = 3 := by
  have h := nilpotencyClass_natCast_pow (b := 2) (m := 3) (by omega) (by omega)
  simpa using h

/-- Concrete evaluation: the truncated geometric inverse of `1 - (2 : ZMod 8)` equals `7`. -/
theorem oneSubNilpotentInv_two_eight : Ring.oneSubNilpotentInv (2 : ZMod 8) = 7 := by
  rw [Ring.oneSubNilpotentInv_def, nilpotencyClass_two_eight]
  decide

/-- Concrete unit-inverse witness `(1 - 2) * Ring.oneSubNilpotentInv 2 = 1` in `ZMod 8`. -/
theorem one_sub_two_mul_oneSubNilpotentInv_eight :
    (1 - (2 : ZMod 8)) * Ring.oneSubNilpotentInv (2 : ZMod 8) = 1 :=
  Ring.one_sub_mul_oneSubNilpotentInv isNilpotent_two_eight

end ZMod

end
