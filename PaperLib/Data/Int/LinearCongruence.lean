module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Data.Int.LinearCongruence

/-!
# Euclidean Floor-Remainders and Integer Linear Congruences

This module develops the arithmetic theory of Euclidean floor-remainders over `ℤ` and general
affine congruences `(a * x + b) % k = c % k`:
1. Rational floor quotients `⌊(a : ℚ) / (k : ℚ)⌋` vs `Int.ediv` / `Int.emod` for `0 < k`,
   sharpness at negative moduli, interval bounds, affine/negation/iterated remainder laws, and
   coprime cancellation modulo `k`;
2. Solvability (`Int.IsLinearCongruenceSolvable`), GCD criterion `(Int.gcd a k : ℤ) ∣ c - b`,
   explicit Bézout solutions, decidability, and integer coset `x₀ + ℤ · (k / Int.gcd a k)`;
3. Canonical solutions `Int.linearCongruenceSolutions` in `[0, k) ∩ ℤ` and minimal solution
   `Int.minLinearCongruenceSol`, with step bound `< k / Int.gcd a k`, remainder formula,
   progression decomposition, and cardinality `Int.gcd a k`;
4. Unique canonical solvability under coprimality (`Int.existsUnique_nonneg_lt_and_dvd_mul_sub`)
   and complementary shift symmetry `x₀ + x₀' + 1 = k` when `b + c ≡ a [ZMOD k]`.

## Main declarations

- `Int.floor_ratCast_div_eq_ediv`, `Int.sub_mul_floor_ratCast_div_eq_emod`,
  `Int.floor_ratCast_div_ne_ediv_neg_two`, `Int.sub_mul_floor_ratCast_div_ne_emod_neg_two`:
  rational floor quotient/remainder bridge for `0 < k` and sharpness at negative moduli
- `Int.neg_emod_eq_sub`, `Int.mul_emod_eq_emod_iff_of_gcd_eq_one`,
  `Int.mul_emod_eq_zero_iff_of_gcd_eq_one`: remainder negation and coprime cancellation laws
- `Int.IsLinearCongruenceSolvable`, `Int.isLinearCongruenceSolvable_iff_gcd_dvd`,
  `Int.setOf_linear_emod_eq_emod_eq`: solvability predicate, GCD criterion, and integer coset
- `Int.linearCongruenceSolutions`, `Int.minLinearCongruenceSol`,
  `Int.linearCongruenceSolutions_eq_image_range`, `Int.card_linearCongruenceSolutions`: canonical
  solution `Finset`, minimal nonnegative solution, progression decomposition, and cardinality
- `Int.existsUnique_linear_emod_eq_emod_of_gcd_eq_one`,
  `Int.existsUnique_nonneg_lt_and_dvd_mul_sub`,
  `Int.add_minLinearCongruenceSol_add_one_eq_of_modEq`: coprime uniqueness in `[0, k)` and
  complementary shift identities

## References

* Andres M. Salazar, *Exact Formulas for Coprime Representations of Even Integers Avoiding a
  Prime*, arXiv:2604.02386 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Int

section FloorRemainder

/-- For `a : ℤ` and `0 < k`, `⌊(a : ℚ) / (k : ℚ)⌋` equals the Euclidean quotient `a / k`. -/
theorem floor_ratCast_div_eq_ediv {k : ℤ} (hk : 0 < k) (a : ℤ) :
    ⌊(a : ℚ) / (k : ℚ)⌋ = a / k := by
  lift k to ℕ using hk.le
  exact Rat.floor_intCast_div_natCast a k

/-- For `a : ℤ` and `0 < k`, `a - k * ⌊(a : ℚ) / (k : ℚ)⌋` equals `a % k`. -/
theorem sub_mul_floor_ratCast_div_eq_emod {k : ℤ} (hk : 0 < k) (a : ℤ) :
    a - k * ⌊(a : ℚ) / (k : ℚ)⌋ = a % k := by
  rw [floor_ratCast_div_eq_ediv hk, ← emod_def]

/-- Sharpness of `0 < k` in `Int.floor_ratCast_div_eq_ediv` at `k = -2` and `a = -1`:
`⌊(-1 : ℚ) / (-2 : ℚ)⌋ = 0` whereas `(-1 : ℤ) / (-2 : ℤ) = 1`. -/
theorem floor_ratCast_div_ne_ediv_neg_two :
    ⌊((-1 : ℤ) : ℚ) / ((-2 : ℤ) : ℚ)⌋ ≠ (-1 : ℤ) / (-2 : ℤ) := by norm_num

/-- Sharpness of `0 < k` in `Int.sub_mul_floor_ratCast_div_eq_emod` at `k = -2` and `a = -1`. -/
theorem sub_mul_floor_ratCast_div_ne_emod_neg_two :
    (-1 : ℤ) - (-2 : ℤ) * ⌊((-1 : ℤ) : ℚ) / ((-2 : ℤ) : ℚ)⌋ ≠ (-1 : ℤ) % (-2 : ℤ) := by norm_num

/-- On `ℤ`, `Finset.Ico a b` coincides with `Finset.Icc a (b - 1)`. -/
theorem Ico_eq_Icc_sub_one (a b : ℤ) : Finset.Ico a b = Finset.Icc a (b - 1) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

/-- For `0 < k` and `a : ℤ`, `a % k` belongs to `Finset.Ico 0 k`. -/
theorem emod_mem_Ico {k : ℤ} (hk : 0 < k) (a : ℤ) : a % k ∈ Finset.Ico 0 k :=
  Finset.mem_Ico.mpr ⟨emod_nonneg a hk.ne', emod_lt_of_pos a hk⟩

/-- For `0 < k` and `a : ℤ`, `a % k` belongs to `Finset.Icc 0 (k - 1)`. -/
theorem emod_mem_Icc {k : ℤ} (hk : 0 < k) (a : ℤ) : a % k ∈ Finset.Icc 0 (k - 1) :=
  Ico_eq_Icc_sub_one 0 k ▸ emod_mem_Ico hk a

/-- For `0 < k` and `a : ℤ`, `a % k ≤ k - 1`. -/
theorem emod_le_sub_one {k : ℤ} (hk : 0 < k) (a : ℤ) : a % k ≤ k - 1 :=
  (Finset.mem_Icc.mp (emod_mem_Icc hk a)).2

/-- Right-factor affine remainder reduction `(a * b + c) % k = (a * (b % k) + c % k) % k`. -/
theorem mul_add_emod_eq (a b c k : ℤ) : (a * b + c) % k = (a * (b % k) + c % k) % k := by
  conv_lhs =>
    rw [add_emod (a * b) c k, mul_emod a b k, ← emod_emod b k, ← mul_emod a (b % k) k,
      emod_add_emod]

/-- Left-factor affine remainder reduction `(a * b + c) % k = ((a % k) * b + c % k) % k`. -/
theorem emod_mul_add_emod_eq (a b c k : ℤ) : (a * b + c) % k = ((a % k) * b + c % k) % k := by
  conv_lhs =>
    rw [add_emod (a * b) c k, mul_emod a b k, ← emod_emod a k, ← mul_emod (a % k) b k,
      emod_add_emod]

/-- Reducing `k - a % k` modulo `k` yields `(-a) % k`. -/
theorem sub_emod_emod_eq_neg_emod (k a : ℤ) : (k - a % k) % k = (-a) % k := by
  rw [sub_emod, emod_self, emod_emod, ← zero_emod k, ← sub_emod, zero_sub]

/-- For `0 < k` and `a : ℤ` with `a % k ≠ 0`, `(-a) % k = k - a % k`. -/
theorem neg_emod_eq_sub {k a : ℤ} (hk : 0 < k) (ha : a % k ≠ 0) : (-a) % k = k - a % k := by
  have h0 : 0 < a % k := lt_of_le_of_ne (emod_nonneg a hk.ne') ha.symm
  have hlt : a % k < k := emod_lt_of_pos a hk
  rw [← sub_emod_emod_eq_neg_emod]
  exact emod_eq_of_lt (by omega) (by omega)

/-- For `0 < k` and `a : ℤ`, `(-a) % k` equals `0` if `a % k = 0` and `k - a % k` otherwise. -/
theorem neg_emod_eq_ite {k : ℤ} (hk : 0 < k) (a : ℤ) :
    (-a) % k = if a % k = 0 then 0 else k - a % k := by
  split_ifs with ha
  · exact dvd_iff_emod_eq_zero.mp (dvd_neg.mpr (dvd_iff_emod_eq_zero.mpr ha))
  · exact neg_emod_eq_sub hk ha

/-- Iterated floor-remainder reduction when `0 < r`, `0 < k`, and `r ∣ k`. -/
theorem floor_remainder_iterated_of_dvd {r k : ℤ} (hr : 0 < r) (hk : 0 < k) (hdvd : r ∣ k)
    (a : ℤ) :
    (a - k * ⌊(a : ℚ) / (k : ℚ)⌋) -
        r * ⌊((a - k * ⌊(a : ℚ) / (k : ℚ)⌋ : ℤ) : ℚ) / (r : ℚ)⌋ =
      a - r * ⌊(a : ℚ) / (r : ℚ)⌋ := by
  rw [sub_mul_floor_ratCast_div_eq_emod hr, sub_mul_floor_ratCast_div_eq_emod hk,
    sub_mul_floor_ratCast_div_eq_emod hr, emod_emod_of_dvd a hdvd]

/-- Right cancellation in `Int.ModEq` for a factor `r` with `Int.gcd r k = 1`. -/
theorem ModEq.mul_right_cancel_iff_of_gcd_eq_one {k a b r : ℤ} (hr : Int.gcd r k = 1) :
    a * r ≡ b * r [ZMOD k] ↔ a ≡ b [ZMOD k] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_right r⟩
  rw [modEq_iff_dvd] at h ⊢; rw [← sub_mul] at h
  exact dvd_of_dvd_mul_left_of_gcd_one h (gcd_comm r k ▸ hr)

/-- Left cancellation in `Int.ModEq` for a factor `r` with `Int.gcd r k = 1`. -/
theorem ModEq.mul_left_cancel_iff_of_gcd_eq_one {k r a b : ℤ} (hr : Int.gcd r k = 1) :
    r * a ≡ r * b [ZMOD k] ↔ a ≡ b [ZMOD k] := by
  rw [mul_comm r a, mul_comm r b]; exact ModEq.mul_right_cancel_iff_of_gcd_eq_one hr

/-- Right cancellation in `Int.ModEq` under `IsCoprime r k`. -/
theorem ModEq.mul_right_cancel_iff_of_isCoprime {k a b r : ℤ} (hr : IsCoprime r k) :
    a * r ≡ b * r [ZMOD k] ↔ a ≡ b [ZMOD k] :=
  ModEq.mul_right_cancel_iff_of_gcd_eq_one (isCoprime_iff_gcd_eq_one.mp hr)

/-- Left cancellation in `Int.ModEq` under `IsCoprime r k`. -/
theorem ModEq.mul_left_cancel_iff_of_isCoprime {k r a b : ℤ} (hr : IsCoprime r k) :
    r * a ≡ r * b [ZMOD k] ↔ a ≡ b [ZMOD k] :=
  ModEq.mul_left_cancel_iff_of_gcd_eq_one (isCoprime_iff_gcd_eq_one.mp hr)

/-- Right remainder cancellation `(a * r) % k = (b * r) % k ↔ a % k = b % k` when
`Int.gcd r k = 1`. -/
theorem mul_emod_eq_mul_emod_iff_of_gcd_eq_one {k a b r : ℤ} (hr : Int.gcd r k = 1) :
    (a * r) % k = (b * r) % k ↔ a % k = b % k :=
  ModEq.mul_right_cancel_iff_of_gcd_eq_one hr

/-- Left remainder cancellation `(r * a) % k = (r * b) % k ↔ a % k = b % k` when
`Int.gcd r k = 1`. -/
theorem emod_mul_eq_mul_emod_iff_of_gcd_eq_one {k r a b : ℤ} (hr : Int.gcd r k = 1) :
    (r * a) % k = (r * b) % k ↔ a % k = b % k :=
  ModEq.mul_left_cancel_iff_of_gcd_eq_one hr

/-- Vanishing `(a * r) % k = 0 ↔ a % k = 0` when `Int.gcd r k = 1`. -/
theorem mul_emod_eq_zero_iff_of_gcd_eq_one {k a r : ℤ} (hr : Int.gcd r k = 1) :
    (a * r) % k = 0 ↔ a % k = 0 := by
  simpa using mul_emod_eq_mul_emod_iff_of_gcd_eq_one (k := k) (a := a) (b := 0) hr

/-- Vanishing `(r * a) % k = 0 ↔ a % k = 0` when `Int.gcd r k = 1`. -/
theorem emod_mul_eq_zero_iff_of_gcd_eq_one {k r a : ℤ} (hr : Int.gcd r k = 1) :
    (r * a) % k = 0 ↔ a % k = 0 := by
  rw [mul_comm, mul_emod_eq_zero_iff_of_gcd_eq_one hr]

/-- Vanishing `(a * r) % k = 0 ↔ a % k = 0` under `IsCoprime r k`. -/
theorem mul_emod_eq_zero_iff_of_isCoprime {k a r : ℤ} (hr : IsCoprime r k) :
    (a * r) % k = 0 ↔ a % k = 0 :=
  mul_emod_eq_zero_iff_of_gcd_eq_one (isCoprime_iff_gcd_eq_one.mp hr)

/-- Vanishing `(r * a) % k = 0 ↔ a % k = 0` under `IsCoprime r k`. -/
theorem emod_mul_eq_zero_iff_of_isCoprime {k r a : ℤ} (hr : IsCoprime r k) :
    (r * a) % k = 0 ↔ a % k = 0 :=
  emod_mul_eq_zero_iff_of_gcd_eq_one (isCoprime_iff_gcd_eq_one.mp hr)

/-- For `2 ≤ k` and `Int.gcd r k = 1`, `(a * r) % k = r % k ↔ a % k = 1`. -/
theorem mul_emod_eq_emod_iff_of_gcd_eq_one {k a r : ℤ} (hk : 2 ≤ k) (hr : Int.gcd r k = 1) :
    (a * r) % k = r % k ↔ a % k = 1 := by
  have h1 : (1 : ℤ) % k = 1 := emod_eq_of_lt (by omega) (by omega)
  calc (a * r) % k = r % k ↔ (a * r) % k = (1 * r) % k := by rw [one_mul]
    _ ↔ a % k = 1 := by rw [mul_emod_eq_mul_emod_iff_of_gcd_eq_one hr, h1]

/-- For `2 ≤ k` and `Int.gcd r k = 1`, `(r * a) % k = r % k ↔ a % k = 1`. -/
theorem emod_mul_eq_emod_iff_of_gcd_eq_one {k r a : ℤ} (hk : 2 ≤ k) (hr : Int.gcd r k = 1) :
    (r * a) % k = r % k ↔ a % k = 1 := by
  rw [mul_comm, mul_emod_eq_emod_iff_of_gcd_eq_one hk hr]

/-- For `2 ≤ k` and `IsCoprime r k`, `(a * r) % k = r % k ↔ a % k = 1`. -/
theorem mul_emod_eq_emod_iff_of_isCoprime {k a r : ℤ} (hk : 2 ≤ k) (hr : IsCoprime r k) :
    (a * r) % k = r % k ↔ a % k = 1 :=
  mul_emod_eq_emod_iff_of_gcd_eq_one hk (isCoprime_iff_gcd_eq_one.mp hr)

/-- For `2 ≤ k` and `IsCoprime r k`, `(r * a) % k = r % k ↔ a % k = 1`. -/
theorem emod_mul_eq_emod_iff_of_isCoprime {k r a : ℤ} (hk : 2 ≤ k) (hr : IsCoprime r k) :
    (r * a) % k = r % k ↔ a % k = 1 :=
  emod_mul_eq_emod_iff_of_gcd_eq_one hk (isCoprime_iff_gcd_eq_one.mp hr)

end FloorRemainder

section SolvabilityAndCoset

/-- Remainder equality `(a * x + b) % k = c % k` holds if and only if `k ∣ a * x + b - c`. -/
theorem linear_emod_eq_emod_iff_dvd (k a b c x : ℤ) :
    (a * x + b) % k = c % k ↔ k ∣ a * x + b - c := by
  change a * x + b ≡ c [ZMOD k] ↔ k ∣ a * x + b - c; rw [modEq_comm, modEq_iff_dvd]

/-- Equivalence of `(a * x + b) % k = c % k`, `a * x + b ≡ c [ZMOD k]`, and `k ∣ a * x + b - c`. -/
theorem linear_emod_eq_emod_tfae (k a b c x : ℤ) :
    [(a * x + b) % k = c % k, a * x + b ≡ c [ZMOD k], k ∣ a * x + b - c].TFAE := by
  tfae_have 1 ↔ 2 := Iff.rfl; tfae_have 1 ↔ 3 := linear_emod_eq_emod_iff_dvd k a b c x
  tfae_finish

/-- When `0 ≤ c` and `c < k`, `(a * x + b) % k = c` is equivalent to `(a * x + b) % k = c % k`. -/
theorem linear_emod_eq_iff_emod_eq_emod {k c : ℤ} (hc0 : 0 ≤ c) (hck : c < k) (a b x : ℤ) :
    (a * x + b) % k = c ↔ (a * x + b) % k = c % k := by
  rw [emod_eq_of_lt hc0 hck]

/-- When `0 ≤ c` and `c < k`, `(a * x + b) % k = c` holds if and only if `k ∣ a * x + b - c`. -/
theorem linear_emod_eq_iff_dvd {k c : ℤ} (hc0 : 0 ≤ c) (hck : c < k) (a b x : ℤ) :
    (a * x + b) % k = c ↔ k ∣ a * x + b - c := by
  rw [linear_emod_eq_iff_emod_eq_emod hc0 hck, linear_emod_eq_emod_iff_dvd]

/-- When `0 ≤ c` and `c < k`, `(a * x + b) % k = c` is equivalent to `(a * x + b) % k = c % k`,
`a * x + b ≡ c [ZMOD k]`, and `k ∣ a * x + b - c`. -/
theorem linear_emod_eq_tfae {k c : ℤ} (hc0 : 0 ≤ c) (hck : c < k) (a b x : ℤ) :
    [(a * x + b) % k = c, (a * x + b) % k = c % k,
      a * x + b ≡ c [ZMOD k], k ∣ a * x + b - c].TFAE := by
  tfae_have 1 ↔ 2 := linear_emod_eq_iff_emod_eq_emod hc0 hck a b x
  tfae_have 2 ↔ 3 := Iff.rfl; tfae_have 2 ↔ 4 := linear_emod_eq_emod_iff_dvd k a b c x
  tfae_finish

/-- Solvability of the integer affine congruence `(a * x + b) % k = c % k` over `ℤ`. -/
def IsLinearCongruenceSolvable (k a b c : ℤ) : Prop := ∃ x : ℤ, (a * x + b) % k = c % k

/-- Definitional equality unfolding `Int.IsLinearCongruenceSolvable`. -/
theorem isLinearCongruenceSolvable_def (k a b c : ℤ) :
    IsLinearCongruenceSolvable k a b c = ∃ x : ℤ, (a * x + b) % k = c % k := rfl

/-- Existential characterization of `Int.IsLinearCongruenceSolvable`. -/
@[simp, grind =]
theorem isLinearCongruenceSolvable_iff (k a b c : ℤ) :
    IsLinearCongruenceSolvable k a b c ↔ ∃ x : ℤ, (a * x + b) % k = c % k := Iff.rfl

/-- Explicit Bézout particular solution: if `a * u + k * v = Int.gcd a k` and
`(Int.gcd a k : ℤ) ∣ c - b`, then `x₀ = u * ((c - b) / Int.gcd a k)` solves
`(a * x₀ + b) % k = c % k`. -/
theorem linear_emod_mul_ediv_gcd {k a b c u v : ℤ}
    (hbez : a * u + k * v = (Int.gcd a k : ℤ)) (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    (a * (u * ((c - b) / (Int.gcd a k : ℤ))) + b) % k = c % k := by
  rw [linear_emod_eq_emod_iff_dvd]
  set g : ℤ := (Int.gcd a k : ℤ)
  set q : ℤ := (c - b) / g
  have hgq : g * q = c - b := Int.mul_ediv_cancel' hdvd
  refine ⟨-(v * q), ?_⟩
  calc a * (u * q) + b - c = a * (u * q) - (c - b) := by ring
    _ = (a * u - g) * q := by rw [← hgq]; ring
    _ = k * -(v * q) := by rw [← hbez]; ring

/-- Explicit Bézout particular solution via `Int.gcdA` when `(Int.gcd a k : ℤ) ∣ c - b`. -/
theorem linear_emod_gcdA_mul_ediv_gcd {k a b c : ℤ} (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    (a * (Int.gcdA a k * ((c - b) / (Int.gcd a k : ℤ))) + b) % k = c % k :=
  linear_emod_mul_ediv_gcd (gcd_eq_gcd_ab a k).symm hdvd

/-- `(a * x + b) % k = c % k` admits an integer solution iff `(Int.gcd a k : ℤ) ∣ c - b`. -/
theorem exists_linear_emod_eq_emod_iff_gcd_dvd (k a b c : ℤ) :
    (∃ x : ℤ, (a * x + b) % k = c % k) ↔ (Int.gcd a k : ℤ) ∣ c - b := by
  refine ⟨?_, fun hdvd ↦ ⟨Int.gcdA a k * ((c - b) / (Int.gcd a k : ℤ)),
    linear_emod_gcdA_mul_ediv_gcd hdvd⟩⟩
  rintro ⟨x, hx⟩
  rcases (linear_emod_eq_emod_iff_dvd k a b c x).mp hx with ⟨y, hy⟩
  have hcb : c - b = a * x - k * y := by omega
  exact hcb ▸ dvd_sub (dvd_mul_of_dvd_left (gcd_dvd_left a k))
    (dvd_mul_of_dvd_left (gcd_dvd_right a k))

/-- Solvability criterion for `Int.IsLinearCongruenceSolvable` via greatest common divisors. -/
theorem isLinearCongruenceSolvable_iff_gcd_dvd (k a b c : ℤ) :
    IsLinearCongruenceSolvable k a b c ↔ (Int.gcd a k : ℤ) ∣ c - b :=
  exists_linear_emod_eq_emod_iff_gcd_dvd k a b c

/-- When `0 ≤ c` and `c < k`, `(a * x + b) % k = c` has a solution iff
`(Int.gcd a k : ℤ) ∣ c - b`. -/
theorem exists_linear_emod_eq_iff_gcd_dvd {k c : ℤ} (hc0 : 0 ≤ c) (hck : c < k) (a b : ℤ) :
    (∃ x : ℤ, (a * x + b) % k = c) ↔ (Int.gcd a k : ℤ) ∣ c - b := by
  simp_rw [linear_emod_eq_iff_emod_eq_emod hc0 hck a b]
  exact exists_linear_emod_eq_emod_iff_gcd_dvd k a b c

/-- Computable decidability of `Int.IsLinearCongruenceSolvable` via `(Int.gcd a k : ℤ) ∣ c - b`. -/
instance instDecidableIsLinearCongruenceSolvable (k a b c : ℤ) :
    Decidable (IsLinearCongruenceSolvable k a b c) :=
  decidable_of_iff ((Int.gcd a k : ℤ) ∣ c - b) (isLinearCongruenceSolvable_iff_gcd_dvd k a b c).symm

/-- Congruence invariance of `Int.IsLinearCongruenceSolvable` modulo `k`. -/
theorem ModEq.isLinearCongruenceSolvable_iff {k a₁ a₂ b₁ b₂ c₁ c₂ : ℤ}
    (ha : a₁ ≡ a₂ [ZMOD k]) (hb : b₁ ≡ b₂ [ZMOD k]) (hc : c₁ ≡ c₂ [ZMOD k]) :
    IsLinearCongruenceSolvable k a₁ b₁ c₁ ↔ IsLinearCongruenceSolvable k a₂ b₂ c₂ := by
  simp only [Int.isLinearCongruenceSolvable_iff]
  exact exists_congr fun x ↦ by rw [((ha.mul_right x).add hb).eq, hc.eq]

/-- Reducing `a, b, c` modulo `k` preserves `Int.IsLinearCongruenceSolvable`. -/
theorem isLinearCongruenceSolvable_emod (k a b c : ℤ) :
    IsLinearCongruenceSolvable k (a % k) (b % k) (c % k) ↔ IsLinearCongruenceSolvable k a b c :=
  ModEq.isLinearCongruenceSolvable_iff (mod_modEq a k) (mod_modEq b k) (mod_modEq c k)

/-- Affine-to-homogeneous shift equivalence for `Int.IsLinearCongruenceSolvable`. -/
theorem isLinearCongruenceSolvable_iff_zero_sub (k a b c : ℤ) :
    IsLinearCongruenceSolvable k a b c ↔ IsLinearCongruenceSolvable k a 0 (c - b) := by
  rw [isLinearCongruenceSolvable_iff_gcd_dvd, isLinearCongruenceSolvable_iff_gcd_dvd, sub_zero]

/-- Concrete positive solvability witness: `(5 * x + 3) % 13 = 7 % 13` is solvable. -/
theorem isLinearCongruenceSolvable_thirteen_five_three_seven :
    IsLinearCongruenceSolvable 13 5 3 7 := ⟨6, by norm_num⟩

/-- Concrete negative solvability witness: `(2 * x + 1) % 4 = 2 % 4` is unsolvable. -/
theorem not_isLinearCongruenceSolvable_four_two_one_two :
    ¬ IsLinearCongruenceSolvable 4 2 1 2 := by
  rw [isLinearCongruenceSolvable_iff_gcd_dvd]; decide

/-- Non-vacuity witness for `Int.IsLinearCongruenceSolvable` on a nontrivial modulus `2 ≤ k`. -/
theorem exists_isLinearCongruenceSolvable :
    ∃ k a b c : ℤ, 2 ≤ k ∧ a % k ≠ 0 ∧ b % k ≠ c % k ∧ IsLinearCongruenceSolvable k a b c :=
  ⟨13, 5, 3, 7, by norm_num, by norm_num, by norm_num,
    isLinearCongruenceSolvable_thirteen_five_three_seven⟩

/-- Non-tautology witness for `Int.IsLinearCongruenceSolvable` on a nontrivial modulus `2 ≤ k`. -/
theorem exists_not_isLinearCongruenceSolvable :
    ∃ k a b c : ℤ, 2 ≤ k ∧ a % k ≠ 0 ∧ ¬ IsLinearCongruenceSolvable k a b c :=
  ⟨4, 2, 1, 2, by norm_num, by norm_num, not_isLinearCongruenceSolvable_four_two_one_two⟩

/-- For `0 < k` and `a : ℤ`, the reduced step `k / Int.gcd a k` is strictly positive. -/
theorem ediv_gcd_pos_of_pos {k : ℤ} (hk : 0 < k) (a : ℤ) : 0 < k / (Int.gcd a k : ℤ) := by
  have hg_pos : (0 : ℤ) < Int.gcd a k := Nat.cast_pos.mpr (gcd_pos_of_ne_zero_right a hk.ne')
  have hmul : (Int.gcd a k : ℤ) * (k / (Int.gcd a k : ℤ)) = k :=
    Int.mul_ediv_cancel' (gcd_dvd_right a k)
  by_contra hle; push Not at hle
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hg_pos.le hle; omega

/-- Shifting `x₀` by any integer multiple of `k / Int.gcd a k` preserves `(a * x + b) % k`. -/
theorem linear_emod_add_mul_ediv_gcd (k a b x₀ t : ℤ) :
    (a * (x₀ + t * (k / (Int.gcd a k : ℤ))) + b) % k = (a * x₀ + b) % k := by
  rw [linear_emod_eq_emod_iff_dvd]
  set g : ℤ := (Int.gcd a k : ℤ)
  have ha_eq : (a / g) * g = a := Int.ediv_mul_cancel (gcd_dvd_left a k)
  have hk_eq : (k / g) * g = k := Int.ediv_mul_cancel (gcd_dvd_right a k)
  refine ⟨t * (a / g), ?_⟩
  calc a * (x₀ + t * (k / g)) + b - (a * x₀ + b) = a * (t * (k / g)) := by ring
    _ = ((a / g) * g) * (t * (k / g)) := by rw [ha_eq]
    _ = ((k / g) * g) * (t * (a / g)) := by ring
    _ = k * (t * (a / g)) := by rw [hk_eq]

/-- Pointwise integer coset characterization for `k ≠ 0` and any particular solution `x₀`. -/
theorem linear_emod_eq_emod_iff_exists_add_mul_ediv_gcd {k a b c x₀ : ℤ} (hk : k ≠ 0)
    (hx₀ : (a * x₀ + b) % k = c % k) (x : ℤ) :
    (a * x + b) % k = c % k ↔ ∃ t : ℤ, x = x₀ + t * (k / (Int.gcd a k : ℤ)) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hdiff : k ∣ a * x + b - (a * x₀ + b) :=
      (linear_emod_eq_emod_iff_dvd k a b (a * x₀ + b) x).mp (hx.trans hx₀.symm)
    rw [show a * x + b - (a * x₀ + b) = a * (x - x₀) by ring] at hdiff
    have hg_pos : 0 < Int.gcd a k := gcd_pos_of_ne_zero_right a hk
    have hcop : Int.gcd (a / (Int.gcd a k : ℤ)) (k / (Int.gcd a k : ℤ)) = 1 :=
      gcd_div_gcd_div_gcd hg_pos
    set g : ℤ := (Int.gcd a k : ℤ)
    have hg_ne : g ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdvd_scaled : g * (k / g) ∣ g * ((a / g) * (x - x₀)) := by
      rwa [Int.mul_ediv_cancel' (gcd_dvd_right a k),
        ← mul_assoc, Int.mul_ediv_cancel' (gcd_dvd_left a k)]
    have hdvd_red : k / g ∣ (a / g) * (x - x₀) :=
      (Int.mul_dvd_mul_iff_left hg_ne).mp hdvd_scaled
    rcases dvd_of_dvd_mul_right_of_gcd_one hdvd_red (gcd_comm _ _ ▸ hcop) with ⟨t, ht⟩
    exact ⟨t, by linarith [mul_comm (k / g) t]⟩
  · rintro ⟨t, rfl⟩; rw [linear_emod_add_mul_ediv_gcd, hx₀]

/-- Full integer solution coset for `k ≠ 0` and any particular solution `x₀`. -/
theorem setOf_linear_emod_eq_emod_eq {k a b c x₀ : ℤ} (hk : k ≠ 0)
    (hx₀ : (a * x₀ + b) % k = c % k) :
    {x : ℤ | (a * x + b) % k = c % k} =
      {x : ℤ | ∃ t : ℤ, x = x₀ + t * (k / (Int.gcd a k : ℤ))} := by
  ext x; exact linear_emod_eq_emod_iff_exists_add_mul_ediv_gcd hk hx₀ x

/-- Specialized full integer solution coset when `0 ≤ c` and `c < k`. -/
theorem setOf_linear_emod_eq_eq {k a b c x₀ : ℤ} (hc0 : 0 ≤ c) (hck : c < k)
    (hx₀ : (a * x₀ + b) % k = c) :
    {x : ℤ | (a * x + b) % k = c} =
      {x : ℤ | ∃ t : ℤ, x = x₀ + t * (k / (Int.gcd a k : ℤ))} := by
  have hk : k ≠ 0 := (lt_of_le_of_lt hc0 hck).ne'
  have hx₀' := (linear_emod_eq_iff_emod_eq_emod hc0 hck a b x₀).mp hx₀
  ext x; simp only [Set.mem_ofPred_eq, linear_emod_eq_iff_emod_eq_emod hc0 hck]
  exact linear_emod_eq_emod_iff_exists_add_mul_ediv_gcd hk hx₀' x

end SolvabilityAndCoset

section CanonicalSolutionsAndMinimalSolution

/-- The finite set of canonical integer solutions `x ∈ [0, k) ∩ ℤ` to `(a * x + b) % k = c % k`. -/
def linearCongruenceSolutions (k a b c : ℤ) : Finset ℤ :=
  (Finset.Ico 0 k).filter fun x ↦ (a * x + b) % k = c % k

/-- Definitional equality unfolding `Int.linearCongruenceSolutions`. -/
theorem linearCongruenceSolutions_def (k a b c : ℤ) :
    linearCongruenceSolutions k a b c =
      (Finset.Ico 0 k).filter fun x ↦ (a * x + b) % k = c % k := rfl

/-- Membership in `Int.linearCongruenceSolutions` via interval bounds and remainder equality. -/
@[simp, grind =]
theorem mem_linearCongruenceSolutions {k a b c x : ℤ} :
    x ∈ linearCongruenceSolutions k a b c ↔ 0 ≤ x ∧ x < k ∧ (a * x + b) % k = c % k := by
  rw [linearCongruenceSolutions_def, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Characterization of `Int.linearCongruenceSolutions` using `Finset.Icc 0 (k - 1)`. -/
theorem mem_linearCongruenceSolutions_iff_mem_Icc {k a b c x : ℤ} :
    x ∈ linearCongruenceSolutions k a b c ↔
      x ∈ Finset.Icc 0 (k - 1) ∧ (a * x + b) % k = c % k := by
  rw [← Ico_eq_Icc_sub_one, Finset.mem_Ico, mem_linearCongruenceSolutions, and_assoc]

/-- Equivalence of `Int.linearCongruenceSolutions` with filtering over `Finset.Icc 0 (k - 1)`. -/
theorem linearCongruenceSolutions_eq_filter_Icc (k a b c : ℤ) :
    linearCongruenceSolutions k a b c =
      (Finset.Icc 0 (k - 1)).filter fun x ↦ (a * x + b) % k = c % k := by
  rw [linearCongruenceSolutions_def, Ico_eq_Icc_sub_one]

/-- Membership in `Int.linearCongruenceSolutions` when `0 ≤ c` and `c < k`. -/
theorem mem_linearCongruenceSolutions_of_bounds {k c : ℤ} (hc0 : 0 ≤ c) (hck : c < k)
    (a b x : ℤ) :
    x ∈ linearCongruenceSolutions k a b c ↔ 0 ≤ x ∧ x < k ∧ (a * x + b) % k = c := by
  rw [mem_linearCongruenceSolutions, emod_eq_of_lt hc0 hck]

/-- The canonical minimal nonnegative solution `x_min ∈ [0, k) ∩ ℤ` to `(a * x + b) % k = c % k`,
defaulting to `0` when no solution exists in `[0, k)`. -/
def minLinearCongruenceSol (k a b c : ℤ) : ℤ :=
  if h : (linearCongruenceSolutions k a b c).Nonempty then
    (linearCongruenceSolutions k a b c).min' h
  else 0

/-- Definitional equality unfolding `Int.minLinearCongruenceSol`. -/
theorem minLinearCongruenceSol_def (k a b c : ℤ) :
    minLinearCongruenceSol k a b c =
      if h : (linearCongruenceSolutions k a b c).Nonempty then
        (linearCongruenceSolutions k a b c).min' h
      else 0 := rfl

/-- When `Int.linearCongruenceSolutions k a b c` is nonempty, `Int.minLinearCongruenceSol` equals
`Finset.min'`. -/
theorem minLinearCongruenceSol_eq_min' {k a b c : ℤ}
    (hne : (linearCongruenceSolutions k a b c).Nonempty) :
    minLinearCongruenceSol k a b c = (linearCongruenceSolutions k a b c).min' hne := by
  rw [minLinearCongruenceSol_def]; split_ifs; rfl

/-- When `Int.linearCongruenceSolutions k a b c` is empty, `Int.minLinearCongruenceSol` equals
`0`. -/
@[simp, grind =]
theorem minLinearCongruenceSol_eq_zero_of_not_nonempty {k a b c : ℤ}
    (h : ¬ (linearCongruenceSolutions k a b c).Nonempty) :
    minLinearCongruenceSol k a b c = 0 := by
  rw [minLinearCongruenceSol_def]; split_ifs; rfl

/-- Congruence invariance of `Int.linearCongruenceSolutions` modulo `k`. -/
theorem ModEq.linearCongruenceSolutions_eq {k a₁ a₂ b₁ b₂ c₁ c₂ : ℤ}
    (ha : a₁ ≡ a₂ [ZMOD k]) (hb : b₁ ≡ b₂ [ZMOD k]) (hc : c₁ ≡ c₂ [ZMOD k]) :
    linearCongruenceSolutions k a₁ b₁ c₁ = linearCongruenceSolutions k a₂ b₂ c₂ := by
  ext x; simp only [mem_linearCongruenceSolutions]
  rw [((ha.mul_right x).add hb).eq, hc.eq]

/-- Reducing `a, b, c` modulo `k` preserves `Int.linearCongruenceSolutions`. -/
@[simp, grind =]
theorem linearCongruenceSolutions_emod (k a b c : ℤ) :
    linearCongruenceSolutions k (a % k) (b % k) (c % k) = linearCongruenceSolutions k a b c :=
  ModEq.linearCongruenceSolutions_eq (mod_modEq a k) (mod_modEq b k) (mod_modEq c k)

/-- Affine-to-homogeneous shift identity for `Int.linearCongruenceSolutions`. -/
theorem linearCongruenceSolutions_eq_zero_sub (k a b c : ℤ) :
    linearCongruenceSolutions k a b c = linearCongruenceSolutions k a 0 (c - b) := by
  ext x; simp only [mem_linearCongruenceSolutions, linear_emod_eq_emod_iff_dvd]
  rw [show a * x + b - c = a * x + 0 - (c - b) by ring]

/-- Congruence invariance of `Int.minLinearCongruenceSol` modulo `k`. -/
theorem ModEq.minLinearCongruenceSol_eq {k a₁ a₂ b₁ b₂ c₁ c₂ : ℤ}
    (ha : a₁ ≡ a₂ [ZMOD k]) (hb : b₁ ≡ b₂ [ZMOD k]) (hc : c₁ ≡ c₂ [ZMOD k]) :
    minLinearCongruenceSol k a₁ b₁ c₁ = minLinearCongruenceSol k a₂ b₂ c₂ := by
  rw [minLinearCongruenceSol_def, minLinearCongruenceSol_def, ha.linearCongruenceSolutions_eq hb hc]

/-- Reducing `a, b, c` modulo `k` preserves `Int.minLinearCongruenceSol`. -/
@[simp, grind =]
theorem minLinearCongruenceSol_emod (k a b c : ℤ) :
    minLinearCongruenceSol k (a % k) (b % k) (c % k) = minLinearCongruenceSol k a b c :=
  ModEq.minLinearCongruenceSol_eq (mod_modEq a k) (mod_modEq b k) (mod_modEq c k)

/-- Affine-to-homogeneous shift identity for `Int.minLinearCongruenceSol`. -/
theorem minLinearCongruenceSol_eq_zero_sub (k a b c : ℤ) :
    minLinearCongruenceSol k a b c = minLinearCongruenceSol k a 0 (c - b) := by
  rw [minLinearCongruenceSol_def, minLinearCongruenceSol_def, linearCongruenceSolutions_eq_zero_sub]

/-- For `0 < k`, reducing an integer solution `x` modulo `k` lands in
`Int.linearCongruenceSolutions`. -/
theorem emod_mem_linearCongruenceSolutions {k a b c x : ℤ} (hk : 0 < k)
    (hx : (a * x + b) % k = c % k) :
    x % k ∈ linearCongruenceSolutions k a b c := by
  rw [mem_linearCongruenceSolutions]
  refine ⟨emod_nonneg x hk.ne', emod_lt_of_pos x hk, ?_⟩
  rw [mul_add_emod_eq, emod_emod, ← mul_add_emod_eq, hx]

/-- For `0 < k`, `Int.linearCongruenceSolutions` is nonempty iff
`Int.IsLinearCongruenceSolvable` holds. -/
theorem linearCongruenceSolutions_nonempty_iff {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    (linearCongruenceSolutions k a b c).Nonempty ↔ IsLinearCongruenceSolvable k a b c :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, (mem_linearCongruenceSolutions.mp hx).2.2⟩,
   fun ⟨x, hx⟩ ↦ ⟨x % k, emod_mem_linearCongruenceSolutions hk hx⟩⟩

/-- For `0 < k`, `Int.linearCongruenceSolutions` is nonempty iff `(Int.gcd a k : ℤ) ∣ c - b`. -/
theorem linearCongruenceSolutions_nonempty_iff_gcd_dvd {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    (linearCongruenceSolutions k a b c).Nonempty ↔ (Int.gcd a k : ℤ) ∣ c - b :=
  (linearCongruenceSolutions_nonempty_iff hk a b c).trans
    (isLinearCongruenceSolvable_iff_gcd_dvd k a b c)

/-- Three-way equivalence of nonemptiness of `Int.linearCongruenceSolutions`, solvability, and
`(Int.gcd a k : ℤ) ∣ c - b` when `0 < k`. -/
theorem linearCongruenceSolutions_nonempty_tfae {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    [(linearCongruenceSolutions k a b c).Nonempty,
      IsLinearCongruenceSolvable k a b c, (Int.gcd a k : ℤ) ∣ c - b].TFAE := by
  tfae_have 1 ↔ 2 := linearCongruenceSolutions_nonempty_iff hk a b c
  tfae_have 2 ↔ 3 := isLinearCongruenceSolvable_iff_gcd_dvd k a b c
  tfae_finish

/-- Under `0 < k` and `(Int.gcd a k : ℤ) ∣ c - b`, `Int.linearCongruenceSolutions` is nonempty. -/
theorem linearCongruenceSolutions_nonempty_of_gcd_dvd {k a b c : ℤ} (hk : 0 < k)
    (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    (linearCongruenceSolutions k a b c).Nonempty :=
  (linearCongruenceSolutions_nonempty_iff_gcd_dvd hk a b c).mpr hdvd

/-- When `¬ ((Int.gcd a k : ℤ) ∣ c - b)`, `Int.linearCongruenceSolutions` is empty. -/
theorem linearCongruenceSolutions_eq_empty_of_not_gcd_dvd {k a b c : ℤ}
    (hndvd : ¬ ((Int.gcd a k : ℤ) ∣ c - b)) :
    linearCongruenceSolutions k a b c = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hndvd ((exists_linear_emod_eq_emod_iff_gcd_dvd k a b c).mp
      ⟨x, (mem_linearCongruenceSolutions.mp hx).2.2⟩)

/-- Unconditional nonnegativity `0 ≤ Int.minLinearCongruenceSol k a b c`. -/
@[simp]
theorem minLinearCongruenceSol_nonneg (k a b c : ℤ) : 0 ≤ minLinearCongruenceSol k a b c := by
  by_cases hne : (linearCongruenceSolutions k a b c).Nonempty
  · rw [minLinearCongruenceSol_eq_min' hne]
    exact (mem_linearCongruenceSolutions.mp (Finset.min'_mem _ hne)).1
  · rw [minLinearCongruenceSol_eq_zero_of_not_nonempty hne]

/-- Minimality in `Int.linearCongruenceSolutions`: `Int.minLinearCongruenceSol k a b c ≤ x`. -/
theorem minLinearCongruenceSol_le {k a b c x : ℤ} (hx : x ∈ linearCongruenceSolutions k a b c) :
    minLinearCongruenceSol k a b c ≤ x := by
  rw [minLinearCongruenceSol_eq_min' ⟨x, hx⟩]; exact Finset.min'_le _ x hx

/-- Sharp step upper bound: for `0 < k`, `Int.minLinearCongruenceSol k a b c < k / Int.gcd a k`. -/
theorem minLinearCongruenceSol_lt_ediv_gcd {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    minLinearCongruenceSol k a b c < k / (Int.gcd a k : ℤ) := by
  set d : ℤ := k / (Int.gcd a k : ℤ)
  have hd_pos : 0 < d := ediv_gcd_pos_of_pos hk a
  by_cases hne : (linearCongruenceSolutions k a b c).Nonempty
  · set x₀ := minLinearCongruenceSol k a b c
    have hx₀_mem : minLinearCongruenceSol k a b c ∈ linearCongruenceSolutions k a b c := by
      rw [minLinearCongruenceSol_eq_min' hne]; exact Finset.min'_mem _ hne
    have hx₀_sol : (a * x₀ + b) % k = c % k := (mem_linearCongruenceSolutions.mp hx₀_mem).2.2
    have hy_mem : x₀ % d ∈ linearCongruenceSolutions k a b c := by
      rw [mem_linearCongruenceSolutions]
      refine ⟨emod_nonneg x₀ hd_pos.ne',
        (emod_lt_of_pos x₀ hd_pos).trans_le (ediv_le_self _ hk.le), ?_⟩
      have hdecomp : x₀ % d = x₀ + -(x₀ / d) * d := by linarith [emod_add_mul_ediv x₀ d]
      rw [hdecomp, linear_emod_add_mul_ediv_gcd, hx₀_sol]
    exact (minLinearCongruenceSol_le hy_mem).trans_lt (emod_lt_of_pos x₀ hd_pos)
  · exact minLinearCongruenceSol_eq_zero_of_not_nonempty hne ▸ hd_pos

/-- For `0 < k`, `Int.minLinearCongruenceSol k a b c < k`. -/
theorem minLinearCongruenceSol_lt {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    minLinearCongruenceSol k a b c < k :=
  (minLinearCongruenceSol_lt_ediv_gcd hk a b c).trans_le (ediv_le_self (Int.gcd a k : ℤ) hk.le)

/-- Under `0 < k` and `(Int.gcd a k : ℤ) ∣ c - b`, `Int.minLinearCongruenceSol` belongs to
`Int.linearCongruenceSolutions`. -/
theorem minLinearCongruenceSol_mem {k a b c : ℤ} (hk : 0 < k)
    (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    minLinearCongruenceSol k a b c ∈ linearCongruenceSolutions k a b c := by
  have hne := linearCongruenceSolutions_nonempty_of_gcd_dvd hk hdvd
  rw [minLinearCongruenceSol_eq_min' hne]; exact Finset.min'_mem _ hne

/-- Under `0 < k` and `(Int.gcd a k : ℤ) ∣ c - b`, `Int.minLinearCongruenceSol` satisfies
`(a * x_min + b) % k = c % k`. -/
theorem linear_emod_minLinearCongruenceSol {k a b c : ℤ} (hk : 0 < k)
    (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    (a * minLinearCongruenceSol k a b c + b) % k = c % k :=
  (mem_linearCongruenceSolutions.mp (minLinearCongruenceSol_mem hk hdvd)).2.2

/-- Under `0 ≤ c`, `c < k`, and `(Int.gcd a k : ℤ) ∣ c - b`, `Int.minLinearCongruenceSol`
satisfies `(a * x_min + b) % k = c`. -/
theorem linear_emod_minLinearCongruenceSol_eq {k a b c : ℤ} (hc0 : 0 ≤ c) (hck : c < k)
    (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    (a * minLinearCongruenceSol k a b c + b) % k = c := by
  rw [linear_emod_minLinearCongruenceSol (lt_of_le_of_lt hc0 hck) hdvd, emod_eq_of_lt hc0 hck]

/-- Minimality among all nonnegative integer solutions when `0 < k`. -/
theorem minLinearCongruenceSol_le_of_nonneg {k a b c x : ℤ} (hk : 0 < k) (hx0 : 0 ≤ x)
    (hx : (a * x + b) % k = c % k) :
    minLinearCongruenceSol k a b c ≤ x := by
  by_cases hxk : x < k
  · exact minLinearCongruenceSol_le (mem_linearCongruenceSolutions.mpr ⟨hx0, hxk, hx⟩)
  · exact (minLinearCongruenceSol_lt hk a b c).le.trans (not_lt.mp hxk)

/-- For `0 < k` and any integer solution `x₀`, `Int.minLinearCongruenceSol` equals
`x₀ % (k / Int.gcd a k)`. -/
theorem minLinearCongruenceSol_eq_emod_ediv_gcd {k a b c x₀ : ℤ} (hk : 0 < k)
    (hx₀ : (a * x₀ + b) % k = c % k) :
    minLinearCongruenceSol k a b c = x₀ % (k / (Int.gcd a k : ℤ)) := by
  have hdvd := (exists_linear_emod_eq_emod_iff_gcd_dvd k a b c).mp ⟨x₀, hx₀⟩
  obtain ⟨t, ht⟩ := (linear_emod_eq_emod_iff_exists_add_mul_ediv_gcd hk.ne' hx₀
    (minLinearCongruenceSol k a b c)).mp (linear_emod_minLinearCongruenceSol hk hdvd)
  calc
    minLinearCongruenceSol k a b c =
        minLinearCongruenceSol k a b c % (k / (Int.gcd a k : ℤ)) :=
      (emod_eq_of_lt (minLinearCongruenceSol_nonneg k a b c)
        (minLinearCongruenceSol_lt_ediv_gcd hk a b c)).symm
    _ = (x₀ + (k / (Int.gcd a k : ℤ)) * t) % (k / (Int.gcd a k : ℤ)) := by rw [ht, mul_comm t]
    _ = x₀ % (k / (Int.gcd a k : ℤ)) := add_mul_emod_self_left x₀ _ t

/-- Explicit closed formula for `Int.minLinearCongruenceSol` via Bézout coefficients `u, v`. -/
theorem minLinearCongruenceSol_eq_mul_emod {k a b c u v : ℤ} (hk : 0 < k)
    (hbez : a * u + k * v = (Int.gcd a k : ℤ)) (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    minLinearCongruenceSol k a b c =
      (u * ((c - b) / (Int.gcd a k : ℤ))) % (k / (Int.gcd a k : ℤ)) :=
  minLinearCongruenceSol_eq_emod_ediv_gcd hk (linear_emod_mul_ediv_gcd hbez hdvd)

/-- Explicit closed formula for `Int.minLinearCongruenceSol` via `Int.gcdA`. -/
theorem minLinearCongruenceSol_eq_gcdA_mul_emod {k a b c : ℤ} (hk : 0 < k)
    (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    minLinearCongruenceSol k a b c =
      (Int.gcdA a k * ((c - b) / (Int.gcd a k : ℤ))) % (k / (Int.gcd a k : ℤ)) :=
  minLinearCongruenceSol_eq_mul_emod hk (gcd_eq_gcd_ab a k).symm hdvd

/-- Arithmetic progression decomposition of `Int.linearCongruenceSolutions` under `0 < k` and
`(Int.gcd a k : ℤ) ∣ c - b`. -/
theorem linearCongruenceSolutions_eq_image_range {k a b c : ℤ} (hk : 0 < k)
    (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    linearCongruenceSolutions k a b c =
      (Finset.range (Int.gcd a k)).image
        fun j : ℕ ↦ minLinearCongruenceSol k a b c + (j : ℤ) * (k / (Int.gcd a k : ℤ)) := by
  set g : ℕ := Int.gcd a k
  set d : ℤ := k / (g : ℤ)
  set x₀ : ℤ := minLinearCongruenceSol k a b c
  have hd_pos : 0 < d := ediv_gcd_pos_of_pos hk a
  have hgd : (g : ℤ) * d = k := Int.mul_ediv_cancel' (gcd_dvd_right a k)
  have hx₀_nonneg : 0 ≤ x₀ := minLinearCongruenceSol_nonneg k a b c
  have hx₀_lt_d : x₀ < d := minLinearCongruenceSol_lt_ediv_gcd hk a b c
  have hx₀_sol : (a * x₀ + b) % k = c % k := linear_emod_minLinearCongruenceSol hk hdvd
  ext x; simp only [mem_linearCongruenceSolutions, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hx0, hxk, hxsol⟩
    obtain ⟨t, rfl⟩ := (linear_emod_eq_emod_iff_exists_add_mul_ediv_gcd hk.ne' hx₀_sol x).mp hxsol
    have ht_nonneg : 0 ≤ t := by
      by_contra hlt; push Not at hlt
      linarith [mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) hd_pos.le]
    have ht_lt_g : t < (g : ℤ) := by
      by_contra hge; push Not at hge
      linarith [mul_le_mul_of_nonneg_right hge hd_pos.le]
    exact ⟨t.toNat, (Int.toNat_lt ht_nonneg).mpr ht_lt_g, by rw [Int.toNat_of_nonneg ht_nonneg]⟩
  · rintro ⟨j, hj, rfl⟩
    have hj_nonneg : 0 ≤ (j : ℤ) * d := mul_nonneg (Nat.cast_nonneg j) hd_pos.le
    have hmul_le : ((j : ℤ) + 1) * d ≤ (g : ℤ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj) hd_pos.le
    refine ⟨by linarith, by linarith [add_mul (j : ℤ) 1 d, one_mul d], ?_⟩
    rw [linear_emod_add_mul_ediv_gcd, hx₀_sol]

/-- Exact cardinality of `Int.linearCongruenceSolutions` under `0 < k` and
`(Int.gcd a k : ℤ) ∣ c - b`. -/
theorem card_linearCongruenceSolutions {k a b c : ℤ} (hk : 0 < k)
    (hdvd : (Int.gcd a k : ℤ) ∣ c - b) :
    (linearCongruenceSolutions k a b c).card = Int.gcd a k := by
  have hd_pos : 0 < k / (Int.gcd a k : ℤ) := ediv_gcd_pos_of_pos hk a
  rw [linearCongruenceSolutions_eq_image_range hk hdvd, Finset.card_image_of_injective,
    Finset.card_range]
  intro j₁ j₂ h
  exact Nat.cast_inj.mp (mul_right_cancel₀ hd_pos.ne' (add_left_cancel h))

/-- Complete cardinality formula for `Int.linearCongruenceSolutions` when `0 < k`. -/
theorem card_linearCongruenceSolutions_eq_ite {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    (linearCongruenceSolutions k a b c).card =
      if (Int.gcd a k : ℤ) ∣ c - b then Int.gcd a k else 0 := by
  split_ifs with hdvd
  · exact card_linearCongruenceSolutions hk hdvd
  · rw [linearCongruenceSolutions_eq_empty_of_not_gcd_dvd hdvd, Finset.card_empty]

end CanonicalSolutionsAndMinimalSolution

section CoprimeUniquenessAndSymmetry

/-- When `Int.gcd a k = 1`, every affine congruence `(a * x + b) % k = c % k` is solvable. -/
theorem isLinearCongruenceSolvable_of_gcd_eq_one {k a : ℤ} (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    IsLinearCongruenceSolvable k a b c := by
  rw [isLinearCongruenceSolvable_iff_gcd_dvd, hgcd, Nat.cast_one]; exact one_dvd (c - b)

/-- When `IsCoprime a k` holds, every affine congruence `(a * x + b) % k = c % k` is solvable. -/
theorem isLinearCongruenceSolvable_of_isCoprime {k a : ℤ} (hcop : IsCoprime a k) (b c : ℤ) :
    IsLinearCongruenceSolvable k a b c :=
  isLinearCongruenceSolvable_of_gcd_eq_one (isCoprime_iff_gcd_eq_one.mp hcop) b c

/-- When `0 < k` and `Int.gcd a k = 1`, `Int.linearCongruenceSolutions k a b c` is nonempty. -/
theorem linearCongruenceSolutions_nonempty_of_gcd_eq_one {k a : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    (linearCongruenceSolutions k a b c).Nonempty :=
  (linearCongruenceSolutions_nonempty_iff hk a b c).mpr
    (isLinearCongruenceSolvable_of_gcd_eq_one hgcd b c)

/-- When `0 < k` and `Int.gcd a k = 1`, `Int.minLinearCongruenceSol` belongs to
`Int.linearCongruenceSolutions`. -/
theorem minLinearCongruenceSol_mem_of_gcd_eq_one {k a : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    minLinearCongruenceSol k a b c ∈ linearCongruenceSolutions k a b c :=
  minLinearCongruenceSol_mem hk ((isLinearCongruenceSolvable_iff_gcd_dvd k a b c).mp
    (isLinearCongruenceSolvable_of_gcd_eq_one hgcd b c))

/-- When `0 < k` and `Int.gcd a k = 1`, `Int.minLinearCongruenceSol` solves
`(a * x_min + b) % k = c % k`. -/
theorem linear_emod_minLinearCongruenceSol_of_gcd_eq_one {k a : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    (a * minLinearCongruenceSol k a b c + b) % k = c % k :=
  linear_emod_minLinearCongruenceSol hk ((isLinearCongruenceSolvable_iff_gcd_dvd k a b c).mp
    (isLinearCongruenceSolvable_of_gcd_eq_one hgcd b c))

/-- When `0 ≤ c`, `c < k`, and `Int.gcd a k = 1`, `Int.minLinearCongruenceSol` solves
`(a * x_min + b) % k = c`. -/
theorem linear_emod_minLinearCongruenceSol_eq_of_gcd_eq_one {k a c : ℤ} (hc0 : 0 ≤ c)
    (hck : c < k) (hgcd : Int.gcd a k = 1) (b : ℤ) :
    (a * minLinearCongruenceSol k a b c + b) % k = c :=
  linear_emod_minLinearCongruenceSol_eq hc0 hck
    ((isLinearCongruenceSolvable_iff_gcd_dvd k a b c).mp
      (isLinearCongruenceSolvable_of_gcd_eq_one hgcd b c))

/-- Under `0 < k` and `Int.gcd a k = 1`, `Int.linearCongruenceSolutions` is the singleton
`{Int.minLinearCongruenceSol k a b c}`. -/
theorem linearCongruenceSolutions_eq_singleton_of_gcd_eq_one {k a : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    linearCongruenceSolutions k a b c = {minLinearCongruenceSol k a b c} := by
  have hdvd := (isLinearCongruenceSolvable_iff_gcd_dvd k a b c).mp
    (isLinearCongruenceSolvable_of_gcd_eq_one hgcd b c)
  rw [linearCongruenceSolutions_eq_image_range hk hdvd, hgcd]
  simp only [Finset.range_one, Finset.image_singleton, Nat.cast_zero, zero_mul, add_zero]

/-- Under `0 < k` and `Int.gcd a k = 1`, `Int.linearCongruenceSolutions` has cardinality `1`. -/
theorem card_linearCongruenceSolutions_of_gcd_eq_one {k a : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    (linearCongruenceSolutions k a b c).card = 1 := by
  have hdvd := (isLinearCongruenceSolvable_iff_gcd_dvd k a b c).mp
    (isLinearCongruenceSolvable_of_gcd_eq_one hgcd b c)
  rw [card_linearCongruenceSolutions hk hdvd, hgcd]

/-- Uniqueness under coprimality: if `Int.gcd a k = 1`, `0 ≤ x`, `x < k`, and
`(a * x + b) % k = c % k`, then `x = Int.minLinearCongruenceSol k a b c`. -/
theorem eq_minLinearCongruenceSol_of_gcd_eq_one {k a b c x : ℤ} (hgcd : Int.gcd a k = 1)
    (hx0 : 0 ≤ x) (hxk : x < k) (hx : (a * x + b) % k = c % k) :
    x = minLinearCongruenceSol k a b c := by
  have hmem := mem_linearCongruenceSolutions.mpr ⟨hx0, hxk, hx⟩
  rw [linearCongruenceSolutions_eq_singleton_of_gcd_eq_one (lt_of_le_of_lt hx0 hxk) hgcd] at hmem
  exact Finset.mem_singleton.mp hmem

/-- Under `0 < k` and `Int.gcd a k = 1`, `x % k = Int.minLinearCongruenceSol k a b c` for every
integer solution `x`. -/
theorem emod_eq_minLinearCongruenceSol_of_gcd_eq_one {k a b c x : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (hx : (a * x + b) % k = c % k) :
    x % k = minLinearCongruenceSol k a b c := by
  simpa [hgcd] using (minLinearCongruenceSol_eq_emod_ediv_gcd hk hx).symm

/-- Explicit Bézout formula under coprimality: if `0 < k` and `a * u + k * v = 1`, then
`Int.minLinearCongruenceSol k a b c = (u * (c - b)) % k`. -/
theorem minLinearCongruenceSol_eq_mul_sub_emod {k a u v : ℤ} (hk : 0 < k)
    (hbez : a * u + k * v = 1) (b c : ℤ) :
    minLinearCongruenceSol k a b c = (u * (c - b)) % k := by
  have hgcd : Int.gcd a k = 1 :=
    isCoprime_iff_gcd_eq_one.mp ⟨u, v, by rw [mul_comm u a, mul_comm v k]; exact hbez⟩
  have hbez' : a * u + k * v = (Int.gcd a k : ℤ) := by rw [hgcd, Nat.cast_one]; exact hbez
  have hdvd := (isLinearCongruenceSolvable_iff_gcd_dvd k a b c).mp
    (isLinearCongruenceSolvable_of_gcd_eq_one hgcd b c)
  rw [minLinearCongruenceSol_eq_mul_emod hk hbez' hdvd, hgcd, Nat.cast_one, Int.ediv_one,
    Int.ediv_one]

/-- Explicit Bézout formula under coprimality via `Int.gcdA`. -/
theorem minLinearCongruenceSol_eq_gcdA_mul_sub_emod {k a : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    minLinearCongruenceSol k a b c = (Int.gcdA a k * (c - b)) % k :=
  minLinearCongruenceSol_eq_mul_sub_emod hk (by rw [← gcd_eq_gcd_ab, hgcd, Nat.cast_one]) b c

/-- Unique canonical solution in `[0, k)` when `0 < k` and `Int.gcd a k = 1`. -/
theorem existsUnique_linear_emod_eq_emod_of_gcd_eq_one {k a : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    ∃! x : ℤ, 0 ≤ x ∧ x < k ∧ (a * x + b) % k = c % k :=
  ⟨minLinearCongruenceSol k a b c,
    mem_linearCongruenceSolutions.mp (minLinearCongruenceSol_mem_of_gcd_eq_one hk hgcd b c),
    fun _ ⟨hx0, hxk, hx⟩ ↦ eq_minLinearCongruenceSol_of_gcd_eq_one hgcd hx0 hxk hx⟩

/-- Unique canonical solution in `[0, k)` under `IsCoprime a k` and `0 < k`. -/
theorem existsUnique_linear_emod_eq_emod_of_isCoprime {k a : ℤ} (hk : 0 < k)
    (hcop : IsCoprime a k) (b c : ℤ) :
    ∃! x : ℤ, 0 ≤ x ∧ x < k ∧ (a * x + b) % k = c % k :=
  existsUnique_linear_emod_eq_emod_of_gcd_eq_one hk (isCoprime_iff_gcd_eq_one.mp hcop) b c

/-- Specialized unique canonical solution when `0 ≤ c`, `c < k`, and `Int.gcd a k = 1`. -/
theorem existsUnique_linear_emod_eq_of_gcd_eq_one {k a c : ℤ} (hc0 : 0 ≤ c) (hck : c < k)
    (hgcd : Int.gcd a k = 1) (b : ℤ) :
    ∃! x : ℤ, 0 ≤ x ∧ x < k ∧ (a * x + b) % k = c := by
  simp_rw [linear_emod_eq_iff_emod_eq_emod hc0 hck a b]
  exact existsUnique_linear_emod_eq_emod_of_gcd_eq_one (lt_of_le_of_lt hc0 hck) hgcd b c

/-- Unique reduced integer solution to `a * r ≡ b [ZMOD m]` for `0 < m` and `Int.gcd a m = 1`,
refining `Int.exists_nonneg_lt_and_dvd_mul_sub`. -/
theorem existsUnique_nonneg_lt_and_dvd_mul_sub (a b : ℤ) (m : ℕ) (hm_pos : 0 < m)
    (ham : Int.gcd a m = 1) :
    ∃! r : ℤ, 0 ≤ r ∧ r < m ∧ (m : ℤ) ∣ a * r - b := by
  obtain ⟨r, hr0, hrm, hrdvd⟩ := exists_nonneg_lt_and_dvd_mul_sub a b m hm_pos ham
  refine ⟨r, ⟨hr0, hrm, hrdvd⟩, fun s ⟨hs0, hsm, hsdvd⟩ ↦ ?_⟩
  have hr_sol : (a * r + 0) % (m : ℤ) = b % (m : ℤ) :=
    (linear_emod_eq_emod_iff_dvd (m : ℤ) a 0 b r).mpr (by rwa [add_zero])
  have hs_sol : (a * s + 0) % (m : ℤ) = b % (m : ℤ) :=
    (linear_emod_eq_emod_iff_dvd (m : ℤ) a 0 b s).mpr (by rwa [add_zero])
  exact (eq_minLinearCongruenceSol_of_gcd_eq_one ham hs0 hsm hs_sol).trans
    (eq_minLinearCongruenceSol_of_gcd_eq_one ham hr0 hrm hr_sol).symm

/-- Complementary shift identity modulo `k`: for `0 < k`, `Int.gcd a k = 1`, and
`b + c ≡ a [ZMOD k]`, the minimal nonnegative solutions `x₀, x₀'` of `(a * x + b) % k = 0` and
`(a * x + c) % k = 0` satisfy `x₀ + x₀' + 1 = k`. -/
theorem add_minLinearCongruenceSol_add_one_eq_of_modEq {k a b c : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (hbc : b + c ≡ a [ZMOD k]) :
    minLinearCongruenceSol k a b 0 + minLinearCongruenceSol k a c 0 + 1 = k := by
  set x₀ := minLinearCongruenceSol k a b 0
  set x₀' := minLinearCongruenceSol k a c 0
  have hx₀_nonneg : 0 ≤ x₀ := minLinearCongruenceSol_nonneg k a b 0
  have hx₀_lt : x₀ < k := minLinearCongruenceSol_lt hk a b 0
  have hx₀'_nonneg : 0 ≤ x₀' := minLinearCongruenceSol_nonneg k a c 0
  have hx₀'_lt : x₀' < k := minLinearCongruenceSol_lt hk a c 0
  have hsol_b : a * x₀ + b ≡ 0 [ZMOD k] := by
    rw [ModEq, linear_emod_minLinearCongruenceSol_of_gcd_eq_one hk hgcd b 0]
  have hsol_c : a * x₀' + c ≡ 0 [ZMOD k] := by
    rw [ModEq, linear_emod_minLinearCongruenceSol_of_gcd_eq_one hk hgcd c 0]
  have hsum_mod : a * (x₀ + x₀' + 1) ≡ 0 [ZMOD k] := by
    have hsub : ((a * x₀ + b) + (a * x₀' + c)) - (b + c) + a ≡ (0 + 0) - a + a [ZMOD k] :=
      ((hsol_b.add hsol_c).sub hbc).add_right a
    rwa [show ((a * x₀ + b) + (a * x₀' + c)) - (b + c) + a = a * (x₀ + x₀' + 1) by ring,
      show (0 : ℤ) + 0 - a + a = 0 by ring] at hsub
  have hem : (a * (x₀ + x₀' + 1)) % k = 0 := by simpa [ModEq] using hsum_mod
  rw [emod_mul_eq_zero_iff_of_gcd_eq_one hgcd, ← dvd_iff_emod_eq_zero] at hem
  rcases hem with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have := mul_le_mul_of_nonneg_left (show m ≤ 0 by omega) hk.le; omega
  have hm_lt : m ≤ 1 := by
    by_contra hm2; have := mul_le_mul_of_nonneg_left (show 2 ≤ m by omega) hk.le; omega
  rw [le_antisymm hm_lt hm_pos, mul_one] at hm; exact hm

/-- Complementary shift identity modulo `k` under `IsCoprime a k` and `b + c ≡ a [ZMOD k]`. -/
theorem add_minLinearCongruenceSol_add_one_eq_of_isCoprime_of_modEq {k a b c : ℤ} (hk : 0 < k)
    (hcop : IsCoprime a k) (hbc : b + c ≡ a [ZMOD k]) :
    minLinearCongruenceSol k a b 0 + minLinearCongruenceSol k a c 0 + 1 = k :=
  add_minLinearCongruenceSol_add_one_eq_of_modEq hk (isCoprime_iff_gcd_eq_one.mp hcop) hbc

/-- Complementary shift identity for `0 < k`, `Int.gcd a k = 1`, and `b + c = a`. -/
theorem add_minLinearCongruenceSol_add_one_eq {k a b c : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (hbc : b + c = a) :
    minLinearCongruenceSol k a b 0 + minLinearCongruenceSol k a c 0 + 1 = k :=
  add_minLinearCongruenceSol_add_one_eq_of_modEq hk hgcd (hbc ▸ ModEq.rfl)

/-- Complementary shift identity under `IsCoprime a k` and `b + c = a`. -/
theorem add_minLinearCongruenceSol_add_one_eq_of_isCoprime {k a b c : ℤ} (hk : 0 < k)
    (hcop : IsCoprime a k) (hbc : b + c = a) :
    minLinearCongruenceSol k a b 0 + minLinearCongruenceSol k a c 0 + 1 = k :=
  add_minLinearCongruenceSol_add_one_eq hk (isCoprime_iff_gcd_eq_one.mp hcop) hbc

/-- Explicit complementary formula modulo `k` when `b + c ≡ a [ZMOD k]`. -/
theorem minLinearCongruenceSol_eq_sub_one_sub_of_modEq {k a b c : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (hbc : b + c ≡ a [ZMOD k]) :
    minLinearCongruenceSol k a c 0 = k - 1 - minLinearCongruenceSol k a b 0 := by
  have h := add_minLinearCongruenceSol_add_one_eq_of_modEq hk hgcd hbc; omega

/-- Explicit complementary formula modulo `k` under `IsCoprime a k` and `b + c ≡ a [ZMOD k]`. -/
theorem minLinearCongruenceSol_eq_sub_one_sub_of_isCoprime_of_modEq {k a b c : ℤ} (hk : 0 < k)
    (hcop : IsCoprime a k) (hbc : b + c ≡ a [ZMOD k]) :
    minLinearCongruenceSol k a c 0 = k - 1 - minLinearCongruenceSol k a b 0 :=
  minLinearCongruenceSol_eq_sub_one_sub_of_modEq hk (isCoprime_iff_gcd_eq_one.mp hcop) hbc

/-- Explicit complementary formula when `b + c = a`. -/
theorem minLinearCongruenceSol_eq_sub_one_sub {k a b c : ℤ} (hk : 0 < k)
    (hgcd : Int.gcd a k = 1) (hbc : b + c = a) :
    minLinearCongruenceSol k a c 0 = k - 1 - minLinearCongruenceSol k a b 0 :=
  minLinearCongruenceSol_eq_sub_one_sub_of_modEq hk hgcd (hbc ▸ ModEq.rfl)

/-- Explicit complementary formula under `IsCoprime a k` and `b + c = a`. -/
theorem minLinearCongruenceSol_eq_sub_one_sub_of_isCoprime {k a b c : ℤ} (hk : 0 < k)
    (hcop : IsCoprime a k) (hbc : b + c = a) :
    minLinearCongruenceSol k a c 0 = k - 1 - minLinearCongruenceSol k a b 0 :=
  minLinearCongruenceSol_eq_sub_one_sub hk (isCoprime_iff_gcd_eq_one.mp hcop) hbc

end CoprimeUniquenessAndSymmetry

end Int
