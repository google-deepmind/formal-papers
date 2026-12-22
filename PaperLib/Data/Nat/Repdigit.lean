module

public import Mathlib.Data.Nat.Digits.Lemmas

import Mathlib.Algebra.Ring.GeomSum

/-!
# Base-`b` Repunits, Repdigits, and Repeated Digit Blocks

This module develops the arithmetic, modular, and positional-digit theory of base-`b` repunits
`Nat.repunit b i = ∑ j ∈ Finset.range i, b ^ j` and base-`b` repdigits `Nat.IsRepdigit b n`.

For arbitrary radix `b : ℕ` (including boundary bases `b = 0` and `b = 1` without unguarded
subtraction or division), `Nat.repunit b i` satisfies the recurrences `b ^ i + repunit b i` and
`1 + b * repunit b i`, block concatenation/multiplication laws `repunit_add` and `repunit_mul`, the
geometric identity `(b - 1) * repunit b i = b ^ i - 1` (yielding `(b ^ i - 1) / (b - 1)` for
`2 ≤ b`), congruences modulo divisors of `b`, `b ^ 2`, and `b + 1` (with alternating parity
residues modulo `b + 1` over `ℤ`), and exact positional-digit bridges for single digits and
width-`w` repeated digit blocks (`ofDigits_replicate`, `digits_mul_repunit`,
`ofDigits_pow_replicate`, `ofDigits_flatten_replicate`).

Building on these bridges, `Nat.IsRepdigit b n` characterizes nonzero natural numbers whose base-`b`
digit expansion (`2 ≤ b`) consists of a single repeated nonzero digit, equivalently having
`digits b n = List.replicate i d` (`1 ≤ i`, `d < b`), nonempty constant `digits b n`, or `0 < n`
with constant `digits b n`.

## Main declarations

* `Nat.repunit`, `Nat.repunit_def`: length-`i` base-`b` repunit `∑ j ∈ Finset.range i, b ^ j`.
* `Nat.repunit_zero`, `Nat.repunit_one`, `Nat.repunit_zero_base_succ`, `Nat.repunit_one_base`,
  `Nat.repunit_succ`, `Nat.repunit_succ'`, `Nat.repunit_add`, `Nat.repunit_mul`, `Nat.repunit_pos`,
  `Nat.repunit_pos_iff`: boundary evaluations, step recurrences, block concatenation, and
  positivity.
* `Nat.sub_one_mul_repunit`, `Nat.repunit_eq_pow_sub_one_div`: geometric-sum identities over `ℕ`.
* `Nat.repunit_modEq_one`, `Nat.repunit_mod_base`, `Nat.repunit_modEq_one_add_base`,
  `Nat.repunit_mod_base_sq`, `Nat.intCast_repunit_modEq_add_one`,
  `Nat.add_one_dvd_repunit_two_mul`, `Nat.repunit_two_mul_add_one_modEq_one`: modular congruences
  modulo divisors of `b`, `b ^ 2`, and `b + 1`.
* `Nat.ofDigits_replicate`, `Nat.digits_mul_repunit`, `Nat.ofDigits_pow_replicate`,
  `Nat.digits_mul_repunit_pow`, `Nat.ofDigits_flatten_replicate`,
  `Nat.digits_ofDigits_mul_repunit_pow`: positional-digit and repeated digit-block bridges.
* `Nat.IsRepdigit`, `Nat.isRepdigit_def`, `Nat.isRepdigit_iff`, `Nat.IsRepdigit.pos`,
  `Nat.IsRepdigit.two_le_base`, `Nat.isRepdigit_of_single_digit`, `Nat.isRepdigit_repunit`,
  `Nat.isRepdigit_iff_exists_digits_eq_replicate`,
  `Nat.isRepdigit_iff_digits_nonempty_forall_eq`, `Nat.isRepdigit_iff_pos_and_digits_const`:
  base-`b` repdigit predicate and three-way canonical digit-list characterizations.
* `Nat.isRepdigit_ten_666`, `Nat.not_isRepdigit_ten_12`, `Nat.not_isRepdigit_ten_zero`,
  `Nat.not_isRepdigit_one_two`, `Nat.exists_isRepdigit`, `Nat.exists_not_isRepdigit`,
  `Nat.exists_isRepdigit_of_two_le`: concrete positive/negative benchmark witnesses and
  base-sharpness witnesses.

## References

* Christian Hercher, Karl Fegert, *Triangular Numbers With a Single Repeated Digit*,
  arXiv:2407.21487 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset

/-! ### Base-`b` Repunits, Arithmetic Identities, and Congruences -/

/-- The length-`i` base-`b` repunit `∑ j ∈ Finset.range i, b ^ j`. -/
def repunit (b i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, b ^ j

/-- Definitional expansion of `Nat.repunit`. -/
theorem repunit_def (b i : ℕ) : repunit b i = ∑ j ∈ Finset.range i, b ^ j :=
  rfl

/-- The length-`0` base-`b` repunit is `0`. -/
@[simp, grind =]
theorem repunit_zero (b : ℕ) : repunit b 0 = 0 := by
  simp [repunit_def]

/-- The length-`1` base-`b` repunit is `1`. -/
@[simp, grind =]
theorem repunit_one (b : ℕ) : repunit b 1 = 1 := by
  simp [repunit_def]

/-- In base `0`, every positive-length repunit equals `1`. -/
@[simp, grind =]
theorem repunit_zero_base_succ (i : ℕ) : repunit 0 (i + 1) = 1 := by
  rw [repunit_def, zero_geom_sum]
  simp

/-- In unary base `1`, the length-`i` repunit equals `i`. -/
@[simp, grind =]
theorem repunit_one_base (i : ℕ) : repunit 1 i = i := by
  simp [repunit_def]

/-- Top-digit step recurrence `repunit b (i + 1) = b ^ i + repunit b i`. -/
theorem repunit_succ (b i : ℕ) : repunit b (i + 1) = b ^ i + repunit b i := by
  rw [repunit_def, geom_sum_succ', repunit_def]

/-- Horner step recurrence `repunit b (i + 1) = 1 + b * repunit b i`. -/
theorem repunit_succ' (b i : ℕ) : repunit b (i + 1) = 1 + b * repunit b i := by
  rw [repunit_def, geom_sum_succ, Nat.add_comm, repunit_def]

/-- Concatenation law for base-`b` repunits:
`repunit b (m + n) = repunit b m + b ^ m * repunit b n`. -/
theorem repunit_add (b m n : ℕ) : repunit b (m + n) = repunit b m + b ^ m * repunit b n := by
  rw [repunit_def, Finset.sum_range_add, repunit_def, repunit_def, Finset.mul_sum]
  refine congrArg (repunit b m + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact pow_add b m j

/-- Block-multiplication law for base-`b` repunits:
`repunit b (w * i) = repunit b w * repunit (b ^ w) i`. -/
theorem repunit_mul (b w i : ℕ) : repunit b (w * i) = repunit b w * repunit (b ^ w) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, repunit_add, ih, repunit_succ, Nat.mul_add, pow_mul,
      Nat.mul_comm (repunit b w) ((b ^ w) ^ i), Nat.add_comm]

/-- Every positive-length base-`b` repunit is at least `1`. -/
theorem repunit_pos (b : ℕ) {i : ℕ} (hi : 1 ≤ i) : 1 ≤ repunit b i := by
  rcases i with _ | k
  · exact absurd hi (by decide)
  · rw [repunit_succ']
    omega

/-- A base-`b` repunit is strictly positive if and only if its length is positive. -/
theorem repunit_pos_iff (b i : ℕ) : 0 < repunit b i ↔ 0 < i := by
  rcases i with _ | k
  · simp
  · exact iff_of_true (repunit_pos b (Nat.succ_pos k)) (Nat.succ_pos k)

/-- Unconditional geometric-sum identity `(b - 1) * repunit b i = b ^ i - 1` on `ℕ`. -/
theorem sub_one_mul_repunit (b i : ℕ) : (b - 1) * repunit b i = b ^ i - 1 := by
  rcases b with _ | b
  · rcases i with _ | i <;> simp
  · rw [repunit_def, Nat.mul_comm, geom_sum_mul_of_one_le (Nat.succ_pos b)]

/-- Closed-form quotient representation `repunit b i = (b ^ i - 1) / (b - 1)` for `2 ≤ b`. -/
theorem repunit_eq_pow_sub_one_div {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    repunit b i = (b ^ i - 1) / (b - 1) := by
  rw [repunit_def, geomSum_eq hb i]

/-- If `1 ≤ i` and `m ∣ b`, then `repunit b i ≡ 1 [MOD m]`. -/
theorem repunit_modEq_one {b i m : ℕ} (hi : 1 ≤ i) (hm : m ∣ b) : repunit b i ≡ 1 [MOD m] := by
  rcases i with _ | k
  · exact absurd hi (by decide)
  · obtain ⟨c, rfl⟩ := hm
    rw [repunit_succ', Nat.mul_assoc]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

/-- For `2 ≤ b` and `1 ≤ i`, the least significant base-`b` digit of `repunit b i` is `1`. -/
theorem repunit_mod_base {b i : ℕ} (hb : 2 ≤ b) (hi : 1 ≤ i) : repunit b i % b = 1 := by
  have hmod : repunit b i ≡ 1 [MOD b] := repunit_modEq_one hi (dvd_refl b)
  rw [Nat.ModEq] at hmod
  rwa [Nat.mod_eq_of_lt (by omega : 1 < b)] at hmod

/-- If `2 ≤ i` and `m ∣ b ^ 2`, then `repunit b i ≡ 1 + b [MOD m]`. -/
theorem repunit_modEq_one_add_base {b i m : ℕ} (hi : 2 ≤ i) (hm : m ∣ b ^ 2) :
    repunit b i ≡ 1 + b [MOD m] := by
  rcases i with _ | _ | k
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · obtain ⟨c, hc⟩ := hm
    have hexp : repunit b (k + 2) = 1 + b + b ^ 2 * repunit b k := by
      rw [repunit_succ', repunit_succ']
      ring
    rw [hexp, hc, Nat.mul_assoc]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

/-- For `2 ≤ b` and `2 ≤ i`, the two lowest base-`b` digits of `repunit b i` represent `1 + b`. -/
theorem repunit_mod_base_sq {b i : ℕ} (hb : 2 ≤ b) (hi : 2 ≤ i) :
    repunit b i % b ^ 2 = 1 + b := by
  have hmod : repunit b i ≡ 1 + b [MOD b ^ 2] := repunit_modEq_one_add_base hi (dvd_refl (b ^ 2))
  rw [Nat.ModEq] at hmod
  have h2b : 2 * b ≤ b ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right b hb
  rwa [Nat.mod_eq_of_lt (by omega : 1 + b < b ^ 2)] at hmod

/-- Alternating congruence modulo `b + 1` over `ℤ`:
`(repunit b i : ℤ) ≡ (if Even i then 0 else 1) [ZMOD ((b + 1 : ℕ) : ℤ)]`. -/
theorem intCast_repunit_modEq_add_one (b i : ℕ) :
    ((repunit b i : ℕ) : ℤ) ≡ (if Even i then 0 else 1) [ZMOD ((b + 1 : ℕ) : ℤ)] := by
  have hb : (b : ℤ) ≡ -1 [ZMOD ((b + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    push_cast
    ring
  induction i with
  | zero => simp
  | succ i ih =>
    rw [repunit_succ']
    have hstep := Int.ModEq.add_left 1 (hb.mul ih)
    push_cast at hstep ⊢
    simp only [Nat.even_add_one]
    by_cases he : Even i
    · simp only [he, ↓reduceIte, not_true_eq_false] at hstep ⊢
      simpa using hstep
    · simp only [he, ↓reduceIte, not_false_eq_true] at hstep ⊢
      simpa using hstep

/-- Every even-length base-`b` repunit is divisible by `b + 1`. -/
theorem add_one_dvd_repunit_two_mul (b k : ℕ) : b + 1 ∣ repunit b (2 * k) := by
  have h := intCast_repunit_modEq_add_one b (2 * k)
  simp only [even_two, Even.mul_right, ↓reduceIte] at h
  exact Nat.modEq_zero_iff_dvd.mp (Int.natCast_modEq_iff.mp h)

/-- Every odd-length base-`b` repunit is congruent to `1` modulo `b + 1`. -/
theorem repunit_two_mul_add_one_modEq_one (b k : ℕ) : repunit b (2 * k + 1) ≡ 1 [MOD b + 1] := by
  have h := intCast_repunit_modEq_add_one b (2 * k + 1)
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
  simp only [hodd, ↓reduceIte] at h
  exact Int.natCast_modEq_iff.mp h

/-! ### Positional-Digit and Repeated Digit-Block Bridges -/

/-- Interpreting `List.replicate i d` in base `b` gives `d * repunit b i`. -/
theorem ofDigits_replicate (b i d : ℕ) : ofDigits b (List.replicate i d) = d * repunit b i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, ofDigits_cons, ih, repunit_succ']
    ring

/-- For `2 ≤ b`, `1 ≤ i`, and `1 ≤ d < b`, the canonical base-`b` digits of `d * repunit b i`
are `List.replicate i d`. -/
theorem digits_mul_repunit {b i d : ℕ} (hb : 2 ≤ b) (hi : 1 ≤ i) (hd1 : 1 ≤ d) (hdb : d < b) :
    digits b (d * repunit b i) = List.replicate i d := by
  rcases i with _ | k
  · exact absurd hi (by decide)
  · clear hi
    induction k with
    | zero =>
      rw [Nat.zero_add, repunit_one, Nat.mul_one, List.replicate_one]
      exact digits_of_lt b d (by omega) hdb
    | succ k ih =>
      rw [repunit_succ', Nat.mul_add, Nat.mul_one, Nat.mul_left_comm,
        digits_add b hb d (d * repunit b (k + 1)) hdb (Or.inl (by omega)), ih]
      rfl

/-- Interpreting a constant width-`w` block list `List.replicate i c` in radix `b ^ w` gives
`c * repunit (b ^ w) i`. -/
theorem ofDigits_pow_replicate (b w i c : ℕ) :
    ofDigits (b ^ w) (List.replicate i c) = c * repunit (b ^ w) i :=
  ofDigits_replicate (b ^ w) i c

/-- For `2 ≤ b`, `1 ≤ w`, `1 ≤ i`, and `1 ≤ c < b ^ w`, the canonical base-`b ^ w` digits of
`c * repunit (b ^ w) i` are `List.replicate i c`. -/
theorem digits_mul_repunit_pow {b w i c : ℕ} (hb : 2 ≤ b) (hw : 1 ≤ w) (hi : 1 ≤ i)
    (hc1 : 1 ≤ c) (hcb : c < b ^ w) :
    digits (b ^ w) (c * repunit (b ^ w) i) = List.replicate i c := by
  have hbw : 2 ≤ b ^ w := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ b ^ 1 := Nat.pow_le_pow_left hb 1
      _ ≤ b ^ w := Nat.pow_le_pow_right (by omega) hw
  exact digits_mul_repunit hbw hi hc1 hcb

/-- Repeating a base-`b` digit block `L` of width `L.length` `i` times evaluates to
`ofDigits b L * repunit (b ^ L.length) i`. -/
theorem ofDigits_flatten_replicate (b i : ℕ) (L : List ℕ) :
    ofDigits b (List.replicate i L).flatten = ofDigits b L * repunit (b ^ L.length) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.flatten_cons, ofDigits_append, ih, repunit_succ']
    ring

/-- For `2 ≤ b` and `1 ≤ i`, repeating a nonempty canonical base-`b` block `L` (digits `< b` and
nonzero leading digit) `i` times gives the base-`b` digits of `ofDigits b L * repunit (b ^ L.length)
i`. -/
theorem digits_ofDigits_mul_repunit_pow {b i : ℕ} {L : List ℕ} (hb : 2 ≤ b) (hi : 1 ≤ i)
    (hL : L ≠ []) (hLt : ∀ d ∈ L, d < b) (hLast : L.getLast hL ≠ 0) :
    digits b (ofDigits b L * repunit (b ^ L.length) i) = (List.replicate i L).flatten := by
  rw [← ofDigits_flatten_replicate b i L]
  refine digits_ofDigits b hb (List.replicate i L).flatten ?_ ?_
  · intro d hd
    rw [List.mem_flatten] at hd
    rcases hd with ⟨B, hB, hdB⟩
    rw [List.mem_replicate] at hB
    exact hLt d (hB.2 ▸ hdB)
  · rcases i with _ | k
    · exact absurd hi (by decide)
    · intro hne
      have hflat : (List.replicate (k + 1) L).flatten = (List.replicate k L).flatten ++ L := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      simp_rw [hflat]
      rwa [List.getLast_append_of_right_ne_nil _ _ hL]

/-! ### Base-`b` Repdigits, Characterizations, and Witnesses -/

/-- A natural number `n` is a base-`b` repdigit if there exist a positive length `1 ≤ i` and a
nonzero base-`b` digit `1 ≤ d < b` such that `n = d * repunit b i`. -/
def IsRepdigit (b n : ℕ) : Prop :=
  ∃ i d : ℕ, 1 ≤ i ∧ 1 ≤ d ∧ d < b ∧ n = d * repunit b i

/-- Definitional expansion of `Nat.IsRepdigit`. -/
theorem isRepdigit_def (b n : ℕ) :
    IsRepdigit b n = (∃ i d : ℕ, 1 ≤ i ∧ 1 ≤ d ∧ d < b ∧ n = d * repunit b i) :=
  rfl

/-- Logical equivalence characterizing `Nat.IsRepdigit`. -/
@[simp, grind =]
theorem isRepdigit_iff {b n : ℕ} :
    IsRepdigit b n ↔ ∃ i d : ℕ, 1 ≤ i ∧ 1 ≤ d ∧ d < b ∧ n = d * repunit b i :=
  Iff.rfl

/-- Every base-`b` repdigit is strictly positive. -/
theorem IsRepdigit.pos {b n : ℕ} (h : IsRepdigit b n) : 0 < n := by
  rcases h with ⟨i, d, hi, hd1, -, rfl⟩
  exact Nat.mul_pos hd1 (repunit_pos b hi)

/-- Every base admitting a repdigit satisfies `2 ≤ b`. -/
theorem IsRepdigit.two_le_base {b n : ℕ} (h : IsRepdigit b n) : 2 ≤ b := by
  rcases h with ⟨-, d, -, hd1, hdb, -⟩
  omega

/-- Every nonzero digit `1 ≤ d < b` is a single-digit base-`b` repdigit. -/
theorem isRepdigit_of_single_digit {b d : ℕ} (hd1 : 1 ≤ d) (hdb : d < b) : IsRepdigit b d :=
  ⟨1, d, le_rfl, hd1, hdb, by simp⟩

/-- For `2 ≤ b` and `1 ≤ i`, the base-`b` repunit `repunit b i` is a base-`b` repdigit. -/
theorem isRepdigit_repunit {b i : ℕ} (hb : 2 ≤ b) (hi : 1 ≤ i) : IsRepdigit b (repunit b i) :=
  ⟨i, 1, hi, le_rfl, hb, (Nat.one_mul _).symm⟩

/-- For `2 ≤ b`, `n` is a base-`b` repdigit if and only if `digits b n = List.replicate i d` for
some `1 ≤ i` and `d < b`. -/
theorem isRepdigit_iff_exists_digits_eq_replicate {b n : ℕ} (hb : 2 ≤ b) :
    IsRepdigit b n ↔ ∃ i d : ℕ, 1 ≤ i ∧ d < b ∧ digits b n = List.replicate i d := by
  constructor
  · rintro ⟨i, d, hi, hd1, hdb, rfl⟩
    exact ⟨i, d, hi, hdb, digits_mul_repunit hb hi hd1 hdb⟩
  · rintro ⟨i, d, hi, hdb, hdig⟩
    have hne : digits b n ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hdig
      rw [hnil, List.length_nil, List.length_replicate] at hlen
      omega
    have hn0 : n ≠ 0 := digits_ne_nil_iff_ne_zero.mp hne
    have hlast : (digits b n).getLast hne ≠ 0 := getLast_digit_ne_zero b hn0
    have hmem : (digits b n).getLast hne ∈ List.replicate i d := hdig ▸ List.getLast_mem hne
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hmem
    refine ⟨i, (digits b n).getLast hne, hi, Nat.pos_of_ne_zero hlast, hdb, ?_⟩
    rw [← ofDigits_replicate, ← hdig, ofDigits_digits]

/-- For `2 ≤ b`, `n` is a base-`b` repdigit if and only if `digits b n` is nonempty and all of its
digits are equal. -/
theorem isRepdigit_iff_digits_nonempty_forall_eq {b n : ℕ} (hb : 2 ≤ b) :
    IsRepdigit b n ↔ digits b n ≠ [] ∧ ∃ d : ℕ, ∀ x ∈ digits b n, x = d := by
  rw [isRepdigit_iff_exists_digits_eq_replicate hb]
  constructor
  · rintro ⟨i, d, hi, -, hdig⟩
    refine ⟨?_, d, fun x hx ↦ ?_⟩
    · rw [hdig]
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_replicate, List.length_nil] at hlen
      omega
    · rw [hdig] at hx
      exact (List.mem_replicate.mp hx).2
  · rintro ⟨hne, d, hd⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (digits b n) hne
    have hxd : x = d := hd x hx
    have hdb : d < b := hxd ▸ digits_lt_base hb hx
    refine ⟨(digits b n).length, d, List.length_pos_iff_ne_nil.mpr hne, hdb, ?_⟩
    exact List.eq_replicate_iff.mpr ⟨rfl, hd⟩

/-- For `2 ≤ b`, `n` is a base-`b` repdigit if and only if `0 < n` and all digits in `digits b n`
are equal. -/
theorem isRepdigit_iff_pos_and_digits_const {b n : ℕ} (hb : 2 ≤ b) :
    IsRepdigit b n ↔ 0 < n ∧ ∃ d : ℕ, ∀ x ∈ digits b n, x = d := by
  rw [isRepdigit_iff_digits_nonempty_forall_eq hb, digits_ne_nil_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- Positive benchmark witness: `666` is a base-`10` repdigit. -/
theorem isRepdigit_ten_666 : IsRepdigit 10 666 := by
  refine ⟨3, 6, by decide, by decide, by decide, ?_⟩
  rw [repunit_def]
  decide

/-- Negative benchmark witness: `12` is not a base-`10` repdigit. -/
theorem not_isRepdigit_ten_12 : ¬ IsRepdigit 10 12 := by
  rw [isRepdigit_iff_pos_and_digits_const (by decide)]
  rintro ⟨_, d, hd⟩
  have h2 : 2 ∈ digits 10 12 := by decide
  have h1 : 1 ∈ digits 10 12 := by decide
  have hd2 := hd 2 h2
  have hd1 := hd 1 h1
  omega

/-- Negative boundary witness: `0` is not a base-`10` repdigit. -/
theorem not_isRepdigit_ten_zero : ¬ IsRepdigit 10 0 :=
  fun h ↦ absurd h.pos (by decide)

/-- Base-sharpness witness for `isRepdigit_iff_digits_nonempty_forall_eq` and
`isRepdigit_iff_pos_and_digits_const`: at `b = 1` and `n = 2`, `0 < 2` and `digits 1 2 = [1, 1]`
is nonempty with all entries equal to `1`, yet `¬ IsRepdigit 1 2`. -/
theorem not_isRepdigit_one_two :
    0 < 2 ∧ digits 1 2 ≠ [] ∧ (∀ x ∈ digits 1 2, x = 1) ∧ ¬ IsRepdigit 1 2 :=
  ⟨by decide, by decide, by decide, fun h ↦ absurd h.two_le_base (by decide)⟩

/-- Non-vacuity witness: there exist `b, n : ℕ` satisfying `Nat.IsRepdigit b n`. -/
theorem exists_isRepdigit : ∃ b n : ℕ, IsRepdigit b n :=
  ⟨10, 666, isRepdigit_ten_666⟩

/-- Non-tautology witness: there exist `b ≥ 2` and `n > 0` failing `Nat.IsRepdigit b n`. -/
theorem exists_not_isRepdigit : ∃ b n : ℕ, 2 ≤ b ∧ 0 < n ∧ ¬ IsRepdigit b n :=
  ⟨10, 12, by decide, by decide, not_isRepdigit_ten_12⟩

/-- Every valid radix `2 ≤ b` admits a base-`b` repdigit. -/
theorem exists_isRepdigit_of_two_le {b : ℕ} (hb : 2 ≤ b) : ∃ n : ℕ, IsRepdigit b n :=
  ⟨1, isRepdigit_of_single_digit le_rfl hb⟩

end Nat
