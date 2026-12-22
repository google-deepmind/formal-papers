module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Composite Integers, Eventually Prime-Free Sequences, and Floor Bridges

This module provides reusable, domain-agnostic infrastructure for composite natural numbers and
integers, eventually prime-free integer sequences, polymorphic ordered-field floor bridges to
Euclidean division, and elementary factorial divisibility and growth bounds.

## Main declarations

- `PaperLib.Nat.IsComposite`, `PaperLib.Nat.isComposite_iff`,
  `PaperLib.Nat.instDecidableIsComposite`, `PaperLib.Nat.IsComposite.one_lt`,
  `PaperLib.Nat.IsComposite.not_prime`, `PaperLib.Nat.IsComposite.ne_zero`,
  `PaperLib.Nat.IsComposite.ne_one`, `PaperLib.Nat.IsComposite.pos`,
  `PaperLib.Nat.IsComposite.four_le`, `PaperLib.Nat.isComposite_iff_exists_mul`,
  `PaperLib.Nat.isComposite_of_dvd_of_lt`, `PaperLib.Nat.isComposite_of_mul`,
  `PaperLib.Nat.isComposite_of_prime_dvd_of_lt`,
  `PaperLib.Nat.isComposite_div_of_dvd_mul_of_lt`, and explicit positive/negative witnesses (`0`,
  `1`, `2`, `3`, `4`, `6`, `9`).
- `PaperLib.Int.IsComposite`, `PaperLib.Int.isComposite_iff`,
  `PaperLib.Int.IsComposite.one_lt`, `PaperLib.Int.IsComposite.not_prime`,
  `PaperLib.Int.IsComposite.pos`, `PaperLib.Int.IsComposite.four_le`,
  `PaperLib.Int.isComposite_natCast_iff`, `PaperLib.Int.isComposite_iff_exists_mul`,
  `PaperLib.Int.isComposite_of_dvd_of_lt`, `PaperLib.Int.isComposite_of_mul`,
  `PaperLib.Int.isComposite_of_natPrime_dvd_of_lt`, and explicit witnesses (`-2`, `0`, `1`, `2`,
  `3`, `4`).
- `PaperLib.Nat.IsEventuallyPrimeFree`,
  `PaperLib.Nat.isEventuallyPrimeFree_iff`, `PaperLib.Nat.isEventuallyPrimeFree_iff_forall_ge`,
  `PaperLib.Nat.isEventuallyPrimeFree_iff_eventually`,
  `PaperLib.Nat.IsEventuallyPrimeFree.finite_prime`,
  `PaperLib.Nat.IsEventuallyPrimeFree.finite_prime_pos`,
  `PaperLib.Nat.isEventuallyPrimeFree_of_finite_prime_of_eventually_one_lt`,
  `PaperLib.Nat.isEventuallyPrimeFree_pow_div_iff_finite_prime`, and positive/negative witnesses.
- `PaperLib.Nat.floor_pow_div_eq_div`, `PaperLib.Int.floor_div_eq_ediv`: polymorphic
  ordered-semifield and ordered-field floor bridges connecting `⌊(n : K) ^ t / d⌋₊` and
  `⌊(a : K) / b⌋` to exact Euclidean division in `ℕ` and `ℤ`.
- `PaperLib.Int.emod_dvd_factorial_pred`, `PaperLib.Nat.lt_factorial_pred`,
  `PaperLib.Nat.sq_le_factorial_pred`: factorial divisibility and growth bounds for `(p - 1)!`.

## References

* Vincent Wang, Nikhil Sampath, Eric Yule, Ethan Wang, *Using Elementary Techniques to
  Characterize the Relationship Between Wythoff's Game and the Golden Ratio*, arXiv:2310.07735
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter

namespace PaperLib

namespace Nat

/-! ### 1. Composite Natural Numbers -/

/-- A natural number `m` is *composite* if `1 < m` and `m` is not prime. -/
@[expose] def IsComposite (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime

/-- Unfolding characterization of `PaperLib.Nat.IsComposite`. -/
@[grind =]
theorem isComposite_iff {m : ℕ} : IsComposite m ↔ 1 < m ∧ ¬ m.Prime :=
  Iff.rfl

/-- Decidability of `PaperLib.Nat.IsComposite`. -/
instance instDecidableIsComposite (m : ℕ) : Decidable (IsComposite m) :=
  decidable_of_iff (1 < m ∧ ¬ m.Prime) isComposite_iff.symm

/-- Every composite natural number is strictly greater than `1`. -/
theorem IsComposite.one_lt {m : ℕ} (hm : IsComposite m) : 1 < m :=
  hm.1

/-- Every composite natural number fails to be prime. -/
theorem IsComposite.not_prime {m : ℕ} (hm : IsComposite m) : ¬ m.Prime :=
  hm.2

/-- Every composite natural number is nonzero. -/
theorem IsComposite.ne_zero {m : ℕ} (hm : IsComposite m) : m ≠ 0 := by
  have := hm.one_lt
  omega

/-- Every composite natural number is not equal to `1`. -/
theorem IsComposite.ne_one {m : ℕ} (hm : IsComposite m) : m ≠ 1 := by
  have := hm.one_lt
  omega

/-- Every composite natural number is positive. -/
theorem IsComposite.pos {m : ℕ} (hm : IsComposite m) : 0 < m := by
  have := hm.one_lt
  omega

/-- Every composite natural number is at least `4`. -/
theorem IsComposite.four_le {m : ℕ} (hm : IsComposite m) : 4 ≤ m := by
  have h1 := hm.one_lt
  have hnp := hm.not_prime
  by_contra hlt
  push Not at hlt
  interval_cases m
  · exact hnp Nat.prime_two
  · exact hnp Nat.prime_three

/-- If `1 < d < m` and `d ∣ m`, then `m` is composite. -/
theorem isComposite_of_dvd_of_lt {d m : ℕ} (hd1 : 1 < d) (hdm : d < m) (hdvd : d ∣ m) :
    IsComposite m :=
  ⟨by omega, fun hprime ↦ by
    rcases hprime.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega⟩

/-- The product of two natural numbers strictly greater than `1` is composite. -/
theorem isComposite_of_mul {a b : ℕ} (ha : 1 < a) (hb : 1 < b) : IsComposite (a * b) :=
  isComposite_of_dvd_of_lt ha (lt_mul_of_one_lt_right (by omega) hb) (dvd_mul_right a b)

/-- If a prime `p < m` divides `m`, then `m` is composite. -/
theorem isComposite_of_prime_dvd_of_lt {p m : ℕ} (hp : p.Prime) (hpm : p < m) (hdvd : p ∣ m) :
    IsComposite m :=
  isComposite_of_dvd_of_lt hp.one_lt hpm hdvd

/-- A natural number `m` is composite if and only if it factors as `a * b` with `1 < a` and
`1 < b`. -/
theorem isComposite_iff_exists_mul {m : ℕ} :
    IsComposite m ↔ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ m = a * b := by
  refine ⟨fun ⟨hm1, hnprime⟩ ↦ ?_, ?_⟩
  · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases hp_dvd with ⟨q, rfl⟩
    rcases q with _ | _ | q
    · simp at hm1
    · simp [hp_prime] at hnprime
    · exact ⟨p, q + 2, hp_prime.one_lt, by omega, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact isComposite_of_mul ha hb

/-- If `0 < d` divides `a * b` with `d < a` and `d < b`, then the exact quotient `a * b / d` is
composite. -/
theorem isComposite_div_of_dvd_mul_of_lt {d a b : ℕ} (hd : 0 < d) (hdvd : d ∣ a * b)
    (ha : d < a) (hb : d < b) : IsComposite (a * b / d) := by
  set g := Nat.gcd a d
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right a d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hd
  have hg_le_d : g ≤ d := Nat.le_of_dvd hd hg_dvd_d
  set d' := d / g
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' hg_dvd_d).symm
  have hd'_pos : 0 < d' := Nat.div_pos hg_le_d hg_pos
  have hcop : Nat.Coprime (a / g) d' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hd'_dvd_b : d' ∣ b := by
    have hdvd' : g * d' ∣ g * ((a / g) * b) := by
      rw [← mul_assoc, Nat.mul_div_cancel' hg_dvd_a, ← hd_eq]
      exact hdvd
    exact hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd')
  have hdiv_eq : a * b / d = (a / g) * (b / d') := by
    calc a * b / d = (g * (a / g)) * (d' * (b / d')) / (g * d') := by
          rw [Nat.mul_div_cancel' hg_dvd_a, Nat.mul_div_cancel' hd'_dvd_b, hd_eq]
      _ = (g * d') * ((a / g) * (b / d')) / (g * d') := by ring_nf
      _ = (a / g) * (b / d') := Nat.mul_div_right _ (Nat.mul_pos hg_pos hd'_pos)
  have ha_gt : 1 < a / g := by
    rw [Nat.lt_div_iff_mul_lt' hg_dvd_a, mul_one]
    exact lt_of_le_of_lt hg_le_d ha
  have hb_gt : 1 < b / d' := by
    rw [Nat.lt_div_iff_mul_lt' hd'_dvd_b, mul_one]
    have hd'_le_d : d' ≤ d := Nat.div_le_self d g
    exact lt_of_le_of_lt hd'_le_d hb
  rw [hdiv_eq]
  exact isComposite_of_mul ha_gt hb_gt

/-- Negative witness: `0` is not composite. -/
theorem not_isComposite_zero : ¬ IsComposite 0 := by decide

/-- Negative witness: `1` is not composite. -/
theorem not_isComposite_one : ¬ IsComposite 1 := by decide

/-- Negative witness: `2` is prime, hence not composite. -/
theorem not_isComposite_two : ¬ IsComposite 2 := by decide

/-- Negative witness: `3` is prime, hence not composite. -/
theorem not_isComposite_three : ¬ IsComposite 3 := by decide

/-- Positive witness: `4 = 2 * 2` is composite. -/
theorem isComposite_four : IsComposite 4 := by decide

/-- Positive witness: `6 = 2 * 3` is composite. -/
theorem isComposite_six : IsComposite 6 := by decide

/-- Positive witness: `9 = 3 * 3` is composite. -/
theorem isComposite_nine : IsComposite 9 := by decide

end Nat

namespace Int

/-! ### 2. Positive Composite Integers -/

/-- An integer `z : ℤ` is *composite* (in the positive elementary number-theory sense) if `1 < z`
and `z` is not prime in `ℤ`. Note that `1 < z` rules out `0`, units `±1`, and negative integers
(including negative primes such as `-2`). -/
@[expose] def IsComposite (z : ℤ) : Prop :=
  1 < z ∧ ¬ Prime z

/-- Unfolding characterization of `PaperLib.Int.IsComposite`. -/
@[grind =]
theorem isComposite_iff {z : ℤ} : IsComposite z ↔ 1 < z ∧ ¬ Prime z :=
  Iff.rfl

/-- Every composite integer is strictly greater than `1`. -/
theorem IsComposite.one_lt {z : ℤ} (hz : IsComposite z) : 1 < z :=
  hz.1

/-- Every composite integer fails to be prime in `ℤ`. -/
theorem IsComposite.not_prime {z : ℤ} (hz : IsComposite z) : ¬ Prime z :=
  hz.2

/-- Every composite integer is positive. -/
theorem IsComposite.pos {z : ℤ} (hz : IsComposite z) : 0 < z := by
  have := hz.one_lt
  omega

/-- A natural number cast to `ℤ` is composite iff it is composite in `ℕ`. -/
@[simp]
theorem isComposite_natCast_iff {m : ℕ} : IsComposite (m : ℤ) ↔ PaperLib.Nat.IsComposite m := by
  simp [isComposite_iff, PaperLib.Nat.isComposite_iff, Nat.prime_iff_prime_int]

/-- Every composite integer is at least `4`. -/
theorem IsComposite.four_le {z : ℤ} (hz : IsComposite z) : 4 ≤ z := by
  have h0 : 0 ≤ z := by have := hz.one_lt; omega
  lift z to ℕ using h0 with m
  have hm : PaperLib.Nat.IsComposite m := isComposite_natCast_iff.mp hz
  exact_mod_cast hm.four_le

/-- If `1 < d < z` and `d ∣ z` in `ℤ`, then `z` is composite. -/
theorem isComposite_of_dvd_of_lt {d z : ℤ} (hd1 : 1 < d) (hdz : d < z) (hdvd : d ∣ z) :
    IsComposite z := by
  have hz0 : 0 ≤ z := by omega
  have hd0 : 0 ≤ d := by omega
  lift z to ℕ using hz0 with m
  lift d to ℕ using hd0 with k
  rw [isComposite_natCast_iff]
  exact PaperLib.Nat.isComposite_of_dvd_of_lt (by omega) (by omega)
    (Int.natCast_dvd_natCast.mp hdvd)

/-- The product of two integers strictly greater than `1` is composite. -/
theorem isComposite_of_mul {a b : ℤ} (ha : 1 < a) (hb : 1 < b) : IsComposite (a * b) := by
  have hlt : a < a * b := lt_mul_of_one_lt_right (by omega) hb
  exact isComposite_of_dvd_of_lt ha hlt (dvd_mul_right a b)

/-- If a natural prime `p` divides `z : ℤ` and `(p : ℤ) < z`, then `z` is composite. -/
theorem isComposite_of_natPrime_dvd_of_lt {p : ℕ} {z : ℤ} (hp : p.Prime)
    (hpz : (p : ℤ) < z) (hdvd : (p : ℤ) ∣ z) : IsComposite z :=
  isComposite_of_dvd_of_lt (by exact_mod_cast hp.one_lt) hpz hdvd

/-- An integer `z` is composite if and only if `z = a * b` for integers `a, b > 1`. -/
theorem isComposite_iff_exists_mul {z : ℤ} :
    IsComposite z ↔ ∃ a b : ℤ, 1 < a ∧ 1 < b ∧ z = a * b := by
  constructor
  · intro hz
    have h0 : 0 ≤ z := by have := hz.one_lt; omega
    lift z to ℕ using h0 with m
    obtain ⟨a, b, ha, hb, hm⟩ :=
      PaperLib.Nat.isComposite_iff_exists_mul.mp (isComposite_natCast_iff.mp hz)
    exact ⟨a, b, by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact isComposite_of_mul ha hb

/-- Negative witness: `-2` is a negative prime in `ℤ`, hence not composite. -/
theorem not_isComposite_neg_two : ¬ IsComposite (-2) := by
  intro h
  have := h.one_lt
  omega

/-- Negative witness: `0` is not composite. -/
theorem not_isComposite_zero : ¬ IsComposite 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, isComposite_natCast_iff]
  exact PaperLib.Nat.not_isComposite_zero

/-- Negative witness: `1` is not composite. -/
theorem not_isComposite_one : ¬ IsComposite 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, isComposite_natCast_iff]
  exact PaperLib.Nat.not_isComposite_one

/-- Negative witness: `2` is prime, hence not composite. -/
theorem not_isComposite_two : ¬ IsComposite 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, isComposite_natCast_iff]
  exact PaperLib.Nat.not_isComposite_two

/-- Negative witness: `3` is prime, hence not composite. -/
theorem not_isComposite_three : ¬ IsComposite 3 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, isComposite_natCast_iff]
  exact PaperLib.Nat.not_isComposite_three

/-- Positive witness: `4` is composite in `ℤ`. -/
theorem isComposite_four : IsComposite 4 := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, isComposite_natCast_iff]
  exact PaperLib.Nat.isComposite_four

end Int

namespace Nat

/-! ### 3. Eventually Prime-Free Sequences -/

/-- A sequence `a : ℕ → ℕ` is *eventually prime-free* if there exists an index `n₀ ≥ 1` such that
`a n` is composite for all `n ≥ n₀`. -/
@[expose] def IsEventuallyPrimeFree (a : ℕ → ℕ) : Prop :=
  ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → IsComposite (a n)

/-- Unfolding characterization of `PaperLib.Nat.IsEventuallyPrimeFree`. -/
@[grind =]
theorem isEventuallyPrimeFree_iff {a : ℕ → ℕ} :
    IsEventuallyPrimeFree a ↔ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → IsComposite (a n) :=
  Iff.rfl

/-- Dropping the `1 ≤ n₀` requirement gives an equivalent characterization. -/
theorem isEventuallyPrimeFree_iff_forall_ge {a : ℕ → ℕ} :
    IsEventuallyPrimeFree a ↔ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → IsComposite (a n) := by
  constructor
  · rintro ⟨n₀, -, h⟩
    exact ⟨n₀, h⟩
  · rintro ⟨n₀, h⟩
    exact ⟨max n₀ 1, le_max_right _ _, fun n hn ↦ h n (le_trans (le_max_left _ _) hn)⟩

/-- Filter characterization of `PaperLib.Nat.IsEventuallyPrimeFree`. -/
theorem isEventuallyPrimeFree_iff_eventually {a : ℕ → ℕ} :
    IsEventuallyPrimeFree a ↔ ∀ᶠ n in atTop, IsComposite (a n) := by
  rw [isEventuallyPrimeFree_iff_forall_ge, Filter.eventually_atTop]

/-- Any eventually prime-free sequence attains prime values at only finitely many indices. -/
theorem IsEventuallyPrimeFree.finite_prime {a : ℕ → ℕ} (h : IsEventuallyPrimeFree a) :
    {n : ℕ | (a n).Prime}.Finite := by
  rcases h with ⟨n₀, -, hn₀⟩
  refine (Set.finite_lt_nat n₀).subset fun n hn ↦ ?_
  change n < n₀
  by_contra hge
  exact (hn₀ n (by omega)).not_prime hn

/-- Any eventually prime-free sequence attains prime values at only finitely many positive
indices. -/
theorem IsEventuallyPrimeFree.finite_prime_pos {a : ℕ → ℕ} (h : IsEventuallyPrimeFree a) :
    {n : ℕ | 1 ≤ n ∧ (a n).Prime}.Finite :=
  h.finite_prime.subset fun _ hn ↦ hn.2

/-- A sequence with finitely many prime terms that is eventually strictly greater than `1` is
eventually prime-free. -/
theorem isEventuallyPrimeFree_of_finite_prime_of_eventually_one_lt {a : ℕ → ℕ}
    (hfin : {n : ℕ | (a n).Prime}.Finite) (hgt : ∀ᶠ n in atTop, 1 < a n) :
    IsEventuallyPrimeFree a := by
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgt
  refine ⟨max (max N (B + 1)) 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnB : B + 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  refine ⟨hN n hnN, fun hprime ↦ ?_⟩
  have hle : n ≤ B := hB hprime
  omega

/-- For `t ≥ 1` and `d ≥ 1`, `n ↦ n ^ t / d` is eventually prime-free if and only if it takes prime
values at only finitely many indices `n : ℕ`. -/
theorem isEventuallyPrimeFree_pow_div_iff_finite_prime {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) :
    IsEventuallyPrimeFree (fun n ↦ n ^ t / d) ↔ {n : ℕ | (n ^ t / d).Prime}.Finite := by
  refine ⟨IsEventuallyPrimeFree.finite_prime, fun hfin ↦ ?_⟩
  refine isEventuallyPrimeFree_of_finite_prime_of_eventually_one_lt hfin ?_
  refine Filter.eventually_atTop.mpr ⟨2 * d, fun n hn ↦ ?_⟩
  have hle2 : 2 ≤ n ^ t / d := by
    rw [Nat.le_div_iff_mul_le hd]
    calc 2 * d ≤ n := hn
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ t := Nat.pow_le_pow_right (by omega) ht
  omega

/-- Positive witness: the constant sequence `4` is eventually prime-free. -/
theorem isEventuallyPrimeFree_const_four : IsEventuallyPrimeFree (fun _ ↦ 4) :=
  ⟨1, le_rfl, fun _ _ ↦ isComposite_four⟩

/-- Positive witness: the even-number sequence `n ↦ 2 * n` is eventually prime-free. -/
theorem isEventuallyPrimeFree_mul_two : IsEventuallyPrimeFree (fun n ↦ 2 * n) :=
  ⟨2, by omega, fun n hn ↦ isComposite_of_mul (by omega) (by omega)⟩

/-- Negative witness: the identity sequence is not eventually prime-free (infinitude of primes). -/
theorem not_isEventuallyPrimeFree_id : ¬ IsEventuallyPrimeFree id := by
  rintro ⟨n₀, -, hn₀⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes n₀
  exact (hn₀ p hp_ge).not_prime hp_prime

/-- Negative witness: the constant prime sequence `2` is not eventually prime-free. -/
theorem not_isEventuallyPrimeFree_const_two : ¬ IsEventuallyPrimeFree (fun _ ↦ 2) := by
  rintro ⟨n₀, -, hn₀⟩
  exact not_isComposite_two (hn₀ n₀ le_rfl)

/-- Boundary sharpness witness: at `t = 0`, `n ↦ n ^ 0 / d` is never composite (always `0` or `1`),
so the `1 ≤ t` hypothesis in `isEventuallyPrimeFree_pow_div_iff_finite_prime` is sharp. -/
theorem not_isEventuallyPrimeFree_pow_zero_div (d : ℕ) :
    ¬ IsEventuallyPrimeFree (fun n ↦ n ^ 0 / d) := by
  rintro ⟨n₀, -, hn₀⟩
  have hlt := (hn₀ n₀ le_rfl).one_lt
  have hle : 1 / d ≤ 1 := Nat.div_le_self 1 d
  simp only [pow_zero] at hlt
  omega

/-! ### 4. Ordered-Field Floor Bridges -/

/-- Over any linearly ordered floor semifield `K`, the natural floor `⌊((n : K) ^ t) / (d : K)⌋₊`
coincides with Euclidean division `n ^ t / d` in `ℕ`. -/
theorem floor_pow_div_eq_div {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] (n t d : ℕ) :
    ⌊((n : K) ^ t) / (d : K)⌋₊ = n ^ t / d := by
  rw [← Nat.cast_pow]
  exact Nat.floor_div_eq_div (n ^ t) d

end Nat

namespace Int

/-- Over any linearly ordered floor field `K`, the integer floor `⌊(a : K) / (b : K)⌋` coincides
with Euclidean division `a / b` (`Int.ediv`) for every nonnegative integer divisor `0 ≤ b`. -/
theorem floor_div_eq_ediv {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] [FloorRing K]
    (a : ℤ) {b : ℤ} (hb : 0 ≤ b) :
    ⌊(a : K) / (b : K)⌋ = a / b := by
  rw [Int.floor_div_cast_of_nonneg hb, Int.floor_intCast]

end Int

namespace Nat

/-! ### 5. Factorial Divisibility and Growth Bounds -/

/-- For every `p ≥ 5`, `p < (p - 1)!`. -/
theorem lt_factorial_pred {p : ℕ} (hp : 5 ≤ p) : p < (p - 1).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' : k + 5 < (k + 4).factorial := ih
    have hfac : (k + 5).factorial = (k + 5) * (k + 4).factorial := Nat.factorial_succ (k + 4)
    change k + 6 < (k + 5).factorial
    rw [hfac]
    nlinarith

/-- For every `p ≥ 6`, `p ^ 2 ≤ (p - 1)!`. -/
theorem sq_le_factorial_pred {p : ℕ} (hp : 6 ≤ p) : p ^ 2 ≤ (p - 1).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' : (k + 6) ^ 2 ≤ (k + 5).factorial := ih
    have hfac : (k + 6).factorial = (k + 6) * (k + 5).factorial := Nat.factorial_succ (k + 5)
    change (k + 7) ^ 2 ≤ (k + 6).factorial
    rw [hfac]
    nlinarith

end Nat

namespace Int

/-- Any positive Euclidean remainder `a % p` modulo `p > 0` divides `((p - 1)! : ℤ)`. -/
theorem emod_dvd_factorial_pred {p : ℕ} {a : ℤ} (hp : 0 < p) (hpos : 0 < a % (p : ℤ)) :
    (a % (p : ℤ)) ∣ ((p - 1).factorial : ℤ) := by
  have hlt : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hp)
  have hnn : 0 ≤ a % (p : ℤ) := by omega
  set r := (a % (p : ℤ)).toNat
  have hr_eq : (r : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg hnn
  have hr_pos : 0 < r := by omega
  have hr_le : r ≤ p - 1 := by omega
  rw [← hr_eq]
  exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hr_pos hr_le)

end Int

end PaperLib
