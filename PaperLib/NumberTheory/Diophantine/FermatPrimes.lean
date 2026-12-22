/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Diophantine.ConsecutivePowers

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Fermat Numbers, Euler's Divisor Theorem, and the Fermat Prime Conjecture

This module develops elementary number-theoretic results under standard Lean axioms on Fermat
numbers $2^n + 1$ and $F_k = 2^{2^k} + 1$, together with the canonical open-conjecture predicate
`Nat.InfinitelyManyFermatPrimes` asserting that infinitely many Fermat primes exist.

## Main definitions

- `Nat.InfinitelyManyFermatPrimes`: canonical open-conjecture predicate asserting that the set of
  Fermat primes is infinite.

## Main results

- `Nat.infinitelyManyFermatPrimes_def`, `Nat.infinitelyManyFermatPrimes_iff`,
  `Nat.infinitelyManyFermatPrimes_iff_forall_exists_ge`,
  `Nat.not_infinitelyManyFermatPrimes_of_finite`:
  unfolding and quantifier characterizations of `Nat.InfinitelyManyFermatPrimes`.
- `Nat.two_pow_add_one_dvd_two_pow_mul_add_one`,
  `Nat.exists_two_pow_add_one_dvd_of_not_two_pow`,
  `Nat.mod_eq_one_of_prime_dvd_two_pow_pow_add_one`:
  divisibility of $2^n + 1$ by $2^{2^k} + 1$ when $n$ is not a power of $2$, and Euler's
  congruence $p \equiv 1 \pmod{2^{k+1}}$ for prime divisors of $2^{2^k} + 1$.
- `Nat.isFermatPrime_two_hundred_fifty_seven`,
  `Nat.isFermatPrime_sixty_five_thousand_five_hundred_thirty_seven`,
  `Nat.not_isFermatPrime_fermatFive`:
  concrete primality and compositeness witnesses for $F_3 = 257$, $F_4 = 65537$, and
  $F_5 = 2^{32} + 1$.

## References

- L. Euler (1732/1738), *Observationes de theoremate quodam Fermatiano aliisque ad numeros primos
  spectantibus*, Commentarii Academiae Scientiarum Imperialis Petropolitanae 6, 103–107.
- L. Euler (1747/1750), *Theoremata circa divisores numerorum*, Novi Commentarii Academiae
  Scientiarum Imperialis Petropolitanae 1, 20–48.
- G. H. Hardy and E. M. Wright (2008), *An Introduction to the Theory of Numbers* (6th ed.),
  Oxford University Press, ISBN 978-0-19-921986-5.
* William F. Klostermeyer, *Prime Nullspace Matrices and Even Dominating Sets*, arXiv:2610.31475
  (2026) (source licensed under CC BY 4.0).

## Tags

Fermat numbers, Fermat primes, Euler's divisor theorem, prime divisors
-/

public section

namespace Nat

/-! ### 1. The Infinitely Many Fermat Primes Conjecture -/

/-- Canonical open-conjecture predicate asserting that there are infinitely many Fermat primes
$F_k = 2^{2^k} + 1$. -/
@[expose]
def InfinitelyManyFermatPrimes : Prop :=
  {p : ℕ | IsFermatPrime p}.Infinite

/-- Definitional unfolding of `Nat.InfinitelyManyFermatPrimes`. -/
lemma infinitelyManyFermatPrimes_def :
    InfinitelyManyFermatPrimes ↔ {p : ℕ | IsFermatPrime p}.Infinite :=
  Iff.rfl

/-- Characterization of `Nat.InfinitelyManyFermatPrimes`. -/
@[simp, grind =]
lemma infinitelyManyFermatPrimes_iff :
    InfinitelyManyFermatPrimes ↔ {p : ℕ | IsFermatPrime p}.Infinite :=
  Iff.rfl

/-- Quantifier characterization of `Nat.InfinitelyManyFermatPrimes`: for every bound `N`, there
exists a Fermat prime `p ≥ N`. -/
theorem infinitelyManyFermatPrimes_iff_forall_exists_ge :
    InfinitelyManyFermatPrimes ↔ ∀ N : ℕ, ∃ p ≥ N, IsFermatPrime p := by
  rw [infinitelyManyFermatPrimes_iff, Set.infinite_iff_exists_gt]
  refine ⟨fun h N ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨p, hp, hlt⟩ := h N
    exact ⟨p, hlt.le, hp⟩
  · obtain ⟨p, hge, hp⟩ := h (a + 1)
    exact ⟨p, hp, by omega⟩

/-- If the set of Fermat primes is finite, then `Nat.InfinitelyManyFermatPrimes` is false. -/
theorem not_infinitelyManyFermatPrimes_of_finite
    (h : {p : ℕ | IsFermatPrime p}.Finite) : ¬ InfinitelyManyFermatPrimes := by
  rw [infinitelyManyFermatPrimes_iff]
  exact h.not_infinite

/-! ### 2. Divisibility and Euler's Congruence for Fermat Numbers -/

/-- For every `a : ℕ` and every odd `m : ℕ`, `2 ^ a + 1` divides `2 ^ (a * m) + 1`. -/
theorem two_pow_add_one_dvd_two_pow_mul_add_one {a m : ℕ} (hm : Odd m) :
    2 ^ a + 1 ∣ 2 ^ (a * m) + 1 := by
  rw [pow_mul]
  have hz : (((2 ^ a) ^ m + 1 : ℕ) : ZMod (2 ^ a + 1)) = 0 := by
    have ha : ((2 ^ a : ℕ) : ZMod (2 ^ a + 1)) = -1 := by
      have h0 : (((2 ^ a : ℕ) + (1 : ℕ) : ℕ) : ZMod (2 ^ a + 1)) = 0 :=
        ZMod.natCast_self (2 ^ a + 1)
      rw [Nat.cast_add, Nat.cast_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ha, hm.neg_one_pow, neg_add_cancel]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

/-- If `n ≥ 1` is not a power of `2`, then `2 ^ n + 1` admits a proper divisor of the form
`2 ^ (2 ^ k) + 1`, and when `n` is even we have `1 ≤ k` (so `4 ≤ 2 ^ (2 ^ k)`). -/
theorem exists_two_pow_add_one_dvd_of_not_two_pow {n : ℕ} (hn : 1 ≤ n)
    (hnot : ∀ k : ℕ, n ≠ 2 ^ k) :
    ∃ k : ℕ, 2 ^ (2 ^ k) + 1 ∣ 2 ^ n + 1 ∧ 2 ^ (2 ^ k) + 1 < 2 ^ n + 1 ∧
      (Even n → 1 ≤ k) := by
  obtain ⟨k, m, hm_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hm_ne1 : m ≠ 1 := fun hm1 ↦ hnot k (by rw [hn_eq, hm1, mul_one])
  have hm3 : 3 ≤ m := by
    rcases hm_odd with ⟨r, rfl⟩
    omega
  refine ⟨k, ?_, ?_, fun heven ↦ ?_⟩
  · rw [hn_eq]
    exact two_pow_add_one_dvd_two_pow_mul_add_one hm_odd
  · have ha2 : 2 ≤ 2 ^ (2 ^ k) :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) Nat.one_le_two_pow)
    have hpow_lt : 2 ^ (2 ^ k) < (2 ^ (2 ^ k)) ^ m := by
      calc
        2 ^ (2 ^ k) = (2 ^ (2 ^ k)) ^ 1 := (pow_one _).symm
        _ < (2 ^ (2 ^ k)) ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hn_eq, pow_mul]
    omega
  · by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, pow_zero, one_mul] at hn_eq
    exact Nat.not_odd_iff_even.mpr heven (hn_eq ▸ hm_odd)

/-- **Euler's Fermat-number congruence.** For any `k : ℕ`, if `p` is a prime dividing
`2 ^ (2 ^ k) + 1`, then `p % 2 ^ (k + 1) = 1`. -/
theorem mod_eq_one_of_prime_dvd_two_pow_pow_add_one {k p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ 2 ^ (2 ^ k) + 1) :
    p % 2 ^ (k + 1) = 1 := by
  -- Step 1: Establish `p ≠ 2` (so `3 ≤ p` and `(2 : ZMod p) ≠ 0`).
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    exact absurd ((Nat.dvd_add_right h2).mp hdvd) (by decide)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hfact : Fact p.Prime := ⟨hp⟩
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  -- Step 2: Show `2 ^ (2 ^ k) = -1` in `ZMod p`, forcing `orderOf (2 : ZMod p) = 2 ^ (k + 1)`.
  have hpow_neg : (2 : ZMod p) ^ (2 ^ k) = -1 := by
    have hz : ((2 ^ (2 ^ k) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hpow_one : (2 : ZMod p) ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow_neg]
    norm_num
  have hpow_ne_one : (2 : ZMod p) ^ (2 ^ k) ≠ 1 := by
    rw [hpow_neg]
    intro hneg
    have h2_eq0 : ((2 : ℕ) : ZMod p) = 0 := by
      calc
        ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
        _ = -1 + 1 := by rw [hneg]
        _ = 0 := neg_add_cancel 1
    exact h2_ne0 (by simpa using h2_eq0)
  have hord_dvd : orderOf (2 : ZMod p) ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hpow_one
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj_eq_k1 : j = k + 1 := by
    by_contra hj_ne
    have hjk : j ≤ k := by omega
    have hdvd_k : orderOf (2 : ZMod p) ∣ 2 ^ k := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow 2 hjk
    exact hpow_ne_one (orderOf_dvd_iff_pow_eq_one.mp hdvd_k)
  have hord_eq : orderOf (2 : ZMod p) = 2 ^ (k + 1) := hj_eq.trans (by rw [hj_eq_k1])
  -- Step 3: Conclude `2 ^ (k + 1) ∣ p - 1` by Fermat's little theorem.
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hdvd_p1 : 2 ^ (k + 1) ∣ p - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hflt
  obtain ⟨q, hq⟩ := hdvd_p1
  have h1_lt_pow : 1 < 2 ^ (k + 1) := by
    simp
  have hp_eq : p = 2 ^ (k + 1) * q + 1 := by omega
  rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h1_lt_pow]

/-! ### 3. Concrete Fermat Prime and Composite Witnesses -/

/-- Positive witness: `257 = 2 ^ 8 + 1` is a Fermat prime. -/
theorem isFermatPrime_two_hundred_fifty_seven : IsFermatPrime 257 :=
  ⟨by norm_num, 8, by decide, by decide⟩

/-- Positive witness: `65537 = 2 ^ 16 + 1` is a Fermat prime. -/
theorem isFermatPrime_sixty_five_thousand_five_hundred_thirty_seven : IsFermatPrime 65537 :=
  ⟨by norm_num, 16, by decide, by decide⟩

/-- Negative witness (Euler, 1732): `2 ^ 2 ^ 5 + 1 = 4294967297` is divisible by `641` and
therefore is not a Fermat prime. -/
theorem not_isFermatPrime_fermatFive : ¬ IsFermatPrime (2 ^ 2 ^ 5 + 1) := by
  rintro ⟨hp, -⟩
  have hdvd : 641 ∣ 2 ^ 2 ^ 5 + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    norm_num
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
  · omega
  · have : 641 < 2 ^ 2 ^ 5 + 1 := by norm_num
    omega

end Nat
