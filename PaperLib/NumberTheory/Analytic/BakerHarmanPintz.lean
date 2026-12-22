module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Analytic.ShortIntervalDensity

import PaperLib.NumberTheory.Sieve.ShortIntervalPrimes

/-!
# Forward-Interval Baker--Harman--Pintz Consequences at $\theta = 21 / 40$

This module bridges the canonical Baker--Harman--Pintz short-interval prime density megatheorem
`PaperLib.Nat.baker_harman_pintz_short_interval_primes`
(`PaperLib.NumberTheory.Sieve.ShortIntervalPrimes`) to
`Nat.HasShortIntervalPrimeDensity (21 / 40)` and derives forward-interval prime-count,
Chebyshev $\vartheta$, and prime-existence corollaries at exponent $21 / 40$.

## Main declarations

- `Nat.hasShortIntervalPrimeDensity_twentyOne_fortieths`: `@[megatheorem_corollary]` establishing
  `Nat.HasShortIntervalPrimeDensity (21 / 40)` from
  `PaperLib.Nat.baker_harman_pintz_short_interval_primes`.
- `Nat.exists_card_primes_Ioc_add_rpow_twentyOne_fortieths`,
  `Nat.exists_sum_log_primes_Ioc_add_rpow_twentyOne_fortieths`,
  `Nat.exists_prime_gt_and_le_add_rpow_twentyOne_fortieths`: `@[megatheorem_corollary]`
  forward-interval prime density, Chebyshev $\vartheta$ lower bound, and prime existence at
  $\theta = 21 / 40$.

## References

* I. Bochkov, R. Romanov, *On zeroes and poles of Helson zeta functions*, arXiv:2106.15949
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-- Short-interval prime lower-bound density at $\theta = 21 / 40$, deduced directly from the
Baker--Harman--Pintz megatheorem `PaperLib.Nat.baker_harman_pintz_short_interval_primes`. -/
@[megatheorem_corollary]
theorem hasShortIntervalPrimeDensity_twentyOne_fortieths :
    HasShortIntervalPrimeDensity (21 / 40) := by
  rw [hasShortIntervalPrimeDensity_iff]
  obtain ⟨c, hc, X₀, hX₀, hbhp⟩ := PaperLib.Nat.baker_harman_pintz_short_interval_primes
  refine ⟨c, hc, X₀, hX₀, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_two (hX₀.trans hx)
  have hrpow_pos : 0 < x ^ ((21 : ℝ) / 40) := Real.rpow_pos_of_pos hx_pos _
  have hle_x : x - x ^ ((21 : ℝ) / 40) ≤ x := by linarith
  have hfloor_le : ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hle_x
  have hcard : ((Finset.Ioc ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ ⌊x⌋₊).filter Nat.Prime).card =
      Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ :=
    card_primes_Ioc_eq_primeCounting_sub hfloor_le
  have hmono : Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ ≤ Nat.primeCounting ⌊x⌋₊ :=
    Nat.monotone_primeCounting hfloor_le
  have hcast :
      (((Finset.Ioc ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) =
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ : ℝ) := by
    rw [hcard, Nat.cast_sub hmono]
  rw [hcast, ← mul_div_assoc]
  exact hbhp x hx

/-- Forward-interval prime-count density at $\theta = 21 / 40$: there exist $c > 0$ and $X_0 \ge 2$
such that for all $x \ge X_0$, the interval $(\lfloor x \rfloor_+, \lfloor x + x^{21/40}
\rfloor_+]$ contains at least $c \, x^{21/40} / \log x$ primes. -/
@[megatheorem_corollary]
theorem exists_card_primes_Ioc_add_rpow_twentyOne_fortieths :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * (x ^ (21 / 40 : ℝ) / Real.log x) ≤
        (((Finset.Ioc ⌊x⌋₊ ⌊x + x ^ (21 / 40 : ℝ)⌋₊).filter Nat.Prime).card : ℝ) :=
  exists_card_primes_Ioc_add_rpow_ge_of_hasDensity (by norm_num) (by norm_num)
    hasShortIntervalPrimeDensity_twentyOne_fortieths

/-- Forward-interval Chebyshev $\vartheta$ lower bound at $\theta = 21 / 40$: there exist
$c > 0$ and $X_0 \ge 2$ such that for all $x \ge X_0$,
$\sum_{p \in (\lfloor x \rfloor_+, \lfloor x + x^{21/40} \rfloor_+]} \log p \ge c \, x^{21/40}$. -/
@[megatheorem_corollary]
theorem exists_sum_log_primes_Ioc_add_rpow_twentyOne_fortieths :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * x ^ (21 / 40 : ℝ) ≤
        ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + x ^ (21 / 40 : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
  exists_sum_log_primes_Ioc_add_rpow_ge_of_hasDensity (by norm_num) (by norm_num)
    hasShortIntervalPrimeDensity_twentyOne_fortieths

/-- Eventual prime existence in $(x, x + x^{21/40}]$: there exists $X_0 \ge 2$ such that for every
$x \ge X_0$, there is a prime $p$ with $x < p \le x + x^{21/40}$. -/
@[megatheorem_corollary]
theorem exists_prime_gt_and_le_add_rpow_twentyOne_fortieths :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (21 / 40 : ℝ) :=
  exists_prime_gt_and_le_add_rpow_of_hasDensity (by norm_num) (by norm_num)
    hasShortIntervalPrimeDensity_twentyOne_fortieths

end Nat
