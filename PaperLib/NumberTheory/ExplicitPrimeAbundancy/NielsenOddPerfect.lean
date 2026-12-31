module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddAbundancy

import Mathlib.Data.Nat.Prime.Nth

/-!
# Nielsen's Odd Perfect Prime-Factor Megatheorem and Structural Consequences

This module registers Pace P. Nielsen's prime-factor lower bound $\omega(n) \ge 10$ for odd
perfect numbers (Nielsen 2015, *Math. Comp.* **84**, no. 295, 2549–2567,
DOI: `10.1090/S0025-5718-2015-02941-X`) as the canonical `PaperLib` megatheorem
`Nat.nielsenOddPerfectPrimeFactorBound`, together with:

1. **Base-case witnesses and hypothesis-sharpness counterexamples** (unmarked, proved under
   standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` with zero megatheorem axioms):
   lower bounds $\omega(n) \ge 3$, $\omega(m) \ge 2$, and $15 \le m$ (so $1 < m$) for odd perfect
   numbers $n = q^e m^2$, nonexistence of odd perfect numbers below $945$, the even perfect
   counterexamples $6 = 2 \cdot 3$ and $28 = 2^2 \cdot 7$ ($\omega(n) = 2 < 10$) proving necessity
   of the oddness hypothesis, and the odd abundant counterexample $945 = 3^3 \cdot 5 \cdot 7$
   ($I(945) = 128 / 63 \ge 2$, $\omega(945) = 3 < 10$) proving necessity of perfection $I(n) = 2$
   rather than $I(n) \ge 2$.
2. **Canonical megatheorem pillar**: `Nat.nielsenOddPerfectPrimeFactorBound` asserting
   `Nat.NielsenOddPerfectPrimeFactorBound`.
3. **Unconditional structural corollaries** (all tagged `@[megatheorem_corollary]`): discharging
   the conditional bound in `PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddAbundancy` to
   yield $10 \le \omega(n)$, `Nat.HasOddAbundancyPrimeFactorsLowerBound 2 k` for $k \le 10$,
   $9 \le \omega(m)$ for the square base $m$, radical and magnitude bounds
   $100{,}280{,}245{,}065 \le \mathrm{rad}(n) \le n$ and
   $3{,}234{,}846{,}615 \le \mathrm{rad}(m) \le m$, the cardinality trichotomy at $\omega(n) = 10$,
   and the $q$-coprime prime-power component subsets of size $\ge 4$ and $= 4$ when $e = 5$.

## Main results

- `Nat.three_le_card_primeFactors_of_odd_perfect`,
  `Nat.two_le_card_primeFactors_base_of_odd_perfect`,
  `Nat.fifteen_le_base_of_odd_perfect`,
  `Nat.one_lt_base_of_odd_perfect`,
  `Nat.not_odd_perfect_of_lt_nine_hundred_forty_five`,
  `Nat.perfect_six_card_primeFactors_eq_two`,
  `Nat.perfect_twenty_eight_card_primeFactors_eq_two`,
  `Nat.exists_perfect_card_primeFactors_lt_ten`,
  `Nat.not_forall_perfect_ten_le_card_primeFactors`,
  `Nat.exists_odd_two_le_abundancyIndex_card_primeFactors_lt_ten`,
  `Nat.not_forall_odd_two_le_abundancyIndex_ten_le_card_primeFactors`
- `Nat.nielsenOddPerfectPrimeFactorBound`
- `Nat.ten_le_card_primeFactors_of_odd_perfect`,
  `Nat.hasOddAbundancyPrimeFactorsLowerBound_two_of_le_ten`,
  `Nat.ten_le_cardDistinctFactors_of_odd_perfect`,
  `Nat.not_perfect_of_odd_of_card_primeFactors_lt_ten`,
  `Nat.nine_le_card_primeFactors_base_of_odd_perfect`,
  `Nat.prod_first_ten_odd_primes_le_radical_of_odd_perfect`,
  `Nat.le_radical_of_odd_perfect`,
  `Nat.prod_first_ten_odd_primes_le_of_odd_perfect`,
  `Nat.le_of_odd_perfect`,
  `Nat.prod_first_nine_odd_primes_le_radical_base_of_odd_perfect`,
  `Nat.le_radical_base_of_odd_perfect`,
  `Nat.prod_first_nine_odd_primes_le_base_of_odd_perfect`,
  `Nat.le_base_of_odd_perfect`,
  `Nat.card_primeFactors_eq_ten_of_odd_perfect`,
  `Nat.eleven_le_card_primeFactors_of_odd_perfect_of_ne_ten`,
  `Nat.exists_finset_card_ge_four_not_dvd_sigma_of_odd_perfect_pow_five`,
  `Nat.exists_finset_card_eq_four_not_dvd_sigma_of_odd_perfect_pow_five`

## References

- Pace P. Nielsen (2015), *Odd perfect numbers, Diophantine equations, and upper bounds*,
  *Math. Comp.* **84**, no. 295, 2549–2567 (DOI: `10.1090/S0025-5718-2015-02941-X`).
- R. P. Brent, G. L. Cohen, and H. J. J. te Riele (1991), *Improved techniques for lower bounds
  for odd perfect numbers*, *Math. Comp.* **57**, no. 196, 857–868
  (DOI: `10.1090/S0025-5718-1991-1094940-3`).
- P. Hagis, Jr. (1980), *Outline of a proof that every odd perfect number has at least eight prime
  factors*, *Math. Comp.* **35**, no. 151, 1027–1032 (DOI: `10.1090/S0025-5718-1980-0572873-9`).
- G. H. Hardy and E. M. Wright (2008), *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press (DOI: `10.1093/oso/9780199219858.001.0001`).
- T. M. Apostol (1976), *Introduction to Analytic Number Theory*, Springer
  (DOI: `10.1007/978-3-662-28579-4`).
-/

public section

namespace Nat

open Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.sigma ArithmeticFunction.omega

/-! ### 1. Base-Case Witnesses and Hypothesis-Sharpness Counterexamples -/

section StandardAxiomsWitnesses

/-- Unconditional base case under standard Lean axioms: every odd perfect number has at least $3$
distinct prime factors. -/
theorem three_le_card_primeFactors_of_odd_perfect {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    3 ≤ n.primeFactors.card :=
  three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge

/-- Unconditional base case under standard Lean axioms for the Euler square part: in $n = q^e m^2$
for an odd perfect number with $q$ prime, $e \ge 1$, and $\gcd(q, m) = 1$, the base $m$ has at
least $2$ distinct prime factors. -/
theorem two_le_card_primeFactors_base_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    2 ≤ m.primeFactors.card :=
  hasOddAbundancyPrimeFactorsLowerBound_two_three.le_card_primeFactors_base_of_perfect
    hp ho hq hcop (by omega) hn

/-- Unconditional magnitude base case under standard Lean axioms for the Euler square part: in
$n = q^e m^2$ for an odd perfect number with $q$ prime, $e \ge 1$, and $\gcd(q, m) = 1$, one has
$15 \le m$. -/
theorem fifteen_le_base_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    15 ≤ m := by
  have hm_odd : Odd m := odd_of_odd_eq_pow_mul_sq ho hn
  have h2 : 2 ≤ m.primeFactors.card :=
    two_le_card_primeFactors_base_of_odd_perfect ho hp hn hq he hcop
  have hrad : (∏ j ∈ Finset.range 2, Nat.nth Nat.Prime (j + 1)) ≤ radical m :=
    prod_nth_prime_succ_le_radical_of_odd hm_odd h2
  have heval : (∏ j ∈ Finset.range 2, Nat.nth Nat.Prime (j + 1)) = 15 := by
    simp [Finset.prod_range_succ]
  exact (heval ▸ hrad).trans (radical_le_self_iff.mpr hm_odd.pos.ne')

/-- In $n = q^e m^2$ for an odd perfect number with $q$ prime, $e \ge 1$, and $\gcd(q, m) = 1$,
the square base satisfies $1 < m$. -/
theorem one_lt_base_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    1 < m :=
  (by decide : 1 < 15).trans_le (fifteen_le_base_of_odd_perfect ho hp hn hq he hcop)

/-- Unconditional base case under standard Lean axioms: no natural number $n < 945$ is both odd
and perfect. -/
theorem not_odd_perfect_of_lt_nine_hundred_forty_five {n : ℕ} (hlt : n < 945) :
    ¬ (Odd n ∧ n.Perfect) :=
  fun ⟨ho, hp⟩ ↦ (nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex ho
    hp.abundancyIndex_eq_two.ge).not_gt hlt

/-- The even perfect number $6 = 2 \cdot 3$ is perfect and has exactly $2$ distinct prime
factors. -/
theorem perfect_six_card_primeFactors_eq_two :
    (6 : ℕ).Perfect ∧ (6 : ℕ).primeFactors.card = 2 := by
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by decide, primeFactors_mul (by decide) (by decide),
      prime_two.primeFactors, prime_three.primeFactors]
    ext x
    simp only [mem_union, mem_singleton, mem_insert]
  refine ⟨(perfect_iff_sum_divisors_eq_two_mul (by decide)).mpr (by decide), ?_⟩
  rw [hpf]
  decide

/-- The even perfect number $28 = 2^2 \cdot 7$ is perfect and has exactly $2$ distinct prime
factors. -/
theorem perfect_twenty_eight_card_primeFactors_eq_two :
    (28 : ℕ).Perfect ∧ (28 : ℕ).primeFactors.card = 2 := by
  have hpf : (28 : ℕ).primeFactors = {2, 7} := by
    rw [show (28 : ℕ) = 2 ^ 2 * 7 by decide, primeFactors_mul (by decide) (by decide),
      primeFactors_prime_pow (by decide) prime_two, prime_seven.primeFactors]
    ext x
    simp only [mem_union, mem_singleton, mem_insert]
  refine ⟨(perfect_iff_sum_divisors_eq_two_mul (by decide)).mpr (by decide), ?_⟩
  rw [hpf]
  decide

/-- Hypothesis-sharpness witness: there exists a perfect number with fewer than $10$ distinct prime
factors (namely $28$), showing that the oddness hypothesis in Nielsen's bound is essential. -/
theorem exists_perfect_card_primeFactors_lt_ten :
    ∃ n : ℕ, n.Perfect ∧ n.primeFactors.card < 10 :=
  ⟨28, perfect_twenty_eight_card_primeFactors_eq_two.1, by
    rw [perfect_twenty_eight_card_primeFactors_eq_two.2]; decide⟩

/-- Hypothesis-sharpness counterexample: dropping `Odd n` from Nielsen's bound is false, as not
every perfect number has at least $10$ distinct prime factors. -/
theorem not_forall_perfect_ten_le_card_primeFactors :
    ¬ ∀ n : ℕ, n.Perfect → 10 ≤ n.primeFactors.card := fun h ↦ by
  obtain ⟨n, hp, hlt⟩ := exists_perfect_card_primeFactors_lt_ten
  exact (h n hp).not_gt hlt

/-- Hypothesis-sharpness witness: there exists an odd natural number $n$ with abundancy index
$2 \le I(n)$ and fewer than $10$ distinct prime factors (namely $945 = 3^3 \cdot 5 \cdot 7$),
showing that perfection $I(n) = 2$ cannot be weakened to $2 \le I(n)$ in Nielsen's bound. -/
theorem exists_odd_two_le_abundancyIndex_card_primeFactors_lt_ten :
    ∃ n : ℕ, Odd n ∧ 2 ≤ n.abundancyIndex ∧ n.primeFactors.card < 10 := by
  have hpf : (945 : ℕ).primeFactors = {3, 5, 7} := by
    rw [show (945 : ℕ) = 3 ^ 3 * (5 * 7) by decide, primeFactors_mul (by decide) (by decide),
      primeFactors_prime_pow (by decide) prime_three, primeFactors_mul (by decide) (by decide),
      prime_five.primeFactors, prime_seven.primeFactors]
    ext x
    simp only [mem_union, mem_singleton, mem_insert]
  refine ⟨945, ⟨472, rfl⟩, ?_, ?_⟩
  · rw [abundancyIndex_nine_hundred_forty_five]
    norm_num
  · rw [hpf]
    decide

/-- Hypothesis-sharpness counterexample: weakening `n.Perfect` to `2 ≤ n.abundancyIndex` in
Nielsen's bound is false, as not every odd integer with $2 \le I(n)$ has at least $10$ distinct
prime factors. -/
theorem not_forall_odd_two_le_abundancyIndex_ten_le_card_primeFactors :
    ¬ ∀ n : ℕ, Odd n → 2 ≤ n.abundancyIndex → 10 ≤ n.primeFactors.card := fun h ↦ by
  obtain ⟨n, ho, hab, hlt⟩ := exists_odd_two_le_abundancyIndex_card_primeFactors_lt_ten
  exact (h n ho hab).not_gt hlt

end StandardAxiomsWitnesses

/-! ### 2. Canonical Megatheorem Pillar -/

section NielsenMegatheorem

/-- **Nielsen's odd perfect prime-factor theorem** (Pace P. Nielsen, *Odd perfect numbers,
Diophantine equations, and upper bounds*, *Math. Comp.* **84** (2015), no. 295, 2549–2567,
DOI: `10.1090/S0025-5718-2015-02941-X`): every odd perfect number $n \in \mathbb{N}$ has at least
$10$ distinct prime factors, i.e., $10 \le \lvert n.\mathrm{primeFactors} \rvert$.

Registered as a published peer-reviewed literature megatheorem asserting
`Nat.NielsenOddPerfectPrimeFactorBound`
(`∀ n : ℕ, Odd n → n.Perfect → 10 ≤ n.primeFactors.card`). -/
megatheorem nielsenOddPerfectPrimeFactorBound : NielsenOddPerfectPrimeFactorBound

end NielsenMegatheorem

/-! ### 3. Unconditional Standard Corollaries -/

section NielsenCorollaries

/-- Every odd perfect number has at least $10$ distinct prime factors. -/
@[megatheorem_corollary]
theorem ten_le_card_primeFactors_of_odd_perfect {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    10 ≤ n.primeFactors.card :=
  nielsenOddPerfectPrimeFactorBound n ho hp

/-- The fixed-abundancy odd prime-factor lower bound `Nat.HasOddAbundancyPrimeFactorsLowerBound 2 k`
holds for every threshold $k \le 10$. -/
@[megatheorem_corollary]
theorem hasOddAbundancyPrimeFactorsLowerBound_two_of_le_ten {k : ℕ} (hk : k ≤ 10) :
    HasOddAbundancyPrimeFactorsLowerBound 2 k :=
  hasOddAbundancyPrimeFactorsLowerBound_of_nielsen nielsenOddPerfectPrimeFactorBound hk

/-- Every odd perfect number satisfies $10 \le \omega(n)$. -/
@[megatheorem_corollary]
theorem ten_le_cardDistinctFactors_of_odd_perfect {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    10 ≤ ω n :=
  ten_le_cardDistinctFactors_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp

/-- No odd natural number with fewer than $10$ distinct prime factors is perfect. -/
@[megatheorem_corollary]
theorem not_perfect_of_odd_of_card_primeFactors_lt_ten {n : ℕ} (ho : Odd n)
    (hlt : n.primeFactors.card < 10) : ¬ n.Perfect :=
  not_perfect_of_odd_of_card_primeFactors_lt_ten_of_nielsen
    nielsenOddPerfectPrimeFactorBound ho hlt

/-- In $n = q^e m^2$ for an odd perfect number with $q$ prime, $e \ge 1$, and $\gcd(q, m) = 1$,
the square base $m$ has at least $9$ distinct prime factors. -/
@[megatheorem_corollary]
theorem nine_le_card_primeFactors_base_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    9 ≤ m.primeFactors.card :=
  nine_le_card_primeFactors_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp hn hq he hcop

/-- Factored radical lower bound for odd perfect numbers: the product of the first ten odd primes
is at most $\mathrm{rad}(n)$. -/
@[megatheorem_corollary]
theorem prod_first_ten_odd_primes_le_radical_of_odd_perfect {n : ℕ}
    (ho : Odd n) (hp : n.Perfect) :
    3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 ≤ radical n :=
  prod_first_ten_odd_primes_le_radical_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp

/-- Decimal radical lower bound $100{,}280{,}245{,}065 \le \mathrm{rad}(n)$ for odd perfect
numbers. -/
@[megatheorem_corollary]
theorem le_radical_of_odd_perfect {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    100280245065 ≤ radical n :=
  le_radical_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp

/-- Factored magnitude lower bound for odd perfect numbers: the product of the first ten odd primes
is at most $n$. -/
@[megatheorem_corollary]
theorem prod_first_ten_odd_primes_le_of_odd_perfect {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 ≤ n :=
  prod_first_ten_odd_primes_le_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp

/-- Decimal magnitude lower bound $100{,}280{,}245{,}065 \le n$ for odd perfect numbers. -/
@[megatheorem_corollary]
theorem le_of_odd_perfect {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    100280245065 ≤ n :=
  le_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp

/-- Factored radical lower bound on the square base $m$ in $n = q^e m^2$ for an odd perfect number
with $q$ prime, $e \ge 1$, and $\gcd(q, m) = 1$. -/
@[megatheorem_corollary]
theorem prod_first_nine_odd_primes_le_radical_base_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 ≤ radical m :=
  prod_first_nine_odd_primes_le_radical_base_of_nielsen
    nielsenOddPerfectPrimeFactorBound ho hp hn hq he hcop

/-- Decimal radical lower bound $3{,}234{,}846{,}615 \le \mathrm{rad}(m)$ on the square base $m$
in $n = q^e m^2$ for an odd perfect number. -/
@[megatheorem_corollary]
theorem le_radical_base_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    3234846615 ≤ radical m :=
  le_radical_base_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp hn hq he hcop

/-- Factored magnitude lower bound on the square base $m$ in $n = q^e m^2$ for an odd perfect
number with $q$ prime, $e \ge 1$, and $\gcd(q, m) = 1$. -/
@[megatheorem_corollary]
theorem prod_first_nine_odd_primes_le_base_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 ≤ m :=
  prod_first_nine_odd_primes_le_base_of_nielsen
    nielsenOddPerfectPrimeFactorBound ho hp hn hq he hcop

/-- Decimal magnitude lower bound $3{,}234{,}846{,}615 \le m$ on the square base $m$ in
$n = q^e m^2$ for an odd perfect number. -/
@[megatheorem_corollary]
theorem le_base_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    3234846615 ≤ m :=
  le_base_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp hn hq he hcop

/-- Any odd perfect number with at most $10$ distinct prime factors has exactly $10$ distinct prime
factors. -/
@[megatheorem_corollary]
theorem card_primeFactors_eq_ten_of_odd_perfect {n : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hle : n.primeFactors.card ≤ 10) : n.primeFactors.card = 10 :=
  card_primeFactors_eq_ten_of_nielsen nielsenOddPerfectPrimeFactorBound ho hp hle

/-- Any odd perfect number with $\omega(n) \ne 10$ has at least $11$ distinct prime factors. -/
@[megatheorem_corollary]
theorem eleven_le_card_primeFactors_of_odd_perfect_of_ne_ten {n : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hne : n.primeFactors.card ≠ 10) :
    11 ≤ n.primeFactors.card :=
  eleven_le_card_primeFactors_of_nielsen_of_ne_ten nielsenOddPerfectPrimeFactorBound ho hp hne

/-- For an odd perfect number $n = q^5 m^2$ with $q$ prime and $\gcd(q, m) = 1$, there exists a
subset $S \subseteq m.\mathrm{primeFactors}$ of cardinality at least $4$ whose prime-power divisor
sums are not divisible by $q$, with $q^5 \mid \sigma_1(m^2 / \prod_{p \in S} p^{2 v_p(m)})$ and
$q^5 \prod_{p \in S} p^{2 v_p(m)} < 2 m^2$. -/
@[megatheorem_corollary]
theorem exists_finset_card_ge_four_not_dvd_sigma_of_odd_perfect_pow_five {n q m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ 5 * m ^ 2)
    (hq : q.Prime) (hcop : q.Coprime m) :
    ∃ S ⊆ m.primeFactors, 4 ≤ S.card ∧
      (∀ p ∈ S, ¬ q ∣ σ 1 (p ^ (2 * m.factorization p))) ∧
      q ^ 5 ∣ σ 1 (m ^ 2 / ∏ p ∈ S, p ^ (2 * m.factorization p)) ∧
      q ^ 5 * (∏ p ∈ S, p ^ (2 * m.factorization p)) < 2 * m ^ 2 :=
  exists_finset_card_ge_four_not_dvd_sigma_of_nielsen
    nielsenOddPerfectPrimeFactorBound ho hp hn hq hcop

/-- Four-element specialization of
`Nat.exists_finset_card_ge_four_not_dvd_sigma_of_odd_perfect_pow_five`: for an odd perfect number
$n = q^5 m^2$ with $q$ prime and $\gcd(q, m) = 1$, there exists a $4$-element subset
$T \subseteq m.\mathrm{primeFactors}$ whose prime-power divisor sums are not divisible by $q$,
with $q^5 \mid \sigma_1(m^2 / \prod_{p \in T} p^{2 v_p(m)})$ and
$q^5 \prod_{p \in T} p^{2 v_p(m)} < 2 m^2$. -/
@[megatheorem_corollary]
theorem exists_finset_card_eq_four_not_dvd_sigma_of_odd_perfect_pow_five {n q m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ 5 * m ^ 2)
    (hq : q.Prime) (hcop : q.Coprime m) :
    ∃ T ⊆ m.primeFactors, T.card = 4 ∧
      (∀ p ∈ T, ¬ q ∣ σ 1 (p ^ (2 * m.factorization p))) ∧
      q ^ 5 ∣ σ 1 (m ^ 2 / ∏ p ∈ T, p ^ (2 * m.factorization p)) ∧
      q ^ 5 * (∏ p ∈ T, p ^ (2 * m.factorization p)) < 2 * m ^ 2 :=
  exists_finset_card_eq_four_not_dvd_sigma_of_nielsen
    nielsenOddPerfectPrimeFactorBound ho hp hn hq hcop

end NielsenCorollaries

end Nat
