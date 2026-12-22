module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import PaperLib.NumberTheory.Harmonic.OddZetaBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Euler Special Prime, Classical Exclusions, Suryanarayana Bounds, and Reciprocal Sums

Structural and analytic infrastructure for odd perfect numbers and odd integers satisfying
$\sigma_1(n) \equiv 2 \pmod 4$, built on `AbundancyEulerProduct` and `Harmonic.OddZetaBound`:
* coprime divisibility combinators, `Nat.abundancyIndex` perfect/abundant characterizations,
  radical-invariant optimality of `Nat.abundancyEulerProd`, and concrete abundant witnesses;
* `Nat.eulerSpecialPrime` and the generalized Euler factorization theorem: every odd integer $n$
  with $\sigma_1(n) \equiv 2 \pmod 4$ factors as $n = q^e m^2$ with $q$ prime, $\gcd(q, m) = 1$,
  $m$ odd, $q \equiv e \equiv 1 \pmod 4$, and $q$ uniquely recovered by `Nat.eulerSpecialPrime`;
* classical divisibility exclusions: $105 \nmid n$ and $2145 = 3 \cdot 5 \cdot 11 \cdot 13 \nmid n$
  for every odd perfect number $n$;
* Suryanarayana's ratio lemma (`Nat.abundancyEulerProd_div_abundancyIndex_le_of_even_erase`),
  finite cube-Euler product bounds against canonical `Harmonic.oddZeta 3` and `(riemannZeta 3).re`
  via Mathlib's `riemannZeta_eulerProduct`, and Suryanarayana's four
  $\gcd(15, n) \in \{1, 3, 5, 15\}$ exact rational-multiple and $6$-decimal upper bounds on $H(n)$;
* Perisastri (1958) and Cohen (1978) reciprocal-sum bounds: $1 / 2 < T(n)$ for all non-deficient
  and perfect numbers, and $T(n) < \log 2 < 2 \log(\pi / 2)$ ($T(n) < 0.693148$) for odd perfect
  numbers.

## Main declarations

- Helpers & witnesses: `Nat.coprime_dvd_mul_three` / `_four` / `_five`, `Nat.gcd_fifteen_mem`,
  `Nat.abundancyEulerProd_le_of_forall_primeFactors_eq`,
  `Nat.two_le_abundancyIndex_iff_perfect_or_abundant`, `Nat.Perfect.not_dvd_of_abundant`,
  `Nat.Perfect.eq_of_dvd_of_two_le_abundancyIndex`,
  `Nat.abundant_three_pow_four_mul_five_sq_mul_eleven_sq`, and Suryanarayana abundant witnesses.
- Euler special prime: `Nat.eulerSpecialPrime` (with `_def`, `_zero`, `_one`, `Prime`, `_45`),
  `Nat.exists_prime_pow_mul_sq_of_odd_of_sigma_one_mod_four_eq_two`,
  `Nat.eulerSpecialPrime_eq_of_odd_factorization`, `Nat.Perfect.sigma_one_mod_four_eq_two_of_odd`,
  `Nat.Perfect.eq_eulerSpecialPrime_iff`, `Nat.Perfect.odd_dvd_of_factorization_eq_two`,
  `Nat.Perfect.add_one_dvd_two_mul_of_odd_factorization`,
  `Nat.Perfect.minFac_le_add_one_div_two_of_odd_factorization`,
  `Nat.Perfect.sigma_one_sq_lt_two_mul_sq_of_eq_prime_pow_mul_sq`.
- Exclusions: `Nat.Perfect.not_one_hundred_five_dvd_of_odd`,
  `Nat.Perfect.not_two_thousand_one_hundred_forty_five_dvd_of_odd`.
- Suryanarayana bounds: `Nat.abundancyEulerProd_div_abundancyIndex_le_of_even_erase`,
  `Nat.prod_cube_div_cube_sub_one_le_riemannZeta_three_re` / `_oddZeta_three` /
  `_mul_riemannZeta_three_re`, exact rational-multiple and decimal bounds for
  $\gcd(15, n) \in \{1, 3, 5, 15\}$, and `Nat.Perfect.abundancyEulerProd_lt_of_odd`.
- Perisastri & Cohen bounds: `Nat.one_div_two_lt_primeRecipSum_of_two_le_abundancyIndex`,
  `Nat.Perfect.one_div_two_lt_primeRecipSum`, `Nat.Perfect.primeRecipSum_lt_log_two_of_odd`,
  `Nat.Perfect.primeRecipSum_lt_two_mul_log_pi_div_two_of_odd`,
  `Nat.Perfect.primeRecipSum_lt_of_odd`.

## References

* Joshua Zelinsky, *The sum of the reciprocals of the prime divisors of an odd perfect or odd
  primitive non-deficient number*, arXiv:2402.14234 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset Filter
open scoped ArithmeticFunction.sigma Topology

section SmallDivisibilityAndAbundancyHelpers

/-- Right-associated ternary coprime divisibility combinator. -/
theorem coprime_dvd_mul_three {a b c n : ℕ} (hab : a.Coprime (b * c)) (hbc : b.Coprime c)
    (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) : a * (b * c) ∣ n :=
  hab.mul_dvd_of_dvd_of_dvd ha (hbc.mul_dvd_of_dvd_of_dvd hb hc)

/-- Right-associated quaternary coprime divisibility combinator. -/
theorem coprime_dvd_mul_four {a b c d n : ℕ} (hab : a.Coprime (b * (c * d)))
    (hbc : b.Coprime (c * d)) (hcd : c.Coprime d)
    (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) (hd : d ∣ n) : a * (b * (c * d)) ∣ n :=
  hab.mul_dvd_of_dvd_of_dvd ha (coprime_dvd_mul_three hbc hcd hb hc hd)

/-- Right-associated quinary coprime divisibility combinator. -/
theorem coprime_dvd_mul_five {a b c d e n : ℕ} (hab : a.Coprime (b * (c * (d * e))))
    (hbc : b.Coprime (c * (d * e))) (hcd : c.Coprime (d * e)) (hde : d.Coprime e)
    (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) (hd : d ∣ n) (he : e ∣ n) :
    a * (b * (c * (d * e))) ∣ n :=
  hab.mul_dvd_of_dvd_of_dvd ha (coprime_dvd_mul_four hbc hcd hde hb hc hd he)

/-- For every natural number $n$, $\gcd(15, n) \in \{1, 3, 5, 15\}$. -/
theorem gcd_fifteen_mem (n : ℕ) : Nat.gcd 15 n ∈ ({1, 3, 5, 15} : Finset ℕ) := by
  have hdvd : Nat.gcd 15 n ∣ 15 := Nat.gcd_dvd_left 15 n
  have hle : Nat.gcd 15 n ≤ 15 := Nat.le_of_dvd (by decide) hdvd
  set g := Nat.gcd 15 n
  interval_cases g <;> simp_all

/-- Optimality of `Nat.abundancyEulerProd`: if $c$ bounds $I(m)$ across all $m \ge 1$ sharing
the prime factors of $n \ge 1$, then $H(n) \le c$. -/
theorem abundancyEulerProd_le_of_forall_primeFactors_eq {n : ℕ} {c : ℝ} (hn : 1 ≤ n)
    (h : ∀ m : ℕ, 1 ≤ m → m.primeFactors = n.primeFactors → (m.abundancyIndex : ℝ) ≤ c) :
    n.abundancyEulerProd ≤ c := by
  refine le_of_tendsto (tendsto_abundancyIndex_pow hn) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact h (n ^ k) (one_le_pow₀ hn) (primeFactors_pow n (by omega))

/-- A natural number satisfies $2 \le I(n)$ if and only if it is perfect or abundant. -/
theorem two_le_abundancyIndex_iff_perfect_or_abundant {n : ℕ} :
    2 ≤ n.abundancyIndex ↔ n.Perfect ∨ n.Abundant := by
  rw [perfect_iff_abundancyIndex_eq_two, abundant_iff_two_lt_abundancyIndex]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id, fun h ↦ h.elim Eq.ge le_of_lt⟩

/-- No abundant number divides a perfect number. -/
theorem Perfect.not_dvd_of_abundant {d n : ℕ} (hp : n.Perfect) (hab : d.Abundant) : ¬ d ∣ n := by
  intro hdvd
  have h2lt := abundant_iff_two_lt_abundancyIndex.mp hab
  have hle := abundancyIndex_le_of_dvd hp.2.ne' hdvd
  rw [hp.abundancyIndex_eq_two] at hle; linarith

/-- Any divisor $d \mid n$ of a perfect number $n$ with $2 \le I(d)$ equals $n$. -/
theorem Perfect.eq_of_dvd_of_two_le_abundancyIndex {d n : ℕ} (hp : n.Perfect) (hd : d ∣ n)
    (h2 : 2 ≤ d.abundancyIndex) : d = n := by
  by_contra hne
  have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hp.2 hd) hne
  exact ((not_deficient_iff_two_le_abundancyIndex (pos_of_two_le_abundancyIndex h2)).mpr h2)
    (hp.deficient_of_mem_properDivisors (mem_properDivisors.mpr ⟨hd, hd_lt⟩))

private lemma prime_13 : Nat.Prime 13 := by decide

private lemma prime_17 : Nat.Prime 17 := by decide

private lemma prime_19 : Nat.Prime 19 := by decide

private lemma prime_61 : Nat.Prime 61 := by decide

private lemma coprime_pow_of_ne {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ^ a).Coprime (q ^ b) :=
  ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hne ((prime_dvd_prime_iff_eq hp hq).mp hd)).pow a b)

private lemma prime_pow_dvd_mul_four {p₁ p₂ p₃ p₄ a₁ a₂ a₃ a₄ n : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄) (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄)
    (h34 : p₃ ≠ p₄) (d₁ : p₁ ^ a₁ ∣ n) (d₂ : p₂ ^ a₂ ∣ n) (d₃ : p₃ ^ a₃ ∣ n) (d₄ : p₄ ^ a₄ ∣ n) :
    p₁ ^ a₁ * (p₂ ^ a₂ * (p₃ ^ a₃ * p₄ ^ a₄)) ∣ n :=
  coprime_dvd_mul_four
    ((coprime_pow_of_ne hp₁ hp₂ h12).mul_right
      ((coprime_pow_of_ne hp₁ hp₃ h13).mul_right (coprime_pow_of_ne hp₁ hp₄ h14)))
    ((coprime_pow_of_ne hp₂ hp₃ h23).mul_right (coprime_pow_of_ne hp₂ hp₄ h24))
    (coprime_pow_of_ne hp₃ hp₄ h34) d₁ d₂ d₃ d₄

private lemma prime_pow_dvd_mul_five {p₁ p₂ p₃ p₄ p₅ a₁ a₂ a₃ a₄ a₅ n : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime) (hp₅ : p₅.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄) (h15 : p₁ ≠ p₅)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h25 : p₂ ≠ p₅) (h34 : p₃ ≠ p₄) (h35 : p₃ ≠ p₅)
    (h45 : p₄ ≠ p₅) (d₁ : p₁ ^ a₁ ∣ n) (d₂ : p₂ ^ a₂ ∣ n) (d₃ : p₃ ^ a₃ ∣ n)
    (d₄ : p₄ ^ a₄ ∣ n) (d₅ : p₅ ^ a₅ ∣ n) :
    p₁ ^ a₁ * (p₂ ^ a₂ * (p₃ ^ a₃ * (p₄ ^ a₄ * p₅ ^ a₅))) ∣ n :=
  coprime_dvd_mul_five
    ((coprime_pow_of_ne hp₁ hp₂ h12).mul_right ((coprime_pow_of_ne hp₁ hp₃ h13).mul_right
      ((coprime_pow_of_ne hp₁ hp₄ h14).mul_right (coprime_pow_of_ne hp₁ hp₅ h15))))
    ((coprime_pow_of_ne hp₂ hp₃ h23).mul_right
      ((coprime_pow_of_ne hp₂ hp₄ h24).mul_right (coprime_pow_of_ne hp₂ hp₅ h25)))
    ((coprime_pow_of_ne hp₃ hp₄ h34).mul_right (coprime_pow_of_ne hp₃ hp₅ h35))
    (coprime_pow_of_ne hp₄ hp₅ h45) d₁ d₂ d₃ d₄ d₅

private lemma abundant_prod_five {p₁ p₂ p₃ p₄ p₅ a₁ a₂ a₃ a₄ a₅ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime) (hp₅ : p₅.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄) (h15 : p₁ ≠ p₅)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h25 : p₂ ≠ p₅)
    (h34 : p₃ ≠ p₄) (h35 : p₃ ≠ p₅) (h45 : p₄ ≠ p₅)
    (hgt : 2 < (((p₁ : ℚ) ^ (a₁ + 1) - 1) / ((p₁ : ℚ) ^ a₁ * ((p₁ : ℚ) - 1))) *
      ((((p₂ : ℚ) ^ (a₂ + 1) - 1) / ((p₂ : ℚ) ^ a₂ * ((p₂ : ℚ) - 1))) *
      ((((p₃ : ℚ) ^ (a₃ + 1) - 1) / ((p₃ : ℚ) ^ a₃ * ((p₃ : ℚ) - 1))) *
      ((((p₄ : ℚ) ^ (a₄ + 1) - 1) / ((p₄ : ℚ) ^ a₄ * ((p₄ : ℚ) - 1))) *
      (((p₅ : ℚ) ^ (a₅ + 1) - 1) / ((p₅ : ℚ) ^ a₅ * ((p₅ : ℚ) - 1))))))) :
    (p₁ ^ a₁ * (p₂ ^ a₂ * (p₃ ^ a₃ * (p₄ ^ a₄ * p₅ ^ a₅)))).Abundant := by
  have c45 : (p₄ ^ a₄).Coprime (p₅ ^ a₅) := coprime_pow_of_ne hp₄ hp₅ h45
  have c345 : (p₃ ^ a₃).Coprime (p₄ ^ a₄ * p₅ ^ a₅) :=
    (coprime_pow_of_ne hp₃ hp₄ h34).mul_right (coprime_pow_of_ne hp₃ hp₅ h35)
  have c2345 : (p₂ ^ a₂).Coprime (p₃ ^ a₃ * (p₄ ^ a₄ * p₅ ^ a₅)) :=
    (coprime_pow_of_ne hp₂ hp₃ h23).mul_right
      ((coprime_pow_of_ne hp₂ hp₄ h24).mul_right (coprime_pow_of_ne hp₂ hp₅ h25))
  have c12345 : (p₁ ^ a₁).Coprime (p₂ ^ a₂ * (p₃ ^ a₃ * (p₄ ^ a₄ * p₅ ^ a₅))) :=
    (coprime_pow_of_ne hp₁ hp₂ h12).mul_right ((coprime_pow_of_ne hp₁ hp₃ h13).mul_right
      ((coprime_pow_of_ne hp₁ hp₄ h14).mul_right (coprime_pow_of_ne hp₁ hp₅ h15)))
  rw [abundant_iff_two_lt_abundancyIndex, c12345.abundancyIndex_mul, c2345.abundancyIndex_mul,
    c345.abundancyIndex_mul, c45.abundancyIndex_mul, hp₁.abundancyIndex_pow_eq_sub_div,
    hp₂.abundancyIndex_pow_eq_sub_div, hp₃.abundancyIndex_pow_eq_sub_div,
    hp₄.abundancyIndex_pow_eq_sub_div, hp₅.abundancyIndex_pow_eq_sub_div]
  exact hgt

/-- $3^4 \cdot 5^2 \cdot 11^2 = 245025$ is abundant ($I = 4123 / 2025 > 2$). -/
theorem abundant_three_pow_four_mul_five_sq_mul_eleven_sq :
    (3 ^ 4 * 5 ^ 2 * 11 ^ 2 : ℕ).Abundant := by
  have h1 : (3 ^ 4 : ℕ).Coprime (5 ^ 2) := coprime_pow_of_ne prime_three prime_five (by decide)
  have h2 : (3 ^ 4 * 5 ^ 2 : ℕ).Coprime (11 ^ 2) :=
    (coprime_pow_of_ne prime_three prime_eleven (by decide)).mul_left
      (coprime_pow_of_ne prime_five prime_eleven (by decide))
  rw [abundant_iff_two_lt_abundancyIndex, h2.abundancyIndex_mul, h1.abundancyIndex_mul,
    prime_three.abundancyIndex_pow_eq_sub_div, prime_five.abundancyIndex_pow_eq_sub_div,
    prime_eleven.abundancyIndex_pow_eq_sub_div]
  norm_num

/-- Suryanarayana witness: $3^2 \cdot 7^2 \cdot 11^2 \cdot 13 \cdot 19^2$ is abundant
($I = 254 / 121 > 2$). -/
theorem abundant_suryanarayana_3_7_11_13_19 :
    (3 ^ 2 * (7 ^ 2 * (11 ^ 2 * (13 * 19 ^ 2))) : ℕ).Abundant := by
  simpa only [pow_one] using abundant_prod_five prime_three prime_seven prime_eleven prime_13
    prime_19 (a₁ := 2) (a₂ := 2) (a₃ := 2) (a₄ := 1) (a₅ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num)

/-- Suryanarayana witness: $3^2 \cdot 7^2 \cdot 13 \cdot 17^2 \cdot 19^2$ is abundant
($I = 77978 / 38437 > 2$). -/
theorem abundant_suryanarayana_3_7_13_17_19 :
    (3 ^ 2 * (7 ^ 2 * (13 * (17 ^ 2 * 19 ^ 2))) : ℕ).Abundant := by
  simpa only [pow_one] using abundant_prod_five prime_three prime_seven prime_13 prime_17
    prime_19 (a₁ := 2) (a₂ := 2) (a₃ := 1) (a₄ := 2) (a₅ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num)

/-- Suryanarayana witness: $3^2 \cdot 5 \cdot 13^2 \cdot 19^2 \cdot 61^2$ is abundant
($I = 221742 / 110105 > 2$). -/
theorem abundant_suryanarayana_3_5_13_19_61 :
    (3 ^ 2 * (5 * (13 ^ 2 * (19 ^ 2 * 61 ^ 2))) : ℕ).Abundant := by
  simpa only [pow_one] using abundant_prod_five prime_three prime_five prime_13 prime_19
    prime_61 (a₁ := 2) (a₂ := 1) (a₃ := 2) (a₄ := 2) (a₅ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num)

end SmallDivisibilityAndAbundancyHelpers

section EulerSpecialPrimeAndGeneralizedEuler

/-- The sum of all prime factors of $n$ occurring to an odd exponent in its prime factorization.
When $n$ is odd with $\sigma_1(n) \equiv 2 \pmod 4$, there is a unique such prime factor, Euler's
special prime $q \equiv 1 \pmod 4$. -/
def eulerSpecialPrime (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), p

/-- Definitional unfolding of `Nat.eulerSpecialPrime`. -/
theorem eulerSpecialPrime_def (n : ℕ) :
    n.eulerSpecialPrime = ∑ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), p := rfl

/-- `eulerSpecialPrime 0 = 0`. -/
@[simp] theorem eulerSpecialPrime_zero : (0 : ℕ).eulerSpecialPrime = 0 := by
  simp [eulerSpecialPrime]

/-- `eulerSpecialPrime 1 = 0`. -/
@[simp] theorem eulerSpecialPrime_one : (1 : ℕ).eulerSpecialPrime = 0 := by
  simp [eulerSpecialPrime]

/-- For a prime $p$, its Euler special prime is $p$ itself. -/
theorem Prime.eulerSpecialPrime {p : ℕ} (hp : p.Prime) : p.eulerSpecialPrime = p := by
  have hfilt : p.primeFactors.filter (fun r ↦ Odd (p.factorization r)) = {p} := by
    rw [hp.primeFactors, Finset.filter_singleton, hp.factorization_self]; simp
  rw [Nat.eulerSpecialPrime, hfilt, Finset.sum_singleton]

/-- Concrete witness: `eulerSpecialPrime 45 = 5` (since $45 = 5^1 \cdot 3^2$). -/
theorem eulerSpecialPrime_45 : (45 : ℕ).eulerSpecialPrime = 5 := by
  have h45 : (45 : ℕ) = 3 ^ 2 * 5 := by norm_num
  have hpf : (45 : ℕ).primeFactors = {3, 5} := by
    rw [h45, primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_prime_pow (by decide) prime_three, prime_five.primeFactors]
    ext x; simp
  have hf3 : (45 : ℕ).factorization 3 = 2 := by
    rw [h45, factorization_mul (by norm_num) (by norm_num), add_apply,
      prime_three.factorization_pow, Finsupp.single_eq_same,
      prime_five.factorization, Finsupp.single_eq_of_ne (by decide), add_zero]
  have hf5 : (45 : ℕ).factorization 5 = 1 := by
    rw [h45, factorization_mul (by norm_num) (by norm_num), add_apply,
      prime_three.factorization_pow, Finsupp.single_eq_of_ne (by decide),
      prime_five.factorization_self, zero_add]
  have hfilt : ({3, 5} : Finset ℕ).filter (fun p ↦ Odd ((45 : ℕ).factorization p)) = {5} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hod⟩
      · rw [hf3] at hod; exact absurd hod (by decide)
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by rw [hf5]; decide⟩
  rw [eulerSpecialPrime, hpf, hfilt, Finset.sum_singleton]

/-- If $n = q^e m^2$ with $q$ prime, $m \ne 0$, and $e \ne 0$, then
$q \in n.\mathrm{primeFactors}$. -/
theorem mem_primeFactors_of_eq_prime_pow_mul_sq {n q e m : ℕ} (hq : q.Prime) (hm : m ≠ 0)
    (he : e ≠ 0) (hn : n = q ^ e * m ^ 2) : q ∈ n.primeFactors := by
  rw [mem_primeFactors, hn]
  exact ⟨hq, (dvd_pow_self q he).trans (dvd_mul_right _ _),
    mul_ne_zero (pow_ne_zero e hq.ne_zero) (pow_ne_zero 2 hm)⟩

/-- If $n = q^e m^2$ with $q$ prime, $\gcd(q, m) = 1$, and $m \ne 0$, then $v_q(n) = e$. -/
theorem factorization_eq_of_eq_prime_pow_mul_sq {n q e m : ℕ} (hq : q.Prime)
    (hcop : q.Coprime m) (hm : m ≠ 0) (hn : n = q ^ e * m ^ 2) : n.factorization q = e := by
  rw [hn, factorization_mul (pow_ne_zero e hq.ne_zero) (pow_ne_zero 2 hm), add_apply,
    hq.factorization_pow, Finsupp.single_eq_same, factorization_pow, smul_apply,
    smul_eq_mul, factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop),
    mul_zero, add_zero]

/-- If $n = q^e m^2$ with $q$ prime and $m \ne 0$, then $v_p(n)$ is even for every $p \ne q$. -/
theorem even_factorization_of_eq_prime_pow_mul_sq {n q e m p : ℕ} (hq : q.Prime) (hm : m ≠ 0)
    (hn : n = q ^ e * m ^ 2) (hp : p ≠ q) : Even (n.factorization p) := by
  rw [hn, factorization_mul (pow_ne_zero e hq.ne_zero) (pow_ne_zero 2 hm), add_apply,
    hq.factorization_pow, Finsupp.single_eq_of_ne hp, zero_add, factorization_pow,
    smul_apply, smul_eq_mul]
  exact even_two_mul _

private lemma sigma_one_odd_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    σ 1 (p ^ a) % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one, Nat.add_mod, Nat.mul_mod,
      odd_iff.mp ho, ih]; omega

private lemma sigma_one_prime_pow_two_mul_add_one {q : ℕ} (hq : q.Prime) (k : ℕ) :
    σ 1 (q ^ (2 * k + 1)) = (1 + q) * ∑ j ∈ range (k + 1), (q ^ 2) ^ j := by
  induction k with
  | zero =>
    have h0 := ArithmeticFunction.sigma_prime_pow_succ (j := 1) hq 0
    simp only [zero_add, pow_one, pow_zero, ArithmeticFunction.sigma_one, mul_one] at h0
    simp [h0, add_comm]
  | succ m ih =>
    have hgeom : ∑ j ∈ range (m + 1 + 1), (q ^ 2) ^ j =
        q ^ 2 * (∑ j ∈ range (m + 1), (q ^ 2) ^ j) + 1 := by
      rw [sum_range_succ', pow_zero, Finset.mul_sum]
      exact congr_arg (· + 1) (sum_congr rfl fun _ _ ↦ pow_succ')
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
      ArithmeticFunction.sigma_prime_pow_succ hq (2 * m + 2),
      show 2 * m + 2 = (2 * m + 1) + 1 by omega,
      ArithmeticFunction.sigma_prime_pow_succ hq (2 * m + 1), pow_one, ih, hgeom]; ring

private lemma odd_pow_sum_mod_two {b : ℕ} (hb : b % 2 = 1) (k : ℕ) :
    (∑ j ∈ range (k + 1), b ^ j) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_mod, ih, odd_iff.mp (odd_iff.mpr hb).pow]; omega

/-- **Generalized Euler Factor Theorem**: every odd natural number $n$ with
$\sigma_1(n) \equiv 2 \pmod 4$ admits a factorization $n = q^e m^2$ where $q$ is prime,
$\gcd(q, m) = 1$, $m$ is odd, $q \equiv 1 \pmod 4$, and $e \equiv 1 \pmod 4$. -/
theorem exists_prime_pow_mul_sq_of_odd_of_sigma_one_mod_four_eq_two {n : ℕ} (ho : Odd n)
    (hsig : σ 1 n % 4 = 2) :
    ∃ q e m : ℕ, q.Prime ∧ q.Coprime m ∧ Odd m ∧ q % 4 = 1 ∧ e % 4 = 1 ∧ n = q ^ e * m ^ 2 := by
  have hn0 : n ≠ 0 := ho.pos.ne'
  have hsig0 : σ 1 n ≠ 0 := (ArithmeticFunction.sigma_pos 1 n hn0).ne'
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn0
  let g : ℕ → ℕ := fun p ↦ σ 1 (p ^ n.factorization p)
  have hg_ne : ∀ p ∈ n.primeFactors, g p ≠ 0 := fun p hp_mem ↦
    (ArithmeticFunction.sigma_pos 1 _
      (pow_ne_zero _ (prime_of_mem_primeFactors hp_mem).ne_zero)).ne'
  have hv2_sig : (σ 1 n).factorization 2 = 1 := by
    have hge1 := prime_two.factorization_pos_of_dvd hsig0 (Nat.dvd_of_mod_eq_zero (by omega))
    have hlt2 : (σ 1 n).factorization 2 < 2 := by
      by_contra! hge2
      have h4 : 4 ∣ σ 1 n := (prime_two.pow_dvd_iff_le_factorization hsig0).mpr hge2
      have := Nat.mod_eq_zero_of_dvd h4; omega
    omega
  have hsum_v2 : ∑ p ∈ n.primeFactors, (g p).factorization 2 = 1 := by
    rw [← sum_apply, ← factorization_prod hg_ne,
      (sigma_one_eq_prod_primeFactors hn0).symm, hv2_sig]
  obtain ⟨q, hq_mem, hq_v2_ne⟩ : ∃ q ∈ n.primeFactors, (g q).factorization 2 ≠ 0 := by
    by_contra! hall; have := Finset.sum_eq_zero hall; omega
  have hsum_split :=
    (add_sum_erase n.primeFactors (fun p ↦ (g p).factorization 2) hq_mem).trans hsum_v2
  have herase_zero : ∀ p ∈ n.primeFactors.erase q, (g p).factorization 2 = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega)
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := ho.of_dvd_nat (dvd_of_mem_primeFactors hq_mem)
  set e := n.factorization q
  have h2_dvd_gq : 2 ∣ g q := by
    by_contra hnd; have := factorization_eq_zero_of_not_dvd hnd; omega
  have h4_ndvd_gq : ¬ 4 ∣ g q := fun hd4 ↦ by
    have := (prime_two.pow_dvd_iff_le_factorization (hg_ne q hq_mem)).mp (show 2 ^ 2 ∣ g q from hd4)
    omega
  have he_mod2 : (e + 1) % 2 = 0 :=
    sigma_one_odd_prime_pow_mod_two hq_pr hq_odd e ▸ Nat.mod_eq_zero_of_dvd h2_dvd_gq
  obtain ⟨k, he_eq⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
  have hgq_fac : g q = (1 + q) * ∑ j ∈ range (k + 1), (q ^ 2) ^ j := by
    change σ 1 (q ^ e) = _; rw [he_eq, sigma_one_prime_pow_two_mul_add_one hq_pr k]
  have hq2 : q % 2 = 1 := odd_iff.mp hq_odd
  have hq_mod4 : q % 4 = 1 := by
    rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h1 | h3
    · exact h1
    · exact False.elim (h4_ndvd_gq (hgq_fac ▸ dvd_mul_of_dvd_left (by omega) _))
  have hk_mod2 : k % 2 = 0 := by
    by_contra hk_ne
    have hsum_mod2 : (∑ j ∈ range (k + 1), (q ^ 2) ^ j) % 2 = 0 := by
      rw [odd_pow_sum_mod_two (odd_iff.mp hq_odd.pow) k]; omega
    rw [hgq_fac] at h4_ndvd_gq
    exact h4_ndvd_gq (mul_dvd_mul (by omega : 2 ∣ 1 + q) (Nat.dvd_of_mod_eq_zero hsum_mod2))
  have heven_other : ∀ p ∈ n.primeFactors.erase q, 2 ∣ n.factorization p := fun p hp_er ↦ by
    have hp_mem := mem_of_mem_erase hp_er
    have hnd2 : ¬ 2 ∣ σ 1 (p ^ n.factorization p) := fun hd ↦ by
      have := prime_two.factorization_pos_of_dvd (hg_ne p hp_mem) hd
      have := herase_zero p hp_er; omega
    have hmod := sigma_one_odd_prime_pow_mod_two (prime_of_mem_primeFactors hp_mem)
      (ho.of_dvd_nat (dvd_of_mem_primeFactors hp_mem)) (n.factorization p)
    have : σ 1 (p ^ n.factorization p) % 2 ≠ 0 := fun h0 ↦ hnd2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  set m := ∏ p ∈ n.primeFactors.erase q, p ^ (n.factorization p / 2)
  have hcop_qm : q.Coprime m := Coprime.prod_right fun p hp_er ↦
    (hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ (ne_of_mem_erase hp_er).symm
      ((prime_dvd_prime_iff_eq hq_pr (prime_of_mem_primeFactors (mem_of_mem_erase hp_er))).mp
        hd)).pow_right _
  have hm_sq : m ^ 2 = ∏ p ∈ n.primeFactors.erase q, p ^ n.factorization p := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp_er ↦ by
      rw [← pow_mul, Nat.div_mul_cancel (heven_other p hp_er)]
  have hn_eq : n = q ^ e * m ^ 2 := by
    change n = q ^ n.factorization q * m ^ 2
    rw [hm_sq, mul_prod_erase n.primeFactors (fun p ↦ p ^ n.factorization p) hq_mem, hn_prod]
  exact ⟨q, e, m, hq_pr, hcop_qm, odd_of_odd_eq_pow_mul_sq ho hn_eq, hq_mod4, by omega, hn_eq⟩

/-- For any odd $n$ with $\sigma_1(n) \equiv 2 \pmod 4$, the unique prime factor $p$ with odd
exponent in $n$ equals `n.eulerSpecialPrime`. -/
theorem eulerSpecialPrime_eq_of_odd_factorization {n p : ℕ} (ho : Odd n)
    (hsig : σ 1 n % 4 = 2) (hp : p ∈ n.primeFactors) (hod : Odd (n.factorization p)) :
    n.eulerSpecialPrime = p := by
  obtain ⟨q, e, m, hq_pr, _, hm_odd, _, _, hn_eq⟩ :=
    exists_prime_pow_mul_sq_of_odd_of_sigma_one_mod_four_eq_two ho hsig
  have hpq : p = q := by
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr hod)
      (even_factorization_of_eq_prime_pow_mul_sq hq_pr hm_odd.pos.ne' hn_eq hne)
  subst hpq
  have hfilt : n.primeFactors.filter (fun r ↦ Odd (n.factorization r)) = {p} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hr_odd⟩ ↦ ?_, fun hr ↦ hr ▸ ⟨hp, hod⟩⟩
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr hr_odd)
      (even_factorization_of_eq_prime_pow_mul_sq hq_pr hm_odd.pos.ne' hn_eq hne)
  rw [eulerSpecialPrime, hfilt, Finset.sum_singleton]

/-- Every odd perfect number $n$ satisfies $\sigma_1(n) \equiv 2 \pmod 4$. -/
theorem Perfect.sigma_one_mod_four_eq_two_of_odd {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    σ 1 n % 4 = 2 := by
  rw [hp.sigma_one_eq_two_mul]; obtain ⟨k, rfl⟩ := ho; omega

private lemma Perfect.euler_special_spec {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.eulerSpecialPrime ∈ n.primeFactors ∧ Odd (n.factorization n.eulerSpecialPrime) ∧
      n.eulerSpecialPrime % 4 = 1 ∧ n.factorization n.eulerSpecialPrime % 4 = 1 := by
  have hsig := hp.sigma_one_mod_four_eq_two_of_odd ho
  obtain ⟨q, e, m, hq_pr, hcop, hm_odd, hq4, he4, hn_eq⟩ :=
    exists_prime_pow_mul_sq_of_odd_of_sigma_one_mod_four_eq_two ho hsig
  have hq_mem : q ∈ n.primeFactors :=
    mem_primeFactors_of_eq_prime_pow_mul_sq hq_pr hm_odd.pos.ne' (by omega) hn_eq
  have hfac : n.factorization q = e :=
    factorization_eq_of_eq_prime_pow_mul_sq hq_pr hcop hm_odd.pos.ne' hn_eq
  have hod : Odd (n.factorization q) := by rw [hfac, odd_iff]; omega
  rw [eulerSpecialPrime_eq_of_odd_factorization ho hsig hq_mem hod]
  exact ⟨hq_mem, hod, hq4, hfac ▸ he4⟩

/-- For an odd perfect number $n$, `n.eulerSpecialPrime` belongs to `n.primeFactors`. -/
theorem Perfect.eulerSpecialPrime_mem_primeFactors {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.eulerSpecialPrime ∈ n.primeFactors := (hp.euler_special_spec ho).1

/-- For an odd perfect number $n$, `n.factorization n.eulerSpecialPrime` is odd. -/
theorem Perfect.odd_factorization_eulerSpecialPrime {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    Odd (n.factorization n.eulerSpecialPrime) := (hp.euler_special_spec ho).2.1

/-- For an odd perfect number $n$, every $p \ne n.\mathrm{eulerSpecialPrime}$ has even exponent. -/
theorem Perfect.even_factorization_of_ne {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hne : p ≠ n.eulerSpecialPrime) : Even (n.factorization p) := by
  by_contra hodd
  have hod := Nat.not_even_iff_odd.mp hodd
  have hpm : p ∈ n.primeFactors := support_factorization n ▸ Finsupp.mem_support_iff.mpr hod.pos.ne'
  exact hne (eulerSpecialPrime_eq_of_odd_factorization ho
    (hp.sigma_one_mod_four_eq_two_of_odd ho) hpm hod).symm

/-- For an odd perfect number $n$, $p = n.\mathrm{eulerSpecialPrime}$ iff $v_p(n)$ is odd. -/
theorem Perfect.eq_eulerSpecialPrime_iff {n p : ℕ} (hp : n.Perfect) (ho : Odd n) :
    p = n.eulerSpecialPrime ↔ Odd (n.factorization p) :=
  ⟨fun h ↦ h ▸ hp.odd_factorization_eulerSpecialPrime ho,
    fun hod ↦ by_contra fun hne ↦
      (Nat.not_even_iff_odd.mpr hod) (hp.even_factorization_of_ne ho hne)⟩

/-- If $v_p(n)$ is odd in an odd perfect number $n$, then $p \equiv 1 \pmod 4$. -/
theorem Perfect.prime_mod_four_eq_one_of_odd_factorization {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hod : Odd (n.factorization p)) : p % 4 = 1 :=
  ((hp.eq_eulerSpecialPrime_iff ho).mpr hod) ▸ (hp.euler_special_spec ho).2.2.1

/-- If $v_p(n)$ is odd in an odd perfect number $n$, then $v_p(n) \equiv 1 \pmod 4$. -/
theorem Perfect.factorization_mod_four_eq_one_of_odd_factorization {n p : ℕ} (hp : n.Perfect)
    (ho : Odd n) (hod : Odd (n.factorization p)) : n.factorization p % 4 = 1 :=
  ((hp.eq_eulerSpecialPrime_iff ho).mpr hod) ▸ (hp.euler_special_spec ho).2.2.2

/-- If $p \not\equiv 1 \pmod 4$, then $v_p(n)$ is even for every odd perfect number $n$. -/
theorem Perfect.even_factorization_of_mod_four_ne_one {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hp4 : p % 4 ≠ 1) : Even (n.factorization p) :=
  by_contra fun hodd ↦
    hp4 (hp.prime_mod_four_eq_one_of_odd_factorization ho (Nat.not_even_iff_odd.mp hodd))

/-- If a prime $p \mid n$ satisfies $p \not\equiv 1 \pmod 4$, then $p^2 \mid n$ for any odd perfect
number $n$. -/
theorem Perfect.sq_dvd_of_mod_four_ne_one {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hpr : p.Prime) (hdvd : p ∣ n) (hp4 : p % 4 ≠ 1) : p ^ 2 ∣ n := by
  obtain ⟨k, hk⟩ := hp.even_factorization_of_mod_four_ne_one ho hp4
  have hpos := hpr.factorization_pos_of_dvd hp.2.ne' hdvd
  exact (hpr.pow_dvd_iff_le_factorization hp.2.ne').mpr (by omega)

/-- If a prime $p \in n.\mathrm{primeFactors}$ differs from `n.eulerSpecialPrime`, then
$p^2 \mid n$ for any odd perfect number $n$. -/
theorem Perfect.sq_dvd_of_ne_eulerSpecialPrime {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hpm : p ∈ n.primeFactors) (hne : p ≠ n.eulerSpecialPrime) : p ^ 2 ∣ n := by
  have hpr := prime_of_mem_primeFactors hpm
  obtain ⟨k, hk⟩ := hp.even_factorization_of_ne ho hne
  have hpos := hpr.factorization_pos_of_dvd hp.2.ne' (dvd_of_mem_primeFactors hpm)
  exact (hpr.pow_dvd_iff_le_factorization hp.2.ne').mpr (by omega)

/-- If $n$ is perfect and $v_p(n) = 2$ for a prime $p$, then every odd divisor $d$ of
$p^2 + p + 1$ divides $n$. -/
theorem Perfect.odd_dvd_of_factorization_eq_two {n p d : ℕ} (hp : n.Perfect) (hpr : p.Prime)
    (hfac : n.factorization p = 2) (hd_odd : Odd d) (hd_dvd : d ∣ p ^ 2 + p + 1) : d ∣ n := by
  have hpm : p ∈ n.primeFactors := support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  have hsig_p2 : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
    have h1 : σ 1 p = p + 1 := by
      simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hpr 0
    rw [show (2 : ℕ) = 1 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hpr 1, pow_one, h1]
    ring
  have hd_dvd_2n : d ∣ 2 * n := by
    rw [← hp.sigma_one_eq_two_mul]
    have hpow := sigma_one_prime_pow_factorization_dvd hpm
    rw [hfac, hsig_p2] at hpow; exact hd_dvd.trans hpow
  exact ((Nat.coprime_two_right).mpr hd_odd).dvd_of_dvd_mul_left hd_dvd_2n

/-- For any perfect number $n$ and prime factor $p \in n.\mathrm{primeFactors}$ with odd exponent
$v_p(n)$, $p + 1 \mid 2 n$. -/
theorem Perfect.add_one_dvd_two_mul_of_odd_factorization {n p : ℕ} (hp : n.Perfect)
    (hpm : p ∈ n.primeFactors) (hod : Odd (n.factorization p)) : p + 1 ∣ 2 * n := by
  obtain ⟨k, hk⟩ := hod
  have hsig : σ 1 (p ^ n.factorization p) ∣ 2 * n := by
    rw [← hp.sigma_one_eq_two_mul]; exact sigma_one_prime_pow_factorization_dvd hpm
  rw [hk, sigma_one_prime_pow_two_mul_add_one (prime_of_mem_primeFactors hpm) k,
    add_comm 1 p] at hsig
  exact (dvd_mul_right (p + 1) _).trans hsig

/-- Every prime $q \equiv 1 \pmod 4$ satisfies $5 \le q$. -/
theorem Prime.five_le_of_mod_four_eq_one {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) : 5 ≤ q := by
  by_contra! hlt; interval_cases q <;> first | exact absurd hq (by decide) | omega

/-- Every prime $q \equiv 1 \pmod 4$ with $q \ne 5$ satisfies $13 \le q$. -/
theorem Prime.thirteen_le_of_mod_four_eq_one_of_ne_five {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hne : q ≠ 5) : 13 ≤ q := by
  by_contra! hlt; interval_cases q <;> first | exact absurd hq (by decide) | omega

/-- For an odd perfect number $n$ and prime factor $p$ with odd exponent, $(p + 1) / 2 \mid n$. -/
theorem Perfect.add_one_div_two_dvd_of_odd_factorization {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hpm : p ∈ n.primeFactors) (hod : Odd (n.factorization p)) : (p + 1) / 2 ∣ n := by
  obtain ⟨k, hk⟩ := (odd_and_three_le_of_odd_of_mem_primeFactors ho hpm).1
  have hdvd := hp.add_one_dvd_two_mul_of_odd_factorization hpm hod
  rw [show p + 1 = 2 * ((p + 1) / 2) by omega] at hdvd
  exact (mul_dvd_mul_iff_left two_ne_zero).mp hdvd

/-- For an odd perfect number $n$ and prime factor $p$ with odd exponent,
$n.\mathrm{minFac} \le (p + 1) / 2$. -/
theorem Perfect.minFac_le_add_one_div_two_of_odd_factorization {n p : ℕ} (hp : n.Perfect)
    (ho : Odd n) (hpm : p ∈ n.primeFactors) (hod : Odd (n.factorization p)) :
    n.minFac ≤ (p + 1) / 2 := by
  have h5 := (prime_of_mem_primeFactors hpm).five_le_of_mod_four_eq_one
    (hp.prime_mod_four_eq_one_of_odd_factorization ho hod)
  exact minFac_le_of_dvd (by omega) (hp.add_one_div_two_dvd_of_odd_factorization ho hpm hod)

/-- For an odd perfect number $n$ and prime factor $p$ with odd exponent,
$2 \cdot n.\mathrm{minFac} - 1 \le p$. -/
theorem Perfect.two_mul_minFac_sub_one_le_of_odd_factorization {n p : ℕ} (hp : n.Perfect)
    (ho : Odd n) (hpm : p ∈ n.primeFactors) (hod : Odd (n.factorization p)) :
    2 * n.minFac - 1 ≤ p := by
  have := hp.minFac_le_add_one_div_two_of_odd_factorization ho hpm hod; omega

/-- For an odd perfect number $n$, $n.\mathrm{minFac} < n.\mathrm{eulerSpecialPrime}$. -/
theorem Perfect.minFac_lt_eulerSpecialPrime {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.minFac < n.eulerSpecialPrime := by
  have hq_mem := hp.eulerSpecialPrime_mem_primeFactors ho
  have hq_odd := hp.odd_factorization_eulerSpecialPrime ho
  have h5 := (prime_of_mem_primeFactors hq_mem).five_le_of_mod_four_eq_one
    (hp.prime_mod_four_eq_one_of_odd_factorization ho hq_odd)
  have := hp.minFac_le_add_one_div_two_of_odd_factorization ho hq_mem hq_odd; omega

/-- If $n = q^e m^2$ is perfect with $q$ prime and $e \ne 0$, then $\sigma_1(m^2) < 2 m^2$. -/
theorem Perfect.sigma_one_sq_lt_two_mul_sq_of_eq_prime_pow_mul_sq {n q e m : ℕ} (hp : n.Perfect)
    (hq : q.Prime) (he : e ≠ 0) (hn : n = q ^ e * m ^ 2) : σ 1 (m ^ 2) < 2 * m ^ 2 := by
  rw [← deficient_iff_sigma_one_lt_two_mul]
  have hm2_pos : 0 < m ^ 2 := by
    by_contra! h0; rw [Nat.le_zero.mp h0, mul_zero] at hn; exact hp.2.ne' hn
  have hlt : m ^ 2 < n := hn ▸ lt_mul_of_one_lt_left hm2_pos (one_lt_pow₀ hq.one_lt he)
  exact hp.deficient_of_mem_properDivisors (mem_properDivisors.mpr ⟨hn ▸ dvd_mul_left _ _, hlt⟩)

/-- If $3 \nmid n$ for an odd perfect number $n$, then either $7 \nmid n$ or $4 \le v_7(n)$. -/
theorem Perfect.not_seven_dvd_or_four_le_factorization_of_not_three_dvd {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) (h3 : ¬ 3 ∣ n) : ¬ 7 ∣ n ∨ 4 ≤ n.factorization 7 := by
  by_cases h7 : 7 ∣ n
  · refine Or.inr ?_
    obtain ⟨k, hk⟩ := hp.even_factorization_of_mod_four_ne_one ho (p := 7) (by decide)
    have hpos := prime_seven.factorization_pos_of_dvd hp.2.ne' h7
    have hne2 : n.factorization 7 ≠ 2 := fun h2 ↦
      h3 (hp.odd_dvd_of_factorization_eq_two prime_seven h2 (by decide) (by decide))
    omega
  · exact Or.inl h7

end EulerSpecialPrimeAndGeneralizedEuler

section ClassicalDivisibilityExclusions

/-- Classical exclusion: no odd perfect number is divisible by $105 = 3 \cdot 5 \cdot 7$. -/
theorem Perfect.not_one_hundred_five_dvd_of_odd {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    ¬ 105 ∣ n := by
  intro h105
  have h3 := hp.sq_dvd_of_mod_four_ne_one ho prime_three
    ((by decide : 3 ∣ 105).trans h105) (by decide)
  have h5 : 5 ∣ n := (by decide : 5 ∣ 105).trans h105
  have h7 := hp.sq_dvd_of_mod_four_ne_one ho prime_seven
    ((by decide : 7 ∣ 105).trans h105) (by decide)
  have hab : (3 ^ 2 * (5 * 7 ^ 2) : ℕ).Abundant := by
    have hc1 : (3 ^ 2 : ℕ).Coprime (5 * 7 ^ 2) := by decide
    have hc2 : (5 : ℕ).Coprime (7 ^ 2) := by decide
    rw [abundant_iff_two_lt_abundancyIndex, hc1.abundancyIndex_mul, hc2.abundancyIndex_mul,
      show (5 : ℕ) = 5 ^ 1 by norm_num, prime_three.abundancyIndex_pow_eq_sub_div,
      prime_five.abundancyIndex_pow_eq_sub_div, prime_seven.abundancyIndex_pow_eq_sub_div]
    norm_num
  exact hp.not_dvd_of_abundant hab (coprime_dvd_mul_three (by decide) (by decide) h3 h5 h7)

private lemma abundant_prod_four {p₁ p₂ p₃ p₄ a₁ a₂ a₃ a₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄) (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄)
    (h34 : p₃ ≠ p₄)
    (hgt : 2 < (((p₁ : ℚ) ^ (a₁ + 1) - 1) / ((p₁ : ℚ) ^ a₁ * ((p₁ : ℚ) - 1))) *
      ((((p₂ : ℚ) ^ (a₂ + 1) - 1) / ((p₂ : ℚ) ^ a₂ * ((p₂ : ℚ) - 1))) *
      ((((p₃ : ℚ) ^ (a₃ + 1) - 1) / ((p₃ : ℚ) ^ a₃ * ((p₃ : ℚ) - 1))) *
      (((p₄ : ℚ) ^ (a₄ + 1) - 1) / ((p₄ : ℚ) ^ a₄ * ((p₄ : ℚ) - 1)))))) :
    (p₁ ^ a₁ * (p₂ ^ a₂ * (p₃ ^ a₃ * p₄ ^ a₄))).Abundant := by
  have c34 : (p₃ ^ a₃).Coprime (p₄ ^ a₄) := coprime_pow_of_ne hp₃ hp₄ h34
  have c234 : (p₂ ^ a₂).Coprime (p₃ ^ a₃ * p₄ ^ a₄) :=
    (coprime_pow_of_ne hp₂ hp₃ h23).mul_right (coprime_pow_of_ne hp₂ hp₄ h24)
  have c1234 : (p₁ ^ a₁).Coprime (p₂ ^ a₂ * (p₃ ^ a₃ * p₄ ^ a₄)) :=
    (coprime_pow_of_ne hp₁ hp₂ h12).mul_right
      ((coprime_pow_of_ne hp₁ hp₃ h13).mul_right (coprime_pow_of_ne hp₁ hp₄ h14))
  rw [abundant_iff_two_lt_abundancyIndex, c1234.abundancyIndex_mul, c234.abundancyIndex_mul,
    c34.abundancyIndex_mul, hp₁.abundancyIndex_pow_eq_sub_div, hp₂.abundancyIndex_pow_eq_sub_div,
    hp₃.abundancyIndex_pow_eq_sub_div, hp₄.abundancyIndex_pow_eq_sub_div]
  exact hgt

/-- Classical exclusion: no odd perfect number is divisible by
$2145 = 3 \cdot 5 \cdot 11 \cdot 13$. -/
theorem Perfect.not_two_thousand_one_hundred_forty_five_dvd_of_odd {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) : ¬ 2145 ∣ n := by
  intro h2145
  have h3 := hp.sq_dvd_of_mod_four_ne_one ho prime_three
    ((by decide : 3 ∣ 2145).trans h2145) (by decide)
  have h5 : 5 ∣ n := (by decide : 5 ∣ 2145).trans h2145
  have h11 := hp.sq_dvd_of_mod_four_ne_one ho prime_eleven
    ((by decide : 11 ∣ 2145).trans h2145) (by decide)
  have h13 : 13 ∣ n := (by decide : 13 ∣ 2145).trans h2145
  by_cases h5_spec : 5 = n.eulerSpecialPrime
  · have h13_sq := hp.sq_dvd_of_ne_eulerSpecialPrime ho
      (mem_primeFactors.mpr ⟨prime_13, h13, hp.2.ne'⟩) (by omega)
    have hab := abundant_prod_four prime_three prime_five prime_eleven prime_13
      (a₁ := 2) (a₂ := 1) (a₃ := 2) (a₄ := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    exact hp.not_dvd_of_abundant hab <| prime_pow_dvd_mul_four prime_three prime_five
      prime_eleven prime_13 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) h3 (by simpa only [pow_one] using h5) h11 h13_sq
  · have h5_sq := hp.sq_dvd_of_ne_eulerSpecialPrime ho
      (mem_primeFactors.mpr ⟨prime_five, h5, hp.2.ne'⟩) h5_spec
    have hab := abundant_prod_four prime_three prime_five prime_eleven prime_13
      (a₁ := 2) (a₂ := 2) (a₃ := 2) (a₄ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    exact hp.not_dvd_of_abundant hab <| prime_pow_dvd_mul_four prime_three prime_five
      prime_eleven prime_13 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) h3 h5_sq h11 (by simpa only [pow_one] using h13)

end ClassicalDivisibilityExclusions

section SuryanarayanaRatioAndEulerProductBounds

private lemma pow_div_pow_sub_one_anti {x : ℝ} (hx : 1 < x) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    x ^ b / (x ^ b - 1) ≤ x ^ a / (x ^ a - 1) := by
  have hxa : 1 < x ^ a := one_lt_pow₀ hx (by omega)
  have hxb : 1 < x ^ b := one_lt_pow₀ hx (by omega)
  have hle : x ^ a ≤ x ^ b := pow_le_pow_right₀ hx.le hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma defect_term_nonneg {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 ≤ (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (prime_of_mem_primeFactors hp).one_lt
  have : (1 : ℝ) < (p : ℝ) ^ (n.factorization p + 1) := one_lt_pow₀ hp1 (by omega)
  exact div_nonneg (by positivity) (by linarith)

/-- Exact quotient identity $H(n) / I(n) = \prod_{p \mid n} \frac{p^{v_p(n)+1}}{p^{v_p(n)+1} - 1}$
for every nonzero natural number $n$. -/
theorem abundancyEulerProd_div_abundancyIndex_eq {n : ℕ} (hn : n ≠ 0) :
    n.abundancyEulerProd / (n.abundancyIndex : ℝ) =
      ∏ p ∈ n.primeFactors,
        (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1) := by
  rw [cast_abundancyIndex_eq_abundancyEulerProd_mul hn, div_mul_eq_div_div,
    div_self (abundancyEulerProd_pos n).ne', one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (prime_of_mem_primeFactors hp).one_lt
  have hxk : (1 : ℝ) < (p : ℝ) ^ (n.factorization p + 1) := one_lt_pow₀ hp1 (by omega)
  have hsub : (p : ℝ) ^ (n.factorization p + 1) - 1 ≠ 0 := by linarith
  field_simp

/-- **Suryanarayana's Ratio Lemma**: if $q \in n.\mathrm{primeFactors}$ and every other prime factor
$p \in n.\mathrm{primeFactors} \setminus \{q\}$ has even exponent in $n$, then
$$\frac{H(n)}{I(n)} \le \frac{q^2}{q^2 - 1} \prod_{p \in n.\mathrm{primeFactors} \setminus \{q\}}
  \frac{p^3}{p^3 - 1}.$$ -/
theorem abundancyEulerProd_div_abundancyIndex_le_of_even_erase {n q : ℕ} (hq : q ∈ n.primeFactors)
    (heven : ∀ p ∈ n.primeFactors.erase q, Even (n.factorization p)) :
    n.abundancyEulerProd / (n.abundancyIndex : ℝ) ≤
      ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) *
        ∏ p ∈ n.primeFactors.erase q, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) := by
  rw [abundancyEulerProd_div_abundancyIndex_eq (mem_primeFactors.mp hq).2.2,
    ← Finset.mul_prod_erase _ _ hq]
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (prime_of_mem_primeFactors hq).one_lt
  have hq_pos : 1 ≤ n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hq))
  have hq2_nn : 0 ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1) := by
    have : (1 : ℝ) < (q : ℝ) ^ 2 := one_lt_pow₀ hq1 (by decide)
    exact div_nonneg (by positivity) (by linarith)
  refine mul_le_mul (pow_div_pow_sub_one_anti hq1 (by decide) (by omega))
    (Finset.prod_le_prod₀ (fun _ hp ↦ defect_term_nonneg (mem_of_mem_erase hp)) fun p hp ↦ ?_)
    (Finset.prod_nonneg fun _ hp ↦ defect_term_nonneg (mem_of_mem_erase hp)) hq2_nn
  have hpm := mem_of_mem_erase hp
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (prime_of_mem_primeFactors hpm).one_lt
  have hp_pos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hpm))
  obtain ⟨k, hk⟩ := heven p hp
  exact pow_div_pow_sub_one_anti hp1 (by decide) (by omega)

/-- Multiplicative form of Suryanarayana's ratio lemma. -/
theorem abundancyEulerProd_le_abundancyIndex_mul_of_even_erase {n q : ℕ} (hq : q ∈ n.primeFactors)
    (heven : ∀ p ∈ n.primeFactors.erase q, Even (n.factorization p)) :
    n.abundancyEulerProd ≤ (n.abundancyIndex : ℝ) *
      (((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) *
        ∏ p ∈ n.primeFactors.erase q, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) := by
  have hI_pos : (0 : ℝ) < (n.abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (Nat.pos_of_ne_zero (mem_primeFactors.mp hq).2.2)
  have h := (div_le_iff₀ hI_pos).mp
    (abundancyEulerProd_div_abundancyIndex_le_of_even_erase hq heven)
  linarith [mul_comm (n.abundancyIndex : ℝ) (((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) *
    ∏ p ∈ n.primeFactors.erase q, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1))]

private lemma one_le_cube_div_cube_sub_one {p : ℕ} (hp : p.Prime) :
    1 ≤ (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) := by
  have h3 : (1 : ℝ) < (p : ℝ) ^ 3 := one_lt_pow₀ (Nat.one_lt_cast.mpr hp.one_lt) (by decide)
  rw [one_le_div (by linarith)]; linarith

private lemma complex_euler_factor_three {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹ = (((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) : ℝ) : ℂ) := by
  have hpow : (p : ℂ) ^ (-(3 : ℂ)) = ((p : ℂ) ^ 3)⁻¹ := by
    rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  rw [hpow]; push_cast
  have hp3c : ((p : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have h1 : (1 - ((p : ℂ) ^ 3)⁻¹) = ((p : ℂ) ^ 3 - 1) / (p : ℂ) ^ 3 := by
    rw [sub_div, div_self hp3c, one_div]
  rw [h1, inv_div]

/-- Every finite cube-Euler product over primes is bounded above by $\mathrm{Re}\,\zeta(3)$,
proved directly from Mathlib's `riemannZeta_eulerProduct`. -/
theorem prod_cube_div_cube_sub_one_le_riemannZeta_three_re {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) ≤ (riemannZeta 3).re := by
  have htend := riemannZeta_eulerProduct (s := 3) (by norm_num : (1 : ℝ) < (3 : ℂ).re)
  have htend_re : Tendsto (fun N : ℕ ↦ ∏ p ∈ primesBelow N, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1))
      atTop (𝓝 (riemannZeta 3).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp htend).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    have hcongr : (∏ p ∈ primesBelow N, (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹) =
        ((∏ p ∈ primesBelow N, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun p hp ↦
        complex_euler_factor_three (prime_of_mem_primesBelow hp)
    rw [hcongr, Complex.ofReal_re]
  refine ge_of_tendsto htend_re ?_
  filter_upwards [eventually_ge_atTop (S.sup id + 1)] with N hN
  have hsub : S ⊆ primesBelow N := fun p hp ↦
    mem_primesBelow.mpr ⟨lt_of_le_of_lt (Finset.le_sup (f := id) hp) (by omega), hS p hp⟩
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    (fun p hp ↦ zero_le_one.trans (one_le_cube_div_cube_sub_one (hS p hp)))
    (fun p hp _ ↦ one_le_cube_div_cube_sub_one (prime_of_mem_primesBelow hp))

/-- Every finite cube-Euler product over odd primes is bounded above by the odd zeta value
$\lambda(3) = \frac{7}{8} \mathrm{Re}\,\zeta(3)$ (`Harmonic.oddZeta 3`). -/
theorem prod_cube_div_cube_sub_one_le_oddZeta_three {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    ∏ p ∈ S, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) ≤ Harmonic.oddZeta 3 := by
  have h2_not : 2 ∉ S := fun h2 ↦ absurd (hS 2 h2).2 (by decide)
  have hbound := prod_cube_div_cube_sub_one_le_riemannZeta_three_re (S := insert 2 S) fun p hp ↦
    (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ prime_two) (fun h ↦ (hS p h).1)
  rw [Finset.prod_insert h2_not] at hbound
  rw [Harmonic.oddZeta_def]; norm_num at hbound ⊢; linarith

/-- Finite cube-Euler product bound excluding a disjoint set $E$ of odd primes:
$$\prod_{p \in S} \frac{p^3}{p^3 - 1} \le
  \frac{7}{8} \left(\prod_{p \in E} \frac{p^3 - 1}{p^3}\right) \mathrm{Re}\,\zeta(3).$$ -/
theorem prod_cube_div_cube_sub_one_le_mul_riemannZeta_three_re {S E : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p) (hE : ∀ p ∈ E, p.Prime ∧ Odd p) (hdisj : Disjoint S E) :
    ∏ p ∈ S, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) ≤
      (7 / 8 : ℝ) * (∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) * (riemannZeta 3).re := by
  have hbound := prod_cube_div_cube_sub_one_le_oddZeta_three (S := S ∪ E) fun p hp ↦
    (Finset.mem_union.mp hp).elim (hS p) (hE p)
  rw [Finset.prod_union hdisj, Harmonic.oddZeta_def] at hbound
  have hE_pos : 0 < ∏ p ∈ E, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) :=
    Finset.prod_pos fun p hp ↦ lt_of_lt_of_le zero_lt_one (one_le_cube_div_cube_sub_one (hE p hp).1)
  have hinv_eq : (∏ p ∈ E, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1))⁻¹ =
      ∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3 := by
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ inv_div _ _
  rw [show (1 - 1 / (2 : ℝ) ^ 3) = 7 / 8 by norm_num] at hbound
  calc ∏ p ∈ S, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)
      = (∏ p ∈ S, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) * (∏ p ∈ E, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) *
          (∏ p ∈ E, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1))⁻¹ := by field_simp [hE_pos.ne']
    _ ≤ ((7 / 8 : ℝ) * (riemannZeta 3).re) * (∏ p ∈ E, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hbound (inv_pos.mpr hE_pos).le
    _ = (7 / 8 : ℝ) * (∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) * (riemannZeta 3).re := by
          rw [hinv_eq]; ring

private lemma special_factor_le {q e B : ℕ} (hq : q.Prime) (he : 1 ≤ e) (hB : 2 ≤ B)
    (hcond : B ≤ q ∨ 2 ≤ e) :
    ((q : ℝ) ^ (e + 1) / ((q : ℝ) ^ (e + 1) - 1)) * (((q : ℝ) ^ 3 - 1) / (q : ℝ) ^ 3) ≤
      ((B : ℝ) ^ 2 + (B : ℝ) + 1) / ((B : ℝ) * ((B : ℝ) + 1)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq.one_lt
  have hB_r : (2 : ℝ) ≤ (B : ℝ) := Nat.ofNat_le_cast.mpr hB
  have hq3_pos : (0 : ℝ) < ((q : ℝ) ^ 3 - 1) / (q : ℝ) ^ 3 := by
    have : (1 : ℝ) < (q : ℝ) ^ 3 := one_lt_pow₀ hq1 (by decide)
    exact _root_.div_pos (by linarith) (by positivity)
  have hB_eq : ((B : ℝ) ^ 2 + (B : ℝ) + 1) / ((B : ℝ) * ((B : ℝ) + 1)) =
      1 + 1 / ((B : ℝ) * ((B : ℝ) + 1)) := by field_simp
  rcases hcond with hBq | he2
  · have hstep1 := pow_div_pow_sub_one_anti hq1 (a := 2) (b := e + 1) (by decide) (by omega)
    have hid : ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) * (((q : ℝ) ^ 3 - 1) / (q : ℝ) ^ 3) =
        1 + 1 / ((q : ℝ) * ((q : ℝ) + 1)) := by
      have : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp; ring
    have hBq_r : (B : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hBq
    calc _ ≤ ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) * (((q : ℝ) ^ 3 - 1) / (q : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hstep1 hq3_pos.le
      _ = 1 + 1 / ((q : ℝ) * ((q : ℝ) + 1)) := hid
      _ ≤ 1 + 1 / ((B : ℝ) * ((B : ℝ) + 1)) := by gcongr
      _ = _ := hB_eq.symm
  · have hstep1 := pow_div_pow_sub_one_anti hq1 (a := 3) (b := e + 1) (by decide) (by omega)
    have hq3_sub : (q : ℝ) ^ 3 - 1 ≠ 0 := by
      have : (1 : ℝ) < (q : ℝ) ^ 3 := one_lt_pow₀ hq1 (by decide); linarith
    calc _ ≤ ((q : ℝ) ^ 3 / ((q : ℝ) ^ 3 - 1)) * (((q : ℝ) ^ 3 - 1) / (q : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hstep1 hq3_pos.le
      _ = 1 := by field_simp
      _ ≤ 1 + 1 / ((B : ℝ) * ((B : ℝ) + 1)) := by
          linarith [show (0 : ℝ) < 1 / ((B : ℝ) * ((B : ℝ) + 1)) by positivity]
      _ = _ := hB_eq.symm

private lemma Perfect.prod_defect_le {n B : ℕ} (hp : n.Perfect) (ho : Odd n) (hB : 2 ≤ B)
    (hq_cond : B ≤ n.eulerSpecialPrime ∨ 2 ≤ n.factorization n.eulerSpecialPrime)
    {T E : Finset ℕ} (hT_sub : T ⊆ n.primeFactors) (hq_T : n.eulerSpecialPrime ∈ T)
    (hE : ∀ p ∈ E, p.Prime ∧ Odd p) (hdisj : Disjoint T E) :
    (∏ p ∈ T, (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1)) ≤
      (7 / 8 : ℝ) * (((B : ℝ) ^ 2 + (B : ℝ) + 1) / ((B : ℝ) * ((B : ℝ) + 1))) *
        (∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) * (riemannZeta 3).re := by
  set q := n.eulerSpecialPrime
  have hq_mem : q ∈ n.primeFactors := hT_sub hq_T
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq_pr.one_lt
  have hq_pos : 1 ≤ n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hq_mem))
  have hq3_sub : (0 : ℝ) < (q : ℝ) ^ 3 - 1 := by
    have : (1 : ℝ) < (q : ℝ) ^ 3 := one_lt_pow₀ hq1 (by decide); linarith
  have hsplit :
      (∏ p ∈ T, (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1)) =
      (((q : ℝ) ^ (n.factorization q + 1) / ((q : ℝ) ^ (n.factorization q + 1) - 1)) *
        (((q : ℝ) ^ 3 - 1) / (q : ℝ) ^ 3)) *
        (((q : ℝ) ^ 3 / ((q : ℝ) ^ 3 - 1)) *
          ∏ p ∈ T.erase q,
            (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1)) := by
    rw [← Finset.mul_prod_erase _ _ hq_T]
    have hq30 : (q : ℝ) ^ 3 ≠ 0 := by positivity
    field_simp [hq3_sub.ne', hq30]
  have herase_le :
      ((q : ℝ) ^ 3 / ((q : ℝ) ^ 3 - 1)) *
        (∏ p ∈ T.erase q,
          (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1)) ≤
        ∏ p ∈ T, (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) := by
    rw [← Finset.mul_prod_erase T (fun p ↦ (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) hq_T]
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ hm ↦ defect_term_nonneg (hT_sub (mem_of_mem_erase hm)))
        fun p hm ↦ ?_) (by positivity)
    have hpm := hT_sub (mem_of_mem_erase hm)
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (prime_of_mem_primeFactors hpm).one_lt
    have hp_pos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hpm))
    obtain ⟨k, hk⟩ := hp.even_factorization_of_ne ho (ne_of_mem_erase hm)
    exact pow_div_pow_sub_one_anti hp1 (by decide) (by omega)
  have hcube_le := prod_cube_div_cube_sub_one_le_mul_riemannZeta_three_re (S := T) (E := E)
    (fun p hm ↦ ⟨prime_of_mem_primeFactors (hT_sub hm),
      (odd_and_three_le_of_odd_of_mem_primeFactors ho (hT_sub hm)).1⟩) hE hdisj
  have hprod_nn : 0 ≤ ((q : ℝ) ^ 3 / ((q : ℝ) ^ 3 - 1)) * ∏ p ∈ T.erase q,
      (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ hm ↦
      defect_term_nonneg (hT_sub (mem_of_mem_erase hm)))
  rw [hsplit]
  calc _ ≤ (((B : ℝ) ^ 2 + (B : ℝ) + 1) / ((B : ℝ) * ((B : ℝ) + 1))) *
          ((7 / 8 : ℝ) * (∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) * (riemannZeta 3).re) :=
        mul_le_mul (special_factor_le hq_pr hq_pos hB hq_cond) (herase_le.trans hcube_le)
          hprod_nn (by positivity)
    _ = _ := by ring

/-- Master Suryanarayana bound excluding a finite set $E$ of odd primes not dividing an odd
perfect number $n$. -/
theorem Perfect.abundancyEulerProd_le_excluded_mul_riemannZeta_three_re {n B : ℕ}
    (hp : n.Perfect) (ho : Odd n) (hB : 2 ≤ B)
    (hq_cond : B ≤ n.eulerSpecialPrime ∨ 2 ≤ n.factorization n.eulerSpecialPrime)
    {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime ∧ Odd p ∧ ¬ p ∣ n) :
    n.abundancyEulerProd ≤
      (7 / 4 : ℝ) * (((B : ℝ) ^ 2 + (B : ℝ) + 1) / ((B : ℝ) * ((B : ℝ) + 1))) *
        (∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) * (riemannZeta 3).re := by
  have hdiv := abundancyEulerProd_div_abundancyIndex_eq hp.2.ne'
  have hI : (n.abundancyIndex : ℝ) = 2 := by exact_mod_cast hp.abundancyIndex_eq_two
  rw [hI] at hdiv
  have hle := hp.prod_defect_le ho hB hq_cond Subset.rfl (hp.eulerSpecialPrime_mem_primeFactors ho)
    (fun p hpE ↦ ⟨(hE p hpE).1, (hE p hpE).2.1⟩)
    (Finset.disjoint_left.mpr fun p hm hpE ↦ (hE p hpE).2.2 (dvd_of_mem_primeFactors hm))
  linarith

/-- Master Suryanarayana bound with an excluded odd prime set $E$ and a distinguished odd prime
$r \notin E$ ($r \ne n.\mathrm{eulerSpecialPrime}$) satisfying either $r \nmid n$ or
$4 \le v_r(n)$. -/
theorem Perfect.abundancyEulerProd_le_fourth_pow_mul_riemannZeta_three_re {n B r : ℕ}
    (hp : n.Perfect) (ho : Odd n) (hB : 2 ≤ B)
    (hq_cond : B ≤ n.eulerSpecialPrime ∨ 2 ≤ n.factorization n.eulerSpecialPrime)
    {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime ∧ Odd p ∧ ¬ p ∣ n)
    (hr_pr : r.Prime) (hr_odd : Odd r) (hr_notE : r ∉ E) (hr_ne : r ≠ n.eulerSpecialPrime)
    (hr_cond : ¬ r ∣ n ∨ 4 ≤ n.factorization r) :
    n.abundancyEulerProd ≤
      (7 / 4 : ℝ) * (((B : ℝ) ^ 2 + (B : ℝ) + 1) / ((B : ℝ) * ((B : ℝ) + 1))) *
        ((r : ℝ) ^ 5 / ((r : ℝ) ^ 5 - 1)) * (((r : ℝ) ^ 3 - 1) / (r : ℝ) ^ 3) *
        (∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) * (riemannZeta 3).re := by
  have hr1 : (1 : ℝ) < (r : ℝ) := Nat.one_lt_cast.mpr hr_pr.one_lt
  have hr5_sub : (0 : ℝ) < (r : ℝ) ^ 5 - 1 := by
    have : (1 : ℝ) < (r : ℝ) ^ 5 := one_lt_pow₀ hr1 (by decide); linarith
  have hr5_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ 5 / ((r : ℝ) ^ 5 - 1) := by rw [one_le_div hr5_sub]; linarith
  rcases hr_cond with hr_ndvd | hr4
  · have hbase := hp.abundancyEulerProd_le_excluded_mul_riemannZeta_three_re ho hB hq_cond
      (E := insert r E) fun p hpE ↦ (Finset.mem_insert.mp hpE).elim
        (fun h ↦ h ▸ ⟨hr_pr, hr_odd, hr_ndvd⟩) (hE p)
    rw [Finset.prod_insert hr_notE] at hbase
    have hE_nn : 0 ≤ ∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3 :=
      Finset.prod_nonneg fun p hpE ↦ by
        have : (1 : ℝ) < (p : ℝ) ^ 3 :=
          one_lt_pow₀ (Nat.one_lt_cast.mpr (hE p hpE).1.one_lt) (by decide)
        exact div_nonneg (by linarith) (by positivity)
    have hr3_nn : (0 : ℝ) ≤ ((r : ℝ) ^ 3 - 1) / (r : ℝ) ^ 3 := by
      have : (1 : ℝ) < (r : ℝ) ^ 3 := one_lt_pow₀ hr1 (by decide)
      exact div_nonneg (by linarith) (by positivity)
    have hz := Harmonic.riemannZeta_nat_re_pos (n := 3) (by decide)
    have hnn : 0 ≤ (7 / 4 : ℝ) * (((B : ℝ) ^ 2 + (B : ℝ) + 1) / ((B : ℝ) * ((B : ℝ) + 1))) *
        (((r : ℝ) ^ 3 - 1) / (r : ℝ) ^ 3) *
        (∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) * (riemannZeta 3).re :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hr3_nn) hE_nn)
        hz.le
    calc n.abundancyEulerProd ≤ 1 * ((7 / 4 : ℝ) *
            (((B : ℝ) ^ 2 + (B : ℝ) + 1) / ((B : ℝ) * ((B : ℝ) + 1))) *
            (((r : ℝ) ^ 3 - 1) / (r : ℝ) ^ 3) *
            (∏ p ∈ E, ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) * (riemannZeta 3).re) := by linarith
      _ ≤ ((r : ℝ) ^ 5 / ((r : ℝ) ^ 5 - 1)) * _ := mul_le_mul_of_nonneg_right hr5_ge1 hnn
      _ = _ := by ring
  · have hr_mem : r ∈ n.primeFactors :=
      support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
    have hdiv := abundancyEulerProd_div_abundancyIndex_eq hp.2.ne'
    have hI : (n.abundancyIndex : ℝ) = 2 := by exact_mod_cast hp.abundancyIndex_eq_two
    rw [hI, ← Finset.mul_prod_erase _ _ hr_mem] at hdiv
    have hrest := hp.prod_defect_le ho hB hq_cond (Finset.erase_subset r n.primeFactors)
      (Finset.mem_erase.mpr ⟨hr_ne.symm, hp.eulerSpecialPrime_mem_primeFactors ho⟩)
      (E := insert r E)
      (fun p hpE ↦ (Finset.mem_insert.mp hpE).elim
        (fun h ↦ h ▸ ⟨hr_pr, hr_odd⟩) (fun h ↦ ⟨(hE p h).1, (hE p h).2.1⟩))
      (Finset.disjoint_left.mpr fun p hm hpE ↦ (Finset.mem_insert.mp hpE).elim
        (fun h ↦ ne_of_mem_erase hm h)
        (fun h ↦ (hE p h).2.2 (dvd_of_mem_primeFactors (mem_of_mem_erase hm))))
    rw [Finset.prod_insert hr_notE] at hrest
    have hr_le := pow_div_pow_sub_one_anti hr1 (a := 5) (b := n.factorization r + 1)
      (by decide) (by omega)
    have hprod_nn : 0 ≤ ∏ p ∈ n.primeFactors.erase r,
        (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1) :=
      Finset.prod_nonneg fun _ hm ↦ defect_term_nonneg (mem_of_mem_erase hm)
    have hmul := mul_le_mul hr_le hrest hprod_nn (by positivity)
    have hH : n.abundancyEulerProd = 2 * (((r : ℝ) ^ (n.factorization r + 1) /
        ((r : ℝ) ^ (n.factorization r + 1) - 1)) * ∏ p ∈ n.primeFactors.erase r,
          (p : ℝ) ^ (n.factorization p + 1) / ((p : ℝ) ^ (n.factorization p + 1) - 1)) := by
      linarith
    linarith [mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma excl_one {n a : ℕ} (ha : a.Prime) (hao : Odd a) (hnd : ¬ a ∣ n) :
    ∀ p ∈ ({a} : Finset ℕ), p.Prime ∧ Odd p ∧ ¬ p ∣ n := fun _ hp ↦
  (Finset.mem_singleton.mp hp) ▸ ⟨ha, hao, hnd⟩

private lemma excl_two {n a b : ℕ} (ha : a.Prime) (hao : Odd a) (hand : ¬ a ∣ n)
    (hb : b.Prime) (hbo : Odd b) (hbnd : ¬ b ∣ n) :
    ∀ p ∈ ({a, b} : Finset ℕ), p.Prime ∧ Odd p ∧ ¬ p ∣ n := fun _ hp ↦
  (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ ⟨ha, hao, hand⟩)
    (fun h ↦ (Finset.mem_singleton.mp h) ▸ ⟨hb, hbo, hbnd⟩)

private lemma excl_three {n a b c : ℕ} (ha : a.Prime) (hao : Odd a) (hand : ¬ a ∣ n)
    (hb : b.Prime) (hbo : Odd b) (hbnd : ¬ b ∣ n)
    (hc : c.Prime) (hco : Odd c) (hcnd : ¬ c ∣ n) :
    ∀ p ∈ ({a, b, c} : Finset ℕ), p.Prime ∧ Odd p ∧ ¬ p ∣ n := fun p hp ↦
  (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ ⟨ha, hao, hand⟩)
    (fun h ↦ excl_two hb hbo hbnd hc hco hcnd p h)

/-- Exact Suryanarayana bound for $\gcd(15, n) = 1$:
$H(n) \le \frac{1760521}{1050375} \mathrm{Re}\,\zeta(3)$. -/
theorem Perfect.abundancyEulerProd_le_riemannZeta_three_of_gcd_fifteen_eq_one {n : ℕ}
    (hp : n.Perfect) (ho : Odd n) (hgcd : Nat.gcd 15 n = 1) :
    n.abundancyEulerProd ≤ (1760521 / 1050375 : ℝ) * (riemannZeta 3).re := by
  have h3 : ¬ 3 ∣ n := fun h ↦ by have := Nat.dvd_gcd (by decide : 3 ∣ 15) h; omega
  have h5 : ¬ 5 ∣ n := fun h ↦ by have := Nat.dvd_gcd (by decide : 5 ∣ 15) h; omega
  have hq_mem := hp.eulerSpecialPrime_mem_primeFactors ho
  have hq4 := hp.prime_mod_four_eq_one_of_odd_factorization ho
    (hp.odd_factorization_eulerSpecialPrime ho)
  have hq13 := (prime_of_mem_primeFactors hq_mem).thirteen_le_of_mod_four_eq_one_of_ne_five hq4
    fun hq5 ↦ h5 (hq5 ▸ dvd_of_mem_primeFactors hq_mem)
  have hm := hp.abundancyEulerProd_le_fourth_pow_mul_riemannZeta_three_re ho (B := 13)
    (by decide) (Or.inl hq13) (E := {3, 5})
    (excl_two prime_three (by decide) h3 prime_five (by decide) h5)
    prime_seven (by decide) (by decide) (by omega)
    (hp.not_seven_dvd_or_four_le_factorization_of_not_three_dvd ho h3)
  rw [Finset.prod_pair (by decide)] at hm; norm_num at hm ⊢; exact hm

/-- Exact Suryanarayana bound for $\gcd(15, n) = 5$:
$H(n) \le \frac{56791}{33612} \mathrm{Re}\,\zeta(3)$. -/
theorem Perfect.abundancyEulerProd_le_riemannZeta_three_of_gcd_fifteen_eq_five {n : ℕ}
    (hp : n.Perfect) (ho : Odd n) (hgcd : Nat.gcd 15 n = 5) :
    n.abundancyEulerProd ≤ (56791 / 33612 : ℝ) * (riemannZeta 3).re := by
  have h3 : ¬ 3 ∣ n := fun h ↦ by have := Nat.dvd_gcd (by decide : 3 ∣ 15) h; omega
  have hq_mem := hp.eulerSpecialPrime_mem_primeFactors ho
  have hq_odd := hp.odd_factorization_eulerSpecialPrime ho
  have hq4 := hp.prime_mod_four_eq_one_of_odd_factorization ho hq_odd
  have he4 := hp.factorization_mod_four_eq_one_of_odd_factorization ho hq_odd
  have hq_cond : 13 ≤ n.eulerSpecialPrime ∨ 2 ≤ n.factorization n.eulerSpecialPrime := by
    by_cases hq5 : n.eulerSpecialPrime = 5
    · refine Or.inr ?_
      have hne1 : n.factorization n.eulerSpecialPrime ≠ 1 := fun hf1 ↦ h3 <| by
        have hd := hp.add_one_div_two_dvd_of_odd_factorization ho hq_mem hq_odd; rwa [hq5] at hd
      omega
    · exact Or.inl ((prime_of_mem_primeFactors hq_mem).thirteen_le_of_mod_four_eq_one_of_ne_five
        hq4 hq5)
  have hm := hp.abundancyEulerProd_le_fourth_pow_mul_riemannZeta_three_re ho (B := 13)
    (by decide) hq_cond (E := {3}) (excl_one prime_three (by decide) h3)
    prime_seven (by decide) (by decide) (fun h ↦ by rw [← h] at hq4; omega)
    (hp.not_seven_dvd_or_four_le_factorization_of_not_three_dvd ho h3)
  rw [Finset.prod_singleton] at hm; norm_num at hm ⊢; exact hm

/-- Exact Suryanarayana bound for $\gcd(15, n) = 3$:
$H(n) \le \frac{3706148208}{2125240975} \mathrm{Re}\,\zeta(3)$. -/
theorem Perfect.abundancyEulerProd_le_riemannZeta_three_of_gcd_fifteen_eq_three {n : ℕ}
    (hp : n.Perfect) (ho : Odd n) (hgcd : Nat.gcd 15 n = 3) :
    n.abundancyEulerProd ≤ (3706148208 / 2125240975 : ℝ) * (riemannZeta 3).re := by
  have h3_dvd : 3 ∣ n := hgcd ▸ Nat.gcd_dvd_right 15 n
  have h5 : ¬ 5 ∣ n := fun h ↦ by have := Nat.dvd_gcd (by decide : 5 ∣ 15) h; omega
  set q := n.eulerSpecialPrime
  have hq_mem : q ∈ n.primeFactors := hp.eulerSpecialPrime_mem_primeFactors ho
  have hq_odd : Odd (n.factorization q) := hp.odd_factorization_eulerSpecialPrime ho
  have hq4 := hp.prime_mod_four_eq_one_of_odd_factorization ho hq_odd
  have hq13 : 13 ≤ q :=
    (prime_of_mem_primeFactors hq_mem).thirteen_le_of_mod_four_eq_one_of_ne_five hq4
      fun hq5 ↦ h5 (hq5 ▸ dvd_of_mem_primeFactors hq_mem)
  obtain ⟨k₃, hk₃⟩ := hp.even_factorization_of_mod_four_ne_one ho (p := 3) (by decide)
  have h3_sq := hp.sq_dvd_of_mod_four_ne_one ho prime_three h3_dvd (by decide)
  have h3_pos := prime_three.factorization_pos_of_dvd hp.2.ne' h3_dvd
  have hE5 := excl_one prime_five (by decide) h5
  have hz_pos := Harmonic.riemannZeta_nat_re_pos (n := 3) (by decide)
  by_cases hv3 : 4 ≤ n.factorization 3
  · have hm := hp.abundancyEulerProd_le_fourth_pow_mul_riemannZeta_three_re ho (B := 13)
      (by decide) (Or.inl hq13) (E := {5}) hE5 prime_three (by decide) (by decide) (by omega)
      (Or.inr hv3)
    rw [Finset.prod_singleton] at hm; norm_num at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hz_pos.le)
  · have hv3_eq2 : n.factorization 3 = 2 := by omega
    by_cases hq_gt : 17 ≤ q ∨ 2 ≤ n.factorization q
    · have hm := hp.abundancyEulerProd_le_excluded_mul_riemannZeta_three_re ho (B := 17)
        (by decide) hq_gt (E := {5}) hE5
      rw [Finset.prod_singleton] at hm; norm_num at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hz_pos.le)
    · push Not at hq_gt
      have hq_eq13 : q = 13 := by omega
      have h7_dvd : 7 ∣ n := by
        have h := hp.add_one_div_two_dvd_of_odd_factorization ho hq_mem hq_odd; rwa [hq_eq13] at h
      obtain ⟨k₇, hk₇⟩ := hp.even_factorization_of_mod_four_ne_one ho (p := 7) (by decide)
      have h7_sq := hp.sq_dvd_of_mod_four_ne_one ho prime_seven h7_dvd (by decide)
      have h7_pos := prime_seven.factorization_pos_of_dvd hp.2.ne' h7_dvd
      by_cases hv7 : 4 ≤ n.factorization 7
      · have hm := hp.abundancyEulerProd_le_fourth_pow_mul_riemannZeta_three_re ho (B := 13)
          (by decide) (Or.inl hq13) (E := {5}) hE5 prime_seven (by decide) (by decide) (by omega)
          (Or.inr hv7)
        rw [Finset.prod_singleton] at hm; norm_num at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hz_pos.le)
      · have hv7_eq2 : n.factorization 7 = 2 := by omega
        have h13_dvd : 13 ∣ n := hq_eq13 ▸ dvd_of_mem_primeFactors hq_mem
        have h19_dvd : 19 ∣ n := hp.odd_dvd_of_factorization_eq_two prime_seven hv7_eq2
          (by decide) (by decide)
        have h19_sq := hp.sq_dvd_of_mod_four_ne_one ho prime_19 h19_dvd (by decide)
        have h11_ndvd : ¬ 11 ∣ n := fun h11 ↦ hp.not_dvd_of_abundant
          abundant_suryanarayana_3_7_11_13_19 <| by
            have h := prime_pow_dvd_mul_five (a₁ := 2) (a₂ := 2) (a₃ := 2) (a₄ := 1) (a₅ := 2)
              prime_three prime_seven prime_eleven prime_13 prime_19 (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) h3_sq h7_sq
              (hp.sq_dvd_of_mod_four_ne_one ho prime_eleven h11 (by decide))
              ((pow_one 13).symm ▸ h13_dvd) h19_sq
            rwa [pow_one] at h
        have h17_ndvd : ¬ 17 ∣ n := fun h17 ↦ hp.not_dvd_of_abundant
          abundant_suryanarayana_3_7_13_17_19 <| by
            have h := prime_pow_dvd_mul_five (a₁ := 2) (a₂ := 2) (a₃ := 1) (a₄ := 2) (a₅ := 2)
              prime_three prime_seven prime_13 prime_17 prime_19 (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) h3_sq h7_sq ((pow_one 13).symm ▸ h13_dvd)
              (hp.sq_dvd_of_ne_eulerSpecialPrime ho
                (mem_primeFactors.mpr ⟨prime_17, h17, hp.2.ne'⟩)
                (by change 17 ≠ q; rw [hq_eq13]; decide)) h19_sq
            rwa [pow_one] at h
        have hm := hp.abundancyEulerProd_le_excluded_mul_riemannZeta_three_re ho (B := 13)
          (by decide) (Or.inl hq13) (E := {5, 11, 17})
          (excl_three prime_five (by decide) h5 prime_eleven (by decide) h11_ndvd
            prime_17 (by decide) h17_ndvd)
        rw [Finset.prod_insert (by decide : 5 ∉ ({11, 17} : Finset ℕ)),
          Finset.prod_pair (by decide)] at hm
        norm_num at hm ⊢; exact hm

/-- Exact Suryanarayana bound for $\gcd(15, n) = 15$:
$H(n) \le \frac{318897}{177023} \mathrm{Re}\,\zeta(3)$. -/
theorem Perfect.abundancyEulerProd_le_riemannZeta_three_of_gcd_fifteen_eq_fifteen {n : ℕ}
    (hp : n.Perfect) (ho : Odd n) (hgcd : Nat.gcd 15 n = 15) :
    n.abundancyEulerProd ≤ (318897 / 177023 : ℝ) * (riemannZeta 3).re := by
  have h15_dvd : 15 ∣ n := hgcd ▸ Nat.gcd_dvd_right 15 n
  have h3_dvd : 3 ∣ n := (by decide : 3 ∣ 15).trans h15_dvd
  have h5_dvd : 5 ∣ n := (by decide : 5 ∣ 15).trans h15_dvd
  have h7_ndvd : ¬ 7 ∣ n := fun h7 ↦ hp.not_one_hundred_five_dvd_of_odd ho <|
    (by decide : (105 : ℕ) = 15 * 7) ▸
      (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd h7
  set q := n.eulerSpecialPrime
  have hq_mem : q ∈ n.primeFactors := hp.eulerSpecialPrime_mem_primeFactors ho
  have hq_odd : Odd (n.factorization q) := hp.odd_factorization_eulerSpecialPrime ho
  have hq4 := hp.prime_mod_four_eq_one_of_odd_factorization ho hq_odd
  have hq5 := (prime_of_mem_primeFactors hq_mem).five_le_of_mod_four_eq_one hq4
  obtain ⟨k₃, hk₃⟩ := hp.even_factorization_of_mod_four_ne_one ho (p := 3) (by decide)
  have h3_sq := hp.sq_dvd_of_mod_four_ne_one ho prime_three h3_dvd (by decide)
  have h3_pos := prime_three.factorization_pos_of_dvd hp.2.ne' h3_dvd
  have hE7 := excl_one prime_seven (by decide) h7_ndvd
  have hz_pos := Harmonic.riemannZeta_nat_re_pos (n := 3) (by decide)
  by_cases hv3 : 4 ≤ n.factorization 3
  · have hm := hp.abundancyEulerProd_le_fourth_pow_mul_riemannZeta_three_re ho (B := 5)
      (by decide) (Or.inl hq5) (E := {7}) hE7 prime_three (by decide) (by decide)
      (fun h ↦ by change 3 = q at h; rw [← h] at hq4; omega) (Or.inr hv3)
    rw [Finset.prod_singleton] at hm; norm_num at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hz_pos.le)
  · have hv3_eq2 : n.factorization 3 = 2 := by omega
    by_cases hq_gt : q ≠ 5 ∨ 2 ≤ n.factorization q
    · have hm := hp.abundancyEulerProd_le_excluded_mul_riemannZeta_three_re ho (B := 13)
        (by decide) (hq_gt.imp (fun hne5 ↦
          (prime_of_mem_primeFactors hq_mem).thirteen_le_of_mod_four_eq_one_of_ne_five hq4 hne5) id)
        (E := {7}) hE7
      rw [Finset.prod_singleton] at hm; norm_num at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hz_pos.le)
    · push Not at hq_gt
      have hq_eq5 : q = 5 := hq_gt.1
      have h13_dvd : 13 ∣ n :=
        hp.odd_dvd_of_factorization_eq_two prime_three hv3_eq2 (by decide) (by decide)
      have h11_ndvd : ¬ 11 ∣ n := fun h11 ↦
        hp.not_two_thousand_one_hundred_forty_five_dvd_of_odd ho <|
          (by decide : (2145 : ℕ) = 15 * (11 * 13)) ▸
            coprime_dvd_mul_three (by decide) (by decide) h15_dvd h11 h13_dvd
      have h13_ne_q : 13 ≠ n.eulerSpecialPrime := by change 13 ≠ q; rw [hq_eq5]; decide
      obtain ⟨k₁₃, hk₁₃⟩ := hp.even_factorization_of_ne ho h13_ne_q
      have h13_sq := hp.sq_dvd_of_ne_eulerSpecialPrime ho
        (mem_primeFactors.mpr ⟨prime_13, h13_dvd, hp.2.ne'⟩) h13_ne_q
      have h13_pos := prime_13.factorization_pos_of_dvd hp.2.ne' h13_dvd
      by_cases hv13 : 4 ≤ n.factorization 13
      · have hm := hp.abundancyEulerProd_le_fourth_pow_mul_riemannZeta_three_re ho (B := 5)
          (by decide) (Or.inl hq5) (E := {7, 11})
          (excl_two prime_seven (by decide) h7_ndvd prime_eleven (by decide) h11_ndvd)
          prime_13 (by decide) (by decide) h13_ne_q (Or.inr hv13)
        rw [Finset.prod_pair (by decide)] at hm; norm_num at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hz_pos.le)
      · have hv13_eq2 : n.factorization 13 = 2 := by omega
        have h61_dvd : 61 ∣ n := hp.odd_dvd_of_factorization_eq_two prime_13 hv13_eq2
          (by decide) (by decide)
        have h61_sq := hp.sq_dvd_of_ne_eulerSpecialPrime ho
          (mem_primeFactors.mpr ⟨prime_61, h61_dvd, hp.2.ne'⟩)
          (by change 61 ≠ q; rw [hq_eq5]; decide)
        have h19_ndvd : ¬ 19 ∣ n := fun h19 ↦ hp.not_dvd_of_abundant
          abundant_suryanarayana_3_5_13_19_61 <| by
            have h := prime_pow_dvd_mul_five (a₁ := 2) (a₂ := 1) (a₃ := 2) (a₄ := 2) (a₅ := 2)
              prime_three prime_five prime_13 prime_19 prime_61 (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) h3_sq ((pow_one 5).symm ▸ h5_dvd) h13_sq
              (hp.sq_dvd_of_mod_four_ne_one ho prime_19 h19 (by decide)) h61_sq
            rwa [pow_one] at h
        have hm := hp.abundancyEulerProd_le_excluded_mul_riemannZeta_three_re ho (B := 5)
          (by decide) (Or.inl hq5) (E := {7, 11, 19})
          (excl_three prime_seven (by decide) h7_ndvd prime_eleven (by decide) h11_ndvd
            prime_19 (by decide) h19_ndvd)
        rw [Finset.prod_insert (by decide : 7 ∉ ({11, 19} : Finset ℕ)),
          Finset.prod_pair (by decide)] at hm
        norm_num at hm ⊢; exact hm

/-- Suryanarayana's decimal bound for $\gcd(15, n) = 1$: $H(n) < 2.014754$. -/
theorem Perfect.abundancyEulerProd_lt_of_odd_of_gcd_fifteen_eq_one {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) (hgcd : Nat.gcd 15 n = 1) : n.abundancyEulerProd < 2.014754 := by
  have h1 := hp.abundancyEulerProd_le_riemannZeta_three_of_gcd_fifteen_eq_one ho hgcd
  have hz := Harmonic.riemannZeta_three_re_lt_d20; norm_num at hz; linarith

/-- Suryanarayana's decimal bound for $\gcd(15, n) = 3$: $H(n) < 2.096234$. -/
theorem Perfect.abundancyEulerProd_lt_of_odd_of_gcd_fifteen_eq_three {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) (hgcd : Nat.gcd 15 n = 3) : n.abundancyEulerProd < 2.096234 := by
  have h1 := hp.abundancyEulerProd_le_riemannZeta_three_of_gcd_fifteen_eq_three ho hgcd
  have hz := Harmonic.riemannZeta_three_re_lt_d20; norm_num at hz; linarith

/-- Suryanarayana's decimal bound for $\gcd(15, n) = 5$: $H(n) < 2.031002$. -/
theorem Perfect.abundancyEulerProd_lt_of_odd_of_gcd_fifteen_eq_five {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) (hgcd : Nat.gcd 15 n = 5) : n.abundancyEulerProd < 2.031002 := by
  have h1 := hp.abundancyEulerProd_le_riemannZeta_three_of_gcd_fifteen_eq_five ho hgcd
  have hz := Harmonic.riemannZeta_three_re_lt_d20; norm_num at hz; linarith

/-- Suryanarayana's decimal bound for $\gcd(15, n) = 15$: $H(n) < 2.165439$. -/
theorem Perfect.abundancyEulerProd_lt_of_odd_of_gcd_fifteen_eq_fifteen {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) (hgcd : Nat.gcd 15 n = 15) : n.abundancyEulerProd < 2.165439 := by
  have h1 := hp.abundancyEulerProd_le_riemannZeta_three_of_gcd_fifteen_eq_fifteen ho hgcd
  have hz := Harmonic.riemannZeta_three_re_lt_d20; norm_num at hz; linarith

/-- Unconditional Suryanarayana bound: every odd perfect number satisfies $H(n) < 2.165439$. -/
theorem Perfect.abundancyEulerProd_lt_of_odd {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.abundancyEulerProd < 2.165439 := by
  have hmem := gcd_fifteen_mem n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h3 | h5 | h15
  · linarith [hp.abundancyEulerProd_lt_of_odd_of_gcd_fifteen_eq_one ho h1]
  · linarith [hp.abundancyEulerProd_lt_of_odd_of_gcd_fifteen_eq_three ho h3]
  · linarith [hp.abundancyEulerProd_lt_of_odd_of_gcd_fifteen_eq_five ho h5]
  · exact hp.abundancyEulerProd_lt_of_odd_of_gcd_fifteen_eq_fifteen ho h15

end SuryanarayanaRatioAndEulerProductBounds

section PerisastriAndCohenBounds

private lemma euler_factor_le_exp_four_thirds {p : ℕ} (hp : 3 ≤ p) :
    (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (4 / (3 * (p : ℝ))) := by
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  set t : ℝ := (p : ℝ) - 3
  have ht : 0 ≤ t := by linarith
  have hpoly : (p : ℝ) / ((p : ℝ) - 1) ≤ (1 + 4 / (9 * (p : ℝ))) ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have hdiff : (1 + 4 / (9 * (p : ℝ))) ^ 3 * ((p : ℝ) - 1) - (p : ℝ) =
        (243 * t ^ 3 + 1647 * t ^ 2 + 2953 * t + 533) / (729 * (p : ℝ) ^ 3) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpt : (p : ℝ) = t + 3 := by dsimp [t]; ring
      field_simp [hp0]; rw [hpt]; ring
    have hnn : 0 ≤ (243 * t ^ 3 + 1647 * t ^ 2 + 2953 * t + 533) / (729 * (p : ℝ) ^ 3) := by
      positivity
    linarith
  have hexp1 : 1 + 4 / (9 * (p : ℝ)) ≤ Real.exp (4 / (9 * (p : ℝ))) := by
    linarith [Real.add_one_le_exp (4 / (9 * (p : ℝ)))]
  calc (p : ℝ) / ((p : ℝ) - 1) ≤ (1 + 4 / (9 * (p : ℝ))) ^ 3 := hpoly
    _ ≤ Real.exp (4 / (9 * (p : ℝ))) ^ 3 := pow_le_pow_left₀ (by positivity) hexp1 3
    _ = Real.exp ((3 : ℕ) * (4 / (9 * (p : ℝ)))) := (Real.exp_natCast_mul 3 _).symm
    _ = Real.exp (4 / (3 * (p : ℝ))) := by push_cast; congr 1; ring

/-- Every non-deficient integer $n$ ($2 \le I(n)$) satisfies $1 / 2 < T(n)$. -/
theorem one_div_two_lt_primeRecipSum_of_two_le_abundancyIndex {n : ℕ}
    (h : 2 ≤ n.abundancyIndex) : 1 / 2 < n.primeRecipSum := by
  have hn2 : 2 ≤ n := two_le_of_two_le_abundancyIndex h
  by_cases h2 : 2 ∣ n
  · have h2_mem : 2 ∈ n.primeFactors := mem_primeFactors.mpr ⟨prime_two, h2, by omega⟩
    have hcard := (minFac_prime (by omega)).two_le.trans
      (minFac_le_card_primeFactors_of_two_le_abundancyIndex h)
    have hne : (n.primeFactors.erase 2).Nonempty := by
      have := Finset.card_erase_of_mem h2_mem; exact Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_er⟩ := hne
    have hp_pos : (0 : ℝ) < 1 / (p : ℝ) := by
      have := (prime_of_mem_primeFactors (mem_of_mem_erase hp_er)).pos; positivity
    rw [primeRecipSum_def, ← Finset.add_sum_erase _ _ h2_mem]
    have hsum_ge := Finset.single_le_sum (f := fun r : ℕ ↦ (1 : ℝ) / (r : ℝ))
      (fun _ _ ↦ by positivity) hp_er
    linarith [show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
  · have ho : Odd n := Nat.odd_iff.mpr (by omega)
    have hH_gt := two_lt_abundancyEulerProd_of_two_le_abundancyIndex h
    have hH_le : n.abundancyEulerProd ≤ Real.exp ((4 / 3 : ℝ) * n.primeRecipSum) := by
      rw [abundancyEulerProd_def, primeRecipSum_def, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun p hm ↦ ?_) (fun p hm ↦ ?_)
      · have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (prime_of_mem_primeFactors hm).one_lt
        exact div_nonneg (by positivity) (by linarith)
      · rw [show (4 / 3 : ℝ) * (1 / (p : ℝ)) = 4 / (3 * (p : ℝ)) by ring]
        exact euler_factor_le_exp_four_thirds (odd_and_three_le_of_odd_of_mem_primeFactors ho hm).2
    have hlog_lt := Real.log_lt_log (by norm_num) (hH_gt.trans_le hH_le)
    rw [Real.log_exp] at hlog_lt; linarith [Real.log_two_gt_d9]

/-- **Perisastri (1958)**: every perfect number $n$ satisfies $1 / 2 < T(n)$. -/
theorem Perfect.one_div_two_lt_primeRecipSum {n : ℕ} (hp : n.Perfect) :
    1 / 2 < n.primeRecipSum :=
  one_div_two_lt_primeRecipSum_of_two_le_abundancyIndex hp.abundancyIndex_eq_two.ge

private lemma pow_six_le_exp_neg {x : ℝ} (hx : x ≤ 6) :
    (1 - x / 6) ^ 6 ≤ Real.exp (-x) := by
  have h1 : 1 - x / 6 ≤ Real.exp (-x / 6) := by linarith [Real.add_one_le_exp (-x / 6)]
  calc (1 - x / 6) ^ 6 ≤ Real.exp (-x / 6) ^ 6 := pow_le_pow_left₀ (by linarith) h1 6
    _ = Real.exp ((6 : ℕ) * (-x / 6)) := (Real.exp_natCast_mul 6 _).symm
    _ = Real.exp (-x) := by push_cast; congr 1; ring

private lemma one_sub_seven_div_twelve_sq_le_mul_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (7 / 12 : ℝ) * x ^ 2 ≤ (1 + x) * Real.exp (-x) := by
  have hpoly : 1 - (7 / 12 : ℝ) * x ^ 2 ≤ (1 + x) * (1 - x / 6) ^ 6 := by
    have hdiff : (1 + x) * (1 - x / 6) ^ 6 - (1 - (7 / 12 : ℝ) * x ^ 2) =
        x ^ 3 / (12 * 6 ^ 6) *
          ((181440 - 45360 * x) + x ^ 2 * (6048 - 420 * x) + 12 * x ^ 4) := by ring
    have h4 : 0 ≤ (181440 - 45360 * x) + x ^ 2 * (6048 - 420 * x) + 12 * x ^ 4 := by
      have : 0 ≤ 6048 - 420 * x := by linarith
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    linarith [mul_nonneg (show (0 : ℝ) ≤ x ^ 3 / (12 * 6 ^ 6) by positivity) h4]
  exact hpoly.trans (mul_le_mul_of_nonneg_left (pow_six_le_exp_neg (by linarith)) (by linarith))

private lemma one_add_two_div_nine_sq_le_geom_sq_mul_exp_neg {p : ℝ} (hp : 3 ≤ p) :
    1 + 2 / (9 * p ^ 2) ≤ (1 + 1 / p + 1 / p ^ 2) * Real.exp (-1 / p) := by
  set x : ℝ := 1 / p
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx3 : x ≤ 1 / 3 := by dsimp [x]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set y : ℝ := 1 / 3 - x
  have hy0 : 0 ≤ y := sub_nonneg.mpr hx3
  have htrunc : 1 - x + 5 / 12 * x ^ 2 - 5 / 54 * x ^ 3 ≤ (1 - x / 6) ^ 6 := by
    have hdiff : (1 - x / 6) ^ 6 - (1 - x + 5 / 12 * x ^ 2 - 5 / 54 * x ^ 3) =
        (x / 6) ^ 4 * (((x / 6) - 3) ^ 2 + 6) := by ring
    have hnn : 0 ≤ (x / 6) ^ 4 * (((x / 6) - 3) ^ 2 + 6) := by positivity
    linarith
  have hpoly : 1 + 2 / 9 * x ^ 2 ≤ (1 + x + x ^ 2) * (1 - x + 5 / 12 * x ^ 2 - 5 / 54 * x ^ 3) := by
    have hdiff : (1 + x + x ^ 2) * (1 - x + 5 / 12 * x ^ 2 - 5 / 54 * x ^ 3) -
        (1 + 2 / 9 * x ^ 2) = x ^ 2 / 2916 * (5 + 1431 * y + 675 * y ^ 2 + 270 * y ^ 3) := by
      dsimp [y]; ring
    have hnn : 0 ≤ x ^ 2 / 2916 * (5 + 1431 * y + 675 * y ^ 2 + 270 * y ^ 3) := by positivity
    linarith
  have hexp : (1 - x / 6) ^ 6 ≤ Real.exp (-1 / p) := by
    have hrew : -x = -1 / p := by dsimp [x]; ring
    exact hrew ▸ pow_six_le_exp_neg (by linarith)
  have hrew1 : 1 + 2 / (9 * p ^ 2) = 1 + 2 / 9 * x ^ 2 := by dsimp [x]; ring
  have hrew2 : 1 + 1 / p + 1 / p ^ 2 = 1 + x + x ^ 2 := by dsimp [x]; ring
  rw [hrew1, hrew2]
  exact hpoly.trans (mul_le_mul_of_nonneg_left (htrunc.trans hexp) (by positivity))

private lemma one_lt_paired_exp_neg {p q : ℝ} (hp : 3 ≤ p) (hq : 2 * p - 1 ≤ q) :
    1 < ((1 + 1 / p + 1 / p ^ 2) * Real.exp (-1 / p)) * ((1 + 1 / q) * Real.exp (-1 / q)) := by
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 * p - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hp_lb := one_add_two_div_nine_sq_le_geom_sq_mul_exp_neg hp
  have hq_lb : 1 - (7 / 12 : ℝ) * (1 / (2 * p - 1)) ^ 2 ≤ (1 + 1 / q) * Real.exp (-1 / q) := by
    have hmono : (1 / q) ^ 2 ≤ (1 / (2 * p - 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le h2p_pos hq) 2
    have h1q : 1 / q ≤ 1 := by rw [div_le_one hq_pos]; linarith
    have hb := one_sub_seven_div_twelve_sq_le_mul_exp_neg (x := 1 / q) (by positivity) h1q
    rw [show -(1 / q) = -1 / q by ring] at hb; linarith
  have hprod_gt : 1 < (1 + 2 / (9 * p ^ 2)) * (1 - (7 / 12 : ℝ) * (1 / (2 * p - 1)) ^ 2) := by
    set t : ℝ := p - 3
    have ht : 0 ≤ t := by linarith
    have hdiff : (1 + 2 / (9 * p ^ 2)) * (1 - (7 / 12 : ℝ) * (1 / (2 * p - 1)) ^ 2) - 1 =
        (33 * t ^ 2 + 102 * t + 19) / (108 * p ^ 2 * (2 * p - 1) ^ 2) := by
      have hp0 : p ≠ 0 := hp_pos.ne'
      have h2p0 : 2 * p - 1 ≠ 0 := h2p_pos.ne'
      field_simp [hp0, h2p0]
      have hpt : p = t + 3 := by dsimp [t]; ring
      rw [hpt]; ring
    have hpos : 0 < (33 * t ^ 2 + 102 * t + 19) / (108 * p ^ 2 * (2 * p - 1) ^ 2) := by positivity
    linarith
  have hfac2_nn : 0 ≤ 1 - (7 / 12 : ℝ) * (1 / (2 * p - 1)) ^ 2 := by
    have : (1 / (2 * p - 1)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith)) 2
    nlinarith
  exact hprod_gt.trans_le (mul_le_mul hp_lb hq_lb hfac2_nn (by positivity))

private lemma one_add_inv_le_abundancyIndex_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    1 + 1 / (p : ℝ) ≤ ((p ^ a).abundancyIndex : ℝ) := by
  rw [hp.cast_abundancyIndex_pow_eq_geom_sum_real a]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ (1 : ℝ) / (p : ℝ) ^ i)
    (Finset.range_mono (by omega : 2 ≤ a + 1)) (fun _ _ _ ↦ by positivity)
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one]
    using hle

private lemma one_add_inv_add_sq_le_abundancyIndex_pow {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 ≤ ((p ^ a).abundancyIndex : ℝ) := by
  rw [hp.cast_abundancyIndex_pow_eq_geom_sum_real a]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ (1 : ℝ) / (p : ℝ) ^ i)
    (Finset.range_mono (by omega : 3 ≤ a + 1)) (fun _ _ _ ↦ by positivity)
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one]
    using hle

/-- **Cohen (1978)**: every odd perfect number $n$ satisfies $T(n) < \log 2$. -/
theorem Perfect.primeRecipSum_lt_log_two_of_odd {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.primeRecipSum < Real.log 2 := by
  set q := n.eulerSpecialPrime; set p₁ := n.minFac
  have hn0 : n ≠ 0 := hp.2.ne'
  have hq_mem : q ∈ n.primeFactors := hp.eulerSpecialPrime_mem_primeFactors ho
  have hq_odd : Odd (n.factorization q) := hp.odd_factorization_eulerSpecialPrime ho
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
  have hp₁_pr : p₁.Prime := minFac_prime (by have := hp.primitiveNonDeficient.two_le; omega)
  have hp₁_mem : p₁ ∈ n.primeFactors := mem_primeFactors.mpr ⟨hp₁_pr, minFac_dvd n, hn0⟩
  have hp₁_lt_q : p₁ < q := hp.minFac_lt_eulerSpecialPrime ho
  have hp₁_in_er : p₁ ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hp₁_lt_q.ne, hp₁_mem⟩
  have h2p₁_le := hp.two_mul_minFac_sub_one_le_of_odd_factorization ho hq_mem hq_odd
  have hp₁_ge3 : 3 ≤ p₁ := (odd_and_three_le_of_odd_of_mem_primeFactors ho hp₁_mem).2
  have hp₁_e_ge2 : 2 ≤ n.factorization p₁ := by
    obtain ⟨k, hk⟩ := hp.even_factorization_of_ne ho hp₁_lt_q.ne
    have := hp₁_pr.factorization_pos_of_dvd hn0 (minFac_dvd n); omega
  have hpair_gt : 1 < (((p₁ ^ n.factorization p₁).abundancyIndex : ℝ) * Real.exp (-1 / (p₁ : ℝ))) *
      (((q ^ n.factorization q).abundancyIndex : ℝ) * Real.exp (-1 / (q : ℝ))) := by
    have h2p₁_r : 2 * (p₁ : ℝ) - 1 ≤ (q : ℝ) := by
      have hcast : ((2 * p₁ - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr h2p₁_le
      rw [Nat.cast_sub (by omega), Nat.cast_mul] at hcast; simpa using hcast
    have hp₁_nn : 0 ≤ ((p₁ ^ n.factorization p₁).abundancyIndex : ℝ) :=
      Rat.cast_nonneg.mpr (abundancyIndex_pos (pow_pos hp₁_pr.pos _)).le
    exact (one_lt_paired_exp_neg (Nat.ofNat_le_cast.mpr hp₁_ge3) h2p₁_r).trans_le
      (mul_le_mul (mul_le_mul_of_nonneg_right
          (one_add_inv_add_sq_le_abundancyIndex_pow hp₁_pr hp₁_e_ge2) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right
          (one_add_inv_le_abundancyIndex_pow hq_pr hq_odd.pos) (Real.exp_pos _).le)
        (by positivity) (mul_nonneg hp₁_nn (Real.exp_pos _).le))
  have hrest_ge : 1 ≤ ∏ p ∈ (n.primeFactors.erase q).erase p₁,
      ((p ^ n.factorization p).abundancyIndex : ℝ) * Real.exp (-1 / (p : ℝ)) := by
    refine Finset.one_le_prod₀ fun p hm ↦ ?_
    have hpm := mem_of_mem_erase (mem_of_mem_erase hm)
    have hpr := prime_of_mem_primeFactors hpm
    have hp3 := (odd_and_three_le_of_odd_of_mem_primeFactors ho hpm).2
    have hpe : 2 ≤ n.factorization p := by
      obtain ⟨k, hk⟩ := hp.even_factorization_of_ne ho (ne_of_mem_erase (mem_of_mem_erase hm))
      have := hpr.factorization_pos_of_dvd hn0 (dvd_of_mem_primeFactors hpm); omega
    have h1lt : (1 : ℝ) ≤ 1 + 2 / (9 * (p : ℝ) ^ 2) := by
      linarith [show (0 : ℝ) ≤ 2 / (9 * (p : ℝ) ^ 2) by positivity]
    exact h1lt.trans ((one_add_two_div_nine_sq_le_geom_sq_mul_exp_neg
      (Nat.ofNat_le_cast.mpr hp3)).trans
        (mul_le_mul_of_nonneg_right (one_add_inv_add_sq_le_abundancyIndex_pow hpr hpe)
          (Real.exp_pos _).le))
  have hprod_eq : 2 * Real.exp (-n.primeRecipSum) = ∏ p ∈ n.primeFactors,
      ((p ^ n.factorization p).abundancyIndex : ℝ) * Real.exp (-1 / (p : ℝ)) := by
    have hI : (n.abundancyIndex : ℝ) = 2 := by exact_mod_cast hp.abundancyIndex_eq_two
    rw [← hI, abundancyIndex_eq_prod_primeFactors hn0, Rat.cast_prod, primeRecipSum_def,
      ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by congr 2; ring
  have hgt1 : 1 < 2 * Real.exp (-n.primeRecipSum) := by
    rw [hprod_eq, ← Finset.mul_prod_erase _ _ hq_mem, ← Finset.mul_prod_erase _ _ hp₁_in_er,
      ← mul_assoc, mul_comm (_ * Real.exp (-1 / (q : ℝ)))]
    have hmul := mul_le_mul_of_nonneg_left hrest_ge (zero_le_one.trans hpair_gt.le)
    rw [mul_one] at hmul
    exact hpair_gt.trans_le hmul
  have hexp_lt : Real.exp n.primeRecipSum < 2 := by
    rw [Real.exp_neg] at hgt1
    have hpos := Real.exp_pos n.primeRecipSum
    have := mul_lt_mul_of_pos_right hgt1 hpos
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
  rw [← Real.log_exp n.primeRecipSum]
  exact Real.log_lt_log (Real.exp_pos _) hexp_lt

/-- **Perisastri (1958)**: every odd perfect number $n$ satisfies $T(n) < 2 \log(\pi / 2)$. -/
theorem Perfect.primeRecipSum_lt_two_mul_log_pi_div_two_of_odd {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) : n.primeRecipSum < 2 * Real.log (Real.pi / 2) := by
  have hpi : (3 : ℝ) < Real.pi := by linarith [Harmonic.pi_gt_d20_rat]
  have hlog : Real.log 2 < 2 * Real.log (Real.pi / 2) := by
    rw [show (2 : ℝ) * Real.log (Real.pi / 2) = Real.log ((Real.pi / 2) ^ 2) by
      rw [Real.log_pow]; push_cast; rfl]
    exact Real.log_lt_log (by norm_num) (by nlinarith)
  exact (hp.primeRecipSum_lt_log_two_of_odd ho).trans hlog

/-- Decimal upper bound: every odd perfect number $n$ satisfies $T(n) < 0.693148$. -/
theorem Perfect.primeRecipSum_lt_of_odd {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.primeRecipSum < 0.693148 :=
  (hp.primeRecipSum_lt_log_two_of_odd ho).trans (by linarith [Real.log_two_lt_d9])

end PerisastriAndCohenBounds

end Nat
