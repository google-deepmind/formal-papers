module

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Odd Abundancy, Euler's Odd Perfect Factor Theorem, Servais's Inequality, and Nielsen's Bound

This module develops unconditional arithmetic foundations for odd abundant and odd perfect numbers
together with Pace P. Nielsen's prime-factor lower bound $\omega(n) \ge 10$ (2015) and its
structural consequences:
* multiplicative $\sigma_1$ bridges, characterizations of `Nat.Perfect` ($I(n) = 2$) and
  `Nat.Deficient` ($\sigma_1(v) < 2 v$), proper-divisor deficiency, and Euler's odd perfect factor
  decomposition $n = q^e m^2$ ($q$ prime, $q \equiv e \equiv 1 \pmod 4$, $e \ge 1$, $\gcd(q,m)=1$);
* Servais's inequality $n.\mathrm{minFac} \le \lvert n.\mathrm{primeFactors} \rvert$ ($2 \le I(n)$)
  and an algebraic proof that $945 = 3^3 \cdot 5 \cdot 7$ is the least odd number with $I(n) \ge 2$;
* `Nat.HasOddAbundancyPrimeFactorsLowerBound`, unconditional witnesses at $(2, 3)$ and
  $(128 / 63, 4)$, `Nat.NielsenOddPerfectPrimeFactorBound` (whose unconditional proof uses $2$-adic
  excess-quotient Diophantine parametrization, Bang–Zsigmondy and Ljunggren–Nagell cyclotomic
  descent, and a million-node Cunningham branch-and-bound tree, *Math. Comp.* 84, 2015), radical
  and magnitude bounds, exact valuation $v_q(\sigma_1(m^2)) = e$, and $q$-coprime components.

## Main declarations

- `Nat.perfect_iff_abundancyIndex_eq_two`, `Nat.deficient_iff_sigma_one_lt_two_mul`,
  `Nat.Perfect.deficient_of_mem_properDivisors`, `Nat.Perfect.exists_eq_prime_pow_mul_sq_of_odd`.
- `Nat.minFac_le_card_primeFactors_of_two_le_abundancyIndex`,
  `Nat.abundancyIndex_nine_hundred_forty_five`, `Nat.abundant_nine_hundred_forty_five`,
  `Nat.nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex`.
- `Nat.HasOddAbundancyPrimeFactorsLowerBound`, `Nat.NielsenOddPerfectPrimeFactorBound`,
  `Nat.nine_le_card_primeFactors_of_nielsen`, `Nat.prod_nth_prime_succ_le_radical_of_odd`,
  `Nat.le_of_nielsen`, `Nat.le_base_of_nielsen`,
  `Nat.factorization_sigma_one_sq_eq_of_odd_perfect`,
  `Nat.exists_finset_card_ge_four_not_dvd_sigma_of_nielsen`.

## References

* Richard Fearon, Henry Foushee, Benjamin Porosoff, Alexander Skula, Joshua Zelinsky, et al.,
  *Complete characterization of $2$-near perfect numbers with exactly 2 prime factors*,
  arXiv:2508.06651 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.sigma ArithmeticFunction.omega

section EulerAndServaisFoundations

/-- Multiplicativity of the sum-of-divisors function $\sigma_1$ on coprime natural numbers. -/
theorem Coprime.sigma_one_mul {m n : ℕ} (h : m.Coprime n) : σ 1 (m * n) = σ 1 m * σ 1 n :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

/-- Multiplicativity of $\sigma_1$ across prime-power products over a finite set of primes. -/
theorem sigma_one_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ) :
    σ 1 (∏ p ∈ S, p ^ f p) = ∏ p ∈ S, σ 1 (p ^ f p) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    have hp : p.Prime := hS p (mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (mem_cons_of_mem hq)
    have hcop : (p ^ f p).Coprime (∏ q ∈ T, q ^ f q) := Coprime.prod_right fun q hq ↦
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ hpT
        (((prime_dvd_prime_iff_eq hp (hT q hq)).mp hd) ▸ hq)).pow _ _
    rw [prod_cons, prod_cons, hcop.sigma_one_mul, ih hT]

/-- Every prime $p$ is coprime to $\sigma_1(p^e)$ for every $e \in \mathbb{N}$. -/
theorem Prime.coprime_sigma_one_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : p.Coprime (σ 1 (p ^ e)) := by
  cases e with
  | zero => simp
  | succ m => rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one]; simp

/-- A perfect number $n$ satisfies $\sigma_1(n) = 2 n$. -/
theorem Perfect.sigma_one_eq_two_mul {n : ℕ} (hp : n.Perfect) : σ 1 n = 2 * n :=
  ArithmeticFunction.sigma_one_apply n ▸ (perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp

/-- A natural number $n$ is perfect if and only if its abundancy index equals $2$. -/
theorem perfect_iff_abundancyIndex_eq_two {n : ℕ} : n.Perfect ↔ n.abundancyIndex = 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Perfect, abundancyIndex]
  · rw [perfect_iff_sum_divisors_eq_two_mul (pos_of_ne_zero hn), abundancyIndex,
      div_eq_iff (Nat.cast_ne_zero.mpr hn)]
    exact_mod_cast Iff.rfl

/-- Every perfect number has abundancy index $2$. -/
theorem Perfect.abundancyIndex_eq_two {n : ℕ} (hp : n.Perfect) : n.abundancyIndex = 2 :=
  perfect_iff_abundancyIndex_eq_two.mp hp

/-- A natural number $v$ is deficient if and only if $\sigma_1(v) < 2 v$. -/
theorem deficient_iff_sigma_one_lt_two_mul {v : ℕ} : v.Deficient ↔ σ 1 v < 2 * v := by
  rw [ArithmeticFunction.sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self, Deficient]
  omega

/-- Every proper divisor of a perfect number is deficient. -/
theorem Perfect.deficient_of_mem_properDivisors {n v : ℕ} (hp : n.Perfect)
    (hv : v ∈ n.properDivisors) : v.Deficient := by
  rw [deficient_iff_sigma_one_lt_two_mul, ArithmeticFunction.sigma_one_apply]
  have hv_pos : 0 < v := pos_of_mem_properDivisors hv
  obtain ⟨⟨k, hk⟩, hv_lt⟩ := mem_properDivisors.mp hv
  have hk_gt : 1 < k := by by_contra! hle; have := Nat.mul_le_mul_left v hle; omega
  let S : Finset ℕ := v.divisors.map ⟨(· * k), mul_left_injective₀ (by omega)⟩
  have hS_sub : S ⊆ n.divisors := fun x hx ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
    exact mem_divisors.mpr ⟨hk ▸ mul_dvd_mul_right (dvd_of_mem_divisors hd) k, hp.2.ne'⟩
  have h1_notMem : 1 ∉ S := fun hmem ↦ by
    obtain ⟨d, _, hdk⟩ := Finset.mem_map.mp hmem; have := eq_one_of_mul_eq_one_left hdk; omega
  have hsum_le : ∑ x ∈ insert 1 S, x ≤ ∑ x ∈ n.divisors, x := Finset.sum_le_sum_of_subset
    (Finset.insert_subset_iff.mpr ⟨one_mem_divisors.mpr hp.2.ne', hS_sub⟩)
  rw [Finset.sum_insert h1_notMem, show ∑ x ∈ S, x = (∑ d ∈ v.divisors, d) * k by
    simp [S, Finset.sum_mul], (perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp, hk] at hsum_le
  exact Nat.lt_of_mul_lt_mul_right (a := k) (by linarith)

/-- For $n = q^e m^2$ perfect with $q$ prime and $\gcd(q, m) = 1$, $q^e \mid \sigma_1(m^2)$. -/
theorem Perfect.prime_pow_dvd_sigma_one_sq_of_eq_prime_pow_mul_sq {n q e m : ℕ}
    (hp : n.Perfect) (hq : q.Prime) (hcop : q.Coprime m) (hn : n = q ^ e * m ^ 2) :
    q ^ e ∣ σ 1 (m ^ 2) := by
  have hdvd : q ^ e ∣ σ 1 (q ^ e) * σ 1 (m ^ 2) := ⟨2 * m ^ 2, by
    rw [← (hcop.pow e 2).sigma_one_mul, ← hn, hp.sigma_one_eq_two_mul, hn]; ring⟩
  exact ((hq.coprime_sigma_one_pow e).pow_left e).dvd_of_dvd_mul_left hdvd

/-- If $q$ is prime and $\gcd(q, m) = 1$, then $q \notin m.\mathrm{primeFactors}$. -/
theorem Prime.notMem_primeFactors_of_coprime {q m : ℕ} (hq : q.Prime) (hcop : q.Coprime m) :
    q ∉ m.primeFactors :=
  fun hm ↦ hq.coprime_iff_not_dvd.mp hcop (dvd_of_mem_primeFactors hm)

/-- If $q$ is prime and $\gcd(q, m) = 1$, then $m \ne 0$. -/
theorem ne_zero_of_prime_of_coprime {q m : ℕ} (hq : q.Prime) (hcop : q.Coprime m) : m ≠ 0 := by
  rintro rfl; exact hq.ne_one (by simpa using hcop)

/-- For $n = q^e m^2$ with $q$ prime, $\gcd(q, m) = 1$, and $e \ne 0$,
$n.\mathrm{primeFactors} = \{q\} \cup m.\mathrm{primeFactors}$. -/
theorem primeFactors_eq_insert_of_eq_prime_pow_mul_sq {n q e m : ℕ}
    (hq : q.Prime) (hcop : q.Coprime m) (he : e ≠ 0) (hn : n = q ^ e * m ^ 2) :
    n.primeFactors = insert q m.primeFactors := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  rw [hn, primeFactors_mul (pow_ne_zero e hq.ne_zero) (pow_ne_zero 2 hm0),
    primeFactors_pow_succ, primeFactors_prime_pow he hq, singleton_union]

/-- For $n = q^e m^2$ with $q$ prime, $\gcd(q, m) = 1$, and $e \ne 0$,
$\lvert n.\mathrm{primeFactors} \rvert = \lvert m.\mathrm{primeFactors} \rvert + 1$. -/
theorem card_primeFactors_of_eq_prime_pow_mul_sq {n q e m : ℕ}
    (hq : q.Prime) (hcop : q.Coprime m) (he : e ≠ 0) (hn : n = q ^ e * m ^ 2) :
    n.primeFactors.card = m.primeFactors.card + 1 := by
  rw [primeFactors_eq_insert_of_eq_prime_pow_mul_sq hq hcop he hn,
    Finset.card_insert_of_notMem (hq.notMem_primeFactors_of_coprime hcop)]

private lemma sigma_one_odd_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    σ 1 (p ^ a) % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one, Nat.add_mod, Nat.mul_mod,
      odd_iff.mp ho, ih]
    omega

private lemma sigma_one_prime_pow_two_mul_add_one {q : ℕ} (hq : q.Prime) (k : ℕ) :
    σ 1 (q ^ (2 * k + 1)) = (1 + q) * ∑ j ∈ range (k + 1), (q ^ 2) ^ j := by
  induction k with
  | zero =>
    have h0 := ArithmeticFunction.sigma_prime_pow_succ (j := 1) hq 0
    simp only [zero_add, pow_one, pow_zero, ArithmeticFunction.sigma_one, mul_one] at h0
    simp [h0, add_comm]
  | succ m ih =>
    have hs1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    have hs2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    have hgeom : ∑ j ∈ range (m + 1 + 1), (q ^ 2) ^ j =
        q ^ 2 * (∑ j ∈ range (m + 1), (q ^ 2) ^ j) + 1 := by
      rw [sum_range_succ', pow_zero, Finset.mul_sum]
      exact congr_arg (· + 1) (sum_congr rfl fun _ _ ↦ pow_succ')
    rw [hs1, ArithmeticFunction.sigma_prime_pow_succ hq (2 * m + 2),
      hs2, ArithmeticFunction.sigma_prime_pow_succ hq (2 * m + 1), pow_one, ih, hgeom]
    ring

private lemma odd_pow_sum_mod_two {b : ℕ} (hb : b % 2 = 1) (k : ℕ) :
    (∑ j ∈ range (k + 1), b ^ j) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_mod, ih, odd_iff.mp (odd_iff.mpr hb).pow]; omega

/-- Euler's odd perfect factor theorem: every odd perfect number $n$ admits a factorization
$n = q^e m^2$ where $q$ is prime, $q \equiv 1 \pmod 4$, $e \equiv 1 \pmod 4$, $1 \le e$, and
$\gcd(q, m) = 1$. -/
theorem Perfect.exists_eq_prime_pow_mul_sq_of_odd {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    ∃ q e m : ℕ, q.Prime ∧ q % 4 = 1 ∧ e % 4 = 1 ∧ 1 ≤ e ∧ q.Coprime m ∧ n = q ^ e * m ^ 2 := by
  have hn0 : n ≠ 0 := hp.2.ne'
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn0
  let g : ℕ → ℕ := fun p ↦ σ 1 (p ^ n.factorization p)
  have hg_ne : ∀ p ∈ n.primeFactors, g p ≠ 0 := fun p hp_mem ↦
    (ArithmeticFunction.sigma_pos 1 _
      (pow_ne_zero _ (prime_of_mem_primeFactors hp_mem).ne_zero)).ne'
  have hsig_prod : ∏ p ∈ n.primeFactors, g p = 2 * n := by
    rw [← sigma_one_prod_prime_pow (fun _ h ↦ prime_of_mem_primeFactors h), hn_prod,
      hp.sigma_one_eq_two_mul]
  have hn_ndvd2 : ¬ 2 ∣ n := fun h2 ↦ by
    have := odd_iff.mp ho; have := Nat.mod_eq_zero_of_dvd h2; omega
  have hsum_v2 : ∑ p ∈ n.primeFactors, (g p).factorization 2 = 1 := by
    rw [← sum_apply, ← factorization_prod hg_ne, hsig_prod,
      factorization_mul two_ne_zero hn0, add_apply, prime_two.factorization_self,
      factorization_eq_zero_of_not_dvd hn_ndvd2]
  have hex_q : ∃ q ∈ n.primeFactors, (g q).factorization 2 ≠ 0 := by
    by_contra! hall; have := Finset.sum_eq_zero hall; omega
  obtain ⟨q, hq_mem, hq_v2_ne⟩ := hex_q
  have hsum_split :
      (g q).factorization 2 + ∑ p ∈ n.primeFactors.erase q, (g p).factorization 2 = 1 :=
    (add_sum_erase n.primeFactors (fun p ↦ (g p).factorization 2) hq_mem).trans hsum_v2
  have herase_zero : ∀ p ∈ n.primeFactors.erase q, (g p).factorization 2 = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega)
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := ho.of_dvd_nat (dvd_of_mem_primeFactors hq_mem)
  set e := n.factorization q
  have he_pos : 1 ≤ e :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hq_mem))
  have h2_dvd_gq : 2 ∣ g q := by
    by_contra hnd; have := factorization_eq_zero_of_not_dvd hnd; omega
  have h4_ndvd_gq : ¬ 4 ∣ g q := fun hd4 ↦ by
    have hle := (prime_two.pow_dvd_iff_le_factorization (hg_ne q hq_mem)).mp
      (show 2 ^ 2 ∣ g q from hd4)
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
    have hp_mem : p ∈ n.primeFactors := mem_of_mem_erase hp_er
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
  refine ⟨q, e, m, hq_pr, hq_mod4, by omega, he_pos, hcop_qm, ?_⟩
  change n = q ^ n.factorization q * m ^ 2
  rw [hm_sq, mul_prod_erase n.primeFactors (fun p ↦ p ^ n.factorization p) hq_mem, hn_prod]

private lemma abundancyIndex_eq_prod_primeFactors {n : ℕ} (hn0 : n ≠ 0) :
    n.abundancyIndex =
      ∏ p ∈ n.primeFactors,
        (σ 1 (p ^ n.factorization p) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn0
  have hsig : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
    conv_lhs => rw [← hn_prod]
    exact sigma_one_prod_prime_pow (fun _ h ↦ prime_of_mem_primeFactors h) _
  have hn_cast : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    rw [← Finset.prod_natCast, hn_prod]
  rw [abundancyIndex, ← ArithmeticFunction.sigma_one_apply, hsig, Finset.prod_natCast,
    ← hn_cast, ← Finset.prod_div_distrib]

private lemma pred_mul_sigma_one_pow_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) + 1 = p ^ (a + 1) := by
  induction a with
  | zero => simp [hp.one_lt.le]
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one]
    calc (p - 1) * (p * σ 1 (p ^ m) + 1) + 1
        = p * ((p - 1) * σ 1 (p ^ m)) + ((p - 1) + 1) := by ring
      _ = p * ((p - 1) * σ 1 (p ^ m) + 1) := by rw [Nat.sub_add_cancel hp.one_lt.le]; ring
      _ = p * p ^ (m + 1) := by rw [ih]
      _ = p ^ (m + 2) := by ring

private lemma sigma_one_pow_div_lt_div_pred {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (σ 1 (p ^ a) : ℚ) / ((p ^ a : ℕ) : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hpa_pos : (0 : ℚ) < ((p ^ a : ℕ) : ℚ) := Nat.cast_pos.mpr (pow_pos hp.pos a)
  rw [div_lt_div_iff₀ hpa_pos (by linarith)]
  have hcast : (((p - 1) * σ 1 (p ^ a) + 1 : ℕ) : ℚ) = ((p ^ (a + 1) : ℕ) : ℚ) := by
    exact_mod_cast pred_mul_sigma_one_pow_add_one hp a
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, pow_succ'] at hcast
  push_cast at hcast ⊢; linarith

private lemma div_pred_le_div_pred_of_le {m p : ℕ} (hm : 2 ≤ m) (hmp : m ≤ p) :
    (p : ℚ) / ((p : ℚ) - 1) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
  have hm2 : (2 : ℚ) ≤ (m : ℚ) := Nat.ofNat_le_cast.mpr hm
  have hmp_q : (m : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr hmp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma prod_range_add_div_pred {p₀ : ℕ} (hp₀ : 2 ≤ p₀) (k : ℕ) :
    (∏ i ∈ range k, ((p₀ + i : ℕ) : ℚ) / (((p₀ + i : ℕ) : ℚ) - 1)) =
      ((p₀ : ℚ) + (k : ℚ) - 1) / ((p₀ : ℚ) - 1) := by
  have hp₀_q : (2 : ℚ) ≤ (p₀ : ℚ) := Nat.ofNat_le_cast.mpr hp₀
  induction k with
  | zero => rw [range_zero, prod_empty, Nat.cast_zero, add_zero, div_self (by linarith)]
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hden2 : (0 : ℚ) < (p₀ : ℚ) + (m : ℚ) - 1 := by
      have := Nat.cast_nonneg (α := ℚ) m; linarith
    rw [div_mul_div_cancel₀' hden2.ne']; ring

private lemma two_le_of_two_le_abundancyIndex {n : ℕ} (h : 2 ≤ n.abundancyIndex) : 2 ≤ n := by
  by_contra! hlt; interval_cases n <;> norm_num [abundancyIndex] at h

/-- Servais's inequality: any natural number $n$ with abundancy index $2 \le I(n)$ satisfies
$n.\mathrm{minFac} \le \lvert n.\mathrm{primeFactors} \rvert$. -/
theorem minFac_le_card_primeFactors_of_two_le_abundancyIndex {n : ℕ}
    (h : 2 ≤ n.abundancyIndex) : n.minFac ≤ n.primeFactors.card := by
  have hn2 : 2 ≤ n := two_le_of_two_le_abundancyIndex h
  have hn0 : n ≠ 0 := by omega
  set S := n.primeFactors; set k := S.card; set p₀ := n.minFac
  have hp₀_pr : p₀.Prime := minFac_prime (by omega)
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨p₀, mem_primeFactors.mpr ⟨hp₀_pr, minFac_dvd n, hn0⟩⟩
  let emb := S.orderEmbOfFin (rfl : S.card = k)
  have hemb_ge : ∀ i : ℕ, (hi : i < k) → p₀ + i ≤ emb ⟨i, hi⟩ := by
    intro i; induction i with
    | zero =>
      intro hi; have hmem := orderEmbOfFin_mem S rfl ⟨0, hi⟩
      simpa using minFac_le_of_dvd (prime_of_mem_primeFactors hmem).two_le
        (dvd_of_mem_primeFactors hmem)
    | succ j ih =>
      intro hi; have := ih (Nat.lt_of_succ_lt hi)
      have hlt : emb ⟨j, Nat.lt_of_succ_lt hi⟩ < emb ⟨j + 1, hi⟩ :=
        emb.strictMono (Nat.lt_succ_self j)
      omega
  have hab_eq : n.abundancyIndex =
      ∏ i : Fin k, (σ 1 ((emb i) ^ n.factorization (emb i)) : ℚ) /
        (((emb i) ^ n.factorization (emb i) : ℕ) : ℚ) := by
    have hmap : Finset.univ.map emb.toEmbedding = S := by ext x; simp [emb]
    conv_lhs =>
      rw [abundancyIndex_eq_prod_primeFactors hn0, show n.primeFactors = S from rfl,
        ← hmap, Finset.prod_map]
    rfl
  have hlt_prod :
      (∏ i : Fin k, (σ 1 ((emb i) ^ n.factorization (emb i)) : ℚ) /
          (((emb i) ^ n.factorization (emb i) : ℕ) : ℚ)) <
        ∏ i : Fin k, ((p₀ + i.val : ℕ) : ℚ) / (((p₀ + i.val : ℚ)) - 1) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      ⟨⟨0, hk_pos⟩, mem_univ _⟩
    · have hpr : (emb i).Prime := prime_of_mem_primeFactors (orderEmbOfFin_mem S rfl i)
      exact _root_.div_pos (Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 _
        (pow_ne_zero _ hpr.ne_zero))) (Nat.cast_pos.mpr (pow_pos hpr.pos _))
    · have hpr : (emb i).Prime := prime_of_mem_primeFactors (orderEmbOfFin_mem S rfl i)
      have h1 := sigma_one_pow_div_lt_div_pred hpr (n.factorization (emb i))
      have h2 := div_pred_le_div_pred_of_le (Nat.le_add_right_of_le hp₀_pr.two_le)
        (hemb_ge i.val i.isLt)
      simpa [Nat.cast_add] using h1.trans_le h2
  have hprod_eval :
      (∏ i : Fin k, ((p₀ + i.val : ℕ) : ℚ) / (((p₀ : ℚ) + (i.val : ℚ)) - 1)) =
        ((p₀ : ℚ) + (k : ℚ) - 1) / ((p₀ : ℚ) - 1) := by
    rw [Fin.prod_univ_eq_prod_range
      (fun j ↦ ((p₀ + j : ℕ) : ℚ) / (((p₀ : ℚ) + (j : ℚ)) - 1)) k]
    simpa [Nat.cast_add] using prod_range_add_div_pred hp₀_pr.two_le k
  have hlt_bound : (2 : ℚ) < ((p₀ : ℚ) + (k : ℚ) - 1) / ((p₀ : ℚ) - 1) :=
    h.trans_lt (hab_eq ▸ hlt_prod.trans_eq hprod_eval)
  have hp₀_q : (2 : ℚ) ≤ (p₀ : ℚ) := Nat.ofNat_le_cast.mpr hp₀_pr.two_le
  have hmul_lt := (lt_div_iff₀ (by linarith)).mp hlt_bound
  have hp₀_lt : (p₀ : ℚ) < ((k + 1 : ℕ) : ℚ) := by push_cast; linarith
  have := Nat.cast_lt.mp hp₀_lt; omega

/-- Servais's inequality for perfect numbers: $n.\mathrm{minFac} \le \omega(n)$. -/
theorem Perfect.minFac_le_card_primeFactors {n : ℕ} (hp : n.Perfect) :
    n.minFac ≤ n.primeFactors.card :=
  minFac_le_card_primeFactors_of_two_le_abundancyIndex hp.abundancyIndex_eq_two.ge

/-- Every odd natural number $n$ with $2 \le I(n)$ has at least $3$ distinct prime factors. -/
theorem three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex {n : ℕ} (ho : Odd n)
    (h : 2 ≤ n.abundancyIndex) : 3 ≤ n.primeFactors.card := by
  have hp_min : n.minFac.Prime := minFac_prime (by have := two_le_of_two_le_abundancyIndex h; omega)
  have hod_min : Odd n.minFac := ho.of_dvd_nat (minFac_dvd n)
  have hne2 : n.minFac ≠ 2 := fun heq ↦ absurd (heq ▸ hod_min) (by decide)
  have h3 : 3 ≤ n.minFac := by have := hp_min.two_le; omega
  exact h3.trans (minFac_le_card_primeFactors_of_two_le_abundancyIndex h)

private lemma sigma_one_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hp 0

private lemma sigma_one_prime_sq_eq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p * (p + 1) + 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 1,
    pow_one, sigma_one_prime_eq hp]

private lemma sigma_one_nine_hundred_forty_five : σ 1 945 = 1920 := by
  have hc1 : (3 ^ 3 : ℕ).Coprime (5 * 7) := by decide
  have hc2 : (5 : ℕ).Coprime 7 := by decide
  have hs3 : σ 1 (3 ^ 3) = 40 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ prime_three 2,
      pow_one, sigma_one_prime_sq_eq prime_three]
  rw [show (945 : ℕ) = 3 ^ 3 * (5 * 7) by norm_num, hc1.sigma_one_mul, hc2.sigma_one_mul,
    hs3, sigma_one_prime_eq prime_five, sigma_one_prime_eq prime_seven]

/-- The odd integer $945 = 3^3 \cdot 5 \cdot 7$ has abundancy index $I(945) = 128 / 63$. -/
theorem abundancyIndex_nine_hundred_forty_five : (945 : ℕ).abundancyIndex = 128 / 63 := by
  rw [abundancyIndex, ← ArithmeticFunction.sigma_one_apply, sigma_one_nine_hundred_forty_five]
  norm_num

/-- The natural number $945 = 3^3 \cdot 5 \cdot 7$ is abundant ($\sigma_1(945) = 1920 > 1890$). -/
theorem abundant_nine_hundred_forty_five : Nat.Abundant 945 := by
  rw [abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply,
    sigma_one_nine_hundred_forty_five]
  norm_num

private lemma sigma_one_pow_div_anti_prime {p₀ p : ℕ} (hp₀ : p₀.Prime) (hp : p.Prime)
    (hle : p₀ ≤ p) (e : ℕ) :
    (σ 1 (p ^ e) : ℚ) / ((p ^ e : ℕ) : ℚ) ≤
      (σ 1 (p₀ ^ e) : ℚ) / ((p₀ ^ e : ℕ) : ℚ) := by
  have h_eq (q : ℕ) (hq : q.Prime) :
      (σ 1 (q ^ e) : ℚ) / ((q ^ e : ℕ) : ℚ) = ∑ i ∈ range (e + 1), ((q : ℚ)⁻¹) ^ (e - i) := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, Nat.cast_sum, div_eq_mul_inv,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [Nat.cast_pow]
    rw [mul_comm, ← inv_pow_sub₀ hq0 hi_le]
  rw [h_eq p hp, h_eq p₀ hp₀]
  refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity) ?_ _
  exact inv_anti₀ (Nat.cast_pos.mpr hp₀.pos) (Nat.cast_le.mpr hle)

private lemma nth_prime_eq_of_count {k p : ℕ} (hp : p.Prime) (hc : p.count Nat.Prime = k) :
    Nat.nth Nat.Prime k = p := hc ▸ Nat.nth_count hp

/-- For any odd natural number $a$ with at least $k$ distinct prime factors, the product of the
first $k$ odd primes `Nat.nth Nat.Prime (j + 1)` ($0 \le j < k$) is at most `radical a`. -/
theorem prod_nth_prime_succ_le_radical_of_odd {a k : ℕ} (ha : Odd a)
    (hk : k ≤ a.primeFactors.card) :
    (∏ j ∈ Finset.range k, Nat.nth Nat.Prime (j + 1)) ≤ radical a := by
  set S := a.primeFactors
  let emb := S.orderEmbOfFin rfl
  have hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := fun p hmem ↦ by
    have hp : p.Prime := prime_of_mem_primeFactors hmem
    have hod : Odd p := ha.of_dvd_nat (dvd_of_mem_primeFactors hmem)
    have hne2 : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hod) (by decide)
    exact ⟨hp, by have := hp.two_le; omega⟩
  have hemb_ge : ∀ i : ℕ, (hi : i < S.card) → Nat.nth Nat.Prime (i + 1) ≤ emb ⟨i, hi⟩ := by
    intro i; induction i with
    | zero =>
      intro hi; rw [nth_prime_one_eq_three]; exact (hS _ (orderEmbOfFin_mem S rfl ⟨0, hi⟩)).2
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.lt_of_succ_lt hi)
      have hlt : emb ⟨i, Nat.lt_of_succ_lt hi⟩ < emb ⟨i + 1, hi⟩ :=
        emb.strictMono (Nat.lt_succ_self i)
      have hp_emb : (emb ⟨i + 1, hi⟩).Prime := (hS _ (orderEmbOfFin_mem S rfl ⟨i + 1, hi⟩)).1
      have hnth_eq := Nat.nth_count hp_emb
      have hlt_nth : Nat.nth Nat.Prime (i + 1) <
          Nat.nth Nat.Prime (Nat.count Nat.Prime (emb ⟨i + 1, hi⟩)) :=
        hnth_eq.symm ▸ hprev.trans_lt hlt
      have hidx : i + 2 ≤ Nat.count Nat.Prime (emb ⟨i + 1, hi⟩) :=
        Nat.succ_le_of_lt ((Nat.nth_strictMono infinite_setOfPred_prime).lt_iff_lt.mp hlt_nth)
      exact hnth_eq ▸ (Nat.nth_strictMono infinite_setOfPred_prime).monotone hidx
  have hrad_eq : radical a = ∏ j : Fin S.card, emb j := by
    have hmap : Finset.univ.map emb.toEmbedding = S := by ext x; simp [emb]
    conv_lhs =>
      rw [radical_eq_prod_primeFactors, show a.primeFactors = S from rfl, ← hmap, Finset.prod_map]
    rfl
  have hsub_le : (∏ j : Fin k, emb (Fin.castLE hk j)) ≤ ∏ j : Fin S.card, emb j := by
    rw [show (∏ j : Fin k, emb (Fin.castLE hk j)) =
      (Finset.univ.map (Fin.castLEEmb hk)).prod (fun i ↦ emb i) by rw [Finset.prod_map]; rfl]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun i _ _ ↦
      (hS _ (orderEmbOfFin_mem S rfl i)).1.one_le
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ Nat.nth Nat.Prime (j + 1)) k, hrad_eq]
  exact (Finset.prod_le_prod fun j _ ↦ hemb_ge j.val (j.isLt.trans_le hk)).trans hsub_le

/-- Minimality of $945$: every odd natural number $n$ with abundancy index $2 \le I(n)$ satisfies
$945 \le n$. -/
theorem nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex {n : ℕ} (ho : Odd n)
    (h : 2 ≤ n.abundancyIndex) : 945 ≤ n := by
  by_contra! hn_lt
  have hn0 : n ≠ 0 := ho.pos.ne'
  have h3 := three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho h
  rcases lt_or_eq_of_le h3 with hgt3 | hcard3
  · have hrad4 := prod_nth_prime_succ_le_radical_of_odd ho (by omega : 4 ≤ n.primeFactors.card)
    have heval4 : (∏ j ∈ range 4, Nat.nth Nat.Prime (j + 1)) = 1155 := by
      simp [Finset.prod_range_succ]
    have hrad_le : radical n ≤ n := radical_le_self_iff.mpr hn0; omega
  · set S := n.primeFactors
    have hS3 : S.card = 3 := hcard3.symm
    let emb := S.orderEmbOfFin hS3
    set p := emb 0; set q := emb 1; set r := emb 2
    have hmem (i : Fin 3) : emb i ∈ S := orderEmbOfFin_mem S hS3 i
    have hpr (i : Fin 3) : (emb i).Prime := prime_of_mem_primeFactors (hmem i)
    have hodd (i : Fin 3) : Odd (emb i) := ho.of_dvd_nat (dvd_of_mem_primeFactors (hmem i))
    have hp_pr : p.Prime := hpr 0; have hq_pr : q.Prime := hpr 1; have hr_pr : r.Prime := hpr 2
    have hp_odd : Odd p := hodd 0; have hq_odd : Odd q := hodd 1; have hr_odd : Odd r := hodd 2
    have hpq : p < q := emb.strictMono (by decide : (0 : Fin 3) < 1)
    have hqr : q < r := emb.strictMono (by decide : (1 : Fin 3) < 2)
    have hp3 : 3 ≤ p := by
      have := hp_pr.two_le; have : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hp_odd) (by decide); omega
    have hq5 : 5 ≤ q := by have : q ≠ 4 := fun h4 ↦ absurd (h4 ▸ hq_odd) (by decide); omega
    have hr7 : 7 ≤ r := by have : r ≠ 6 := fun h6 ↦ absurd (h6 ▸ hr_odd) (by decide); omega
    set a := n.factorization p; set b := n.factorization q; set c := n.factorization r
    have hpos (i : Fin 3) : 1 ≤ n.factorization (emb i) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hmem i))
    have ha_pos : 1 ≤ a := hpos 0; have hb_pos : 1 ≤ b := hpos 1; have hc_pos : 1 ≤ c := hpos 2
    have hmap : Finset.univ.map emb.toEmbedding = S := by ext x; simp [emb]
    have hn_eq : n = p ^ a * q ^ b * r ^ c := by
      have hn_prod : ∏ x ∈ S, x ^ n.factorization x = n := by
        simpa [S, Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn0
      rw [← hn_prod, ← hmap, Finset.prod_map, Fin.prod_univ_three]; rfl
    have hab_eq : n.abundancyIndex =
        ((σ 1 (p ^ a) : ℚ) / ((p ^ a : ℕ) : ℚ)) * ((σ 1 (q ^ b) : ℚ) / ((q ^ b : ℕ) : ℚ)) *
          ((σ 1 (r ^ c) : ℚ) / ((r ^ c : ℕ) : ℚ)) := by
      conv_lhs =>
        rw [abundancyIndex_eq_prod_primeFactors hn0, show n.primeFactors = S from rfl,
          ← hmap, Finset.prod_map, Fin.prod_univ_three]
      rfl
    have hlow_lt : 3 ^ a * 5 ^ b * 7 ^ c < 945 := (hn_eq ▸ Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hp3 a) (Nat.pow_le_pow_left hq5 b))
      (Nat.pow_le_pow_left hr7 c)).trans_lt hn_lt
    have hpow_lt {x y z : ℕ} (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c) :
        3 ^ x * 5 ^ y * 7 ^ z < 945 :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hx)
        (Nat.pow_le_pow_right (by decide) hy))
        (Nat.pow_le_pow_right (by decide) hz)).trans_lt hlow_lt
    have ha_le2 : a ≤ 2 := by by_contra! ha3; have := hpow_lt ha3 hb_pos hc_pos; omega
    have hb_le2 : b ≤ 2 := by by_contra! hb3; have := hpow_lt ha_pos hb3 hc_pos; omega
    have hc_le2 : c ≤ 2 := by by_contra! hc3; have := hpow_lt ha_pos hb_pos hc3; omega
    have hab_bound : n.abundancyIndex ≤
        ((σ 1 (3 ^ a) : ℚ) / ((3 ^ a : ℕ) : ℚ)) * ((σ 1 (5 ^ b) : ℚ) / ((5 ^ b : ℕ) : ℚ)) *
          ((σ 1 (7 ^ c) : ℚ) / ((7 ^ c : ℕ) : ℚ)) := by
      rw [hab_eq]
      exact mul_le_mul (mul_le_mul (sigma_one_pow_div_anti_prime prime_three hp_pr hp3 a)
        (sigma_one_pow_div_anti_prime prime_five hq_pr hq5 b) (by positivity) (by positivity))
        (sigma_one_pow_div_anti_prime prime_seven hr_pr hr7 c) (by positivity) (by positivity)
    have hs : σ 1 3 = 4 ∧ σ 1 (3 ^ 2) = 13 ∧ σ 1 5 = 6 ∧ σ 1 (5 ^ 2) = 31 ∧
        σ 1 7 = 8 ∧ σ 1 (7 ^ 2) = 57 :=
      ⟨sigma_one_prime_eq prime_three, sigma_one_prime_sq_eq prime_three,
        sigma_one_prime_eq prime_five, sigma_one_prime_sq_eq prime_five,
        sigma_one_prime_eq prime_seven, sigma_one_prime_sq_eq prime_seven⟩
    rcases hs with ⟨hs31, hs32, hs51, hs52, hs71, hs72⟩
    interval_cases a <;> interval_cases b <;> interval_cases c
    · simp only [pow_one, hs31, hs51, hs71] at hab_bound; norm_num at hab_bound; linarith
    · simp only [pow_one, hs31, hs51, hs72] at hab_bound; norm_num at hab_bound; linarith
    · simp only [pow_one, hs31, hs52, hs71] at hab_bound; norm_num at hab_bound; linarith
    · omega
    · simp only [pow_one, hs32, hs51, hs71] at hab_bound; norm_num at hab_bound; linarith
    · omega
    · omega
    · omega

end EulerAndServaisFoundations

section NielsenStatementAndConsequences

/-- Fixed-abundancy prime-factor lower bound predicate: every odd natural number $n$ with
`n.abundancyIndex = r` has at least $k$ distinct prime factors. -/
def HasOddAbundancyPrimeFactorsLowerBound (r : ℚ) (k : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → n.abundancyIndex = r → k ≤ n.primeFactors.card

/-- Unfolding characterization of `Nat.HasOddAbundancyPrimeFactorsLowerBound`. -/
@[grind =]
theorem hasOddAbundancyPrimeFactorsLowerBound_iff (r : ℚ) (k : ℕ) :
    HasOddAbundancyPrimeFactorsLowerBound r k ↔
      ∀ n : ℕ, Odd n → n.abundancyIndex = r → k ≤ n.primeFactors.card := Iff.rfl

/-- At abundancy index $r = 2$, `Nat.HasOddAbundancyPrimeFactorsLowerBound` is equivalent to every
odd perfect number having at least $k$ distinct prime factors. -/
theorem hasOddAbundancyPrimeFactorsLowerBound_two_iff (k : ℕ) :
    HasOddAbundancyPrimeFactorsLowerBound 2 k ↔
      ∀ n : ℕ, Odd n → n.Perfect → k ≤ n.primeFactors.card := by
  simp only [hasOddAbundancyPrimeFactorsLowerBound_iff, perfect_iff_abundancyIndex_eq_two]

/-- Nielsen's lower bound on the number of distinct prime factors of an odd perfect number: every
odd perfect number $n \in \mathbb{N}$ satisfies $10 \le \lvert n.\mathrm{primeFactors} \rvert$. -/
def NielsenOddPerfectPrimeFactorBound : Prop :=
  ∀ n : ℕ, Odd n → n.Perfect → 10 ≤ n.primeFactors.card

/-- Unfolding characterization of `Nat.NielsenOddPerfectPrimeFactorBound`. -/
@[grind =]
theorem nielsenOddPerfectPrimeFactorBound_iff :
    NielsenOddPerfectPrimeFactorBound ↔
      ∀ n : ℕ, Odd n → n.Perfect → 10 ≤ n.primeFactors.card := Iff.rfl

/-- Monotonicity of `Nat.HasOddAbundancyPrimeFactorsLowerBound` downward in $k_1 \le k_2$. -/
theorem HasOddAbundancyPrimeFactorsLowerBound.mono {r : ℚ} {k₁ k₂ : ℕ}
    (h : HasOddAbundancyPrimeFactorsLowerBound r k₂) (hk : k₁ ≤ k₂) :
    HasOddAbundancyPrimeFactorsLowerBound r k₁ :=
  fun n ho hr ↦ hk.trans (h n ho hr)

/-- Under `Nat.HasOddAbundancyPrimeFactorsLowerBound 2 (k + 1)`, the base $m$ in $n = q^e m^2$ for
an odd perfect number with $q$ prime, $\gcd(q, m) = 1$, and $e \ne 0$ has $k \le \omega(m)$. -/
theorem HasOddAbundancyPrimeFactorsLowerBound.le_card_primeFactors_base_of_perfect
    {k n q e m : ℕ} (h : HasOddAbundancyPrimeFactorsLowerBound 2 (k + 1))
    (hp : n.Perfect) (ho : Odd n) (hq : q.Prime) (hcop : q.Coprime m) (he : e ≠ 0)
    (hn : n = q ^ e * m ^ 2) : k ≤ m.primeFactors.card := by
  have hk1 : k + 1 ≤ n.primeFactors.card := h n ho hp.abundancyIndex_eq_two
  rw [card_primeFactors_of_eq_prime_pow_mul_sq hq hcop he hn] at hk1; omega

/-- Unconditional positive witness: every odd perfect number has at least $3$ prime factors. -/
theorem hasOddAbundancyPrimeFactorsLowerBound_two_three :
    HasOddAbundancyPrimeFactorsLowerBound 2 3 :=
  fun _ ho hr ↦ three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho hr.ge

/-- Unconditional negative witness at $(128 / 63, 4)$, witnessed by $n = 945$. -/
theorem not_hasOddAbundancyPrimeFactorsLowerBound_nine_hundred_forty_five :
    ¬ HasOddAbundancyPrimeFactorsLowerBound (128 / 63) 4 := by
  intro h
  have hpf : (945 : ℕ).primeFactors = {3, 5, 7} := by
    rw [show (945 : ℕ) = 3 ^ 3 * (5 * 7) by norm_num, primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_prime_pow (by decide) prime_three, primeFactors_mul (by norm_num) (by norm_num),
      prime_five.primeFactors, prime_seven.primeFactors]
    ext x; simp only [mem_union, mem_singleton, mem_insert]
  have h4 := h 945 ⟨472, rfl⟩ abundancyIndex_nine_hundred_forty_five
  rw [hpf] at h4
  have hcard : ({3, 5, 7} : Finset ℕ).card = 3 := by decide
  omega

/-- Equivalence between `Nat.NielsenOddPerfectPrimeFactorBound` and
`Nat.HasOddAbundancyPrimeFactorsLowerBound 2 10`. -/
@[grind =]
theorem nielsenOddPerfectPrimeFactorBound_iff_hasOddAbundancyPrimeFactorsLowerBound :
    NielsenOddPerfectPrimeFactorBound ↔ HasOddAbundancyPrimeFactorsLowerBound 2 10 := by
  rw [nielsenOddPerfectPrimeFactorBound_iff, hasOddAbundancyPrimeFactorsLowerBound_two_iff]

/-- Under `Nat.NielsenOddPerfectPrimeFactorBound`, `Nat.HasOddAbundancyPrimeFactorsLowerBound 2 k`
holds for every threshold $k \le 10$. -/
theorem hasOddAbundancyPrimeFactorsLowerBound_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {k : ℕ} (hk : k ≤ 10) :
    HasOddAbundancyPrimeFactorsLowerBound 2 k :=
  (nielsenOddPerfectPrimeFactorBound_iff_hasOddAbundancyPrimeFactorsLowerBound.mp hN).mono hk

/-- Reformulation of `Nat.NielsenOddPerfectPrimeFactorBound` via $\omega$: $10 \le \omega(n)$. -/
theorem ten_le_cardDistinctFactors_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n : ℕ} (ho : Odd n) (hp : n.Perfect) : 10 ≤ ω n := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]; exact hN n ho hp

/-- Under Nielsen's bound, no odd natural number with $\omega(n) < 10$ is perfect. -/
theorem not_perfect_of_odd_of_card_primeFactors_lt_ten_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n : ℕ} (ho : Odd n)
    (hlt : n.primeFactors.card < 10) : ¬ n.Perfect :=
  fun hp ↦ (hN n ho hp).not_gt hlt

/-- If $n = q^e m^2$ is an odd natural number, then $m$ is odd. -/
theorem odd_of_odd_eq_pow_mul_sq {n q e m : ℕ} (ho : Odd n) (hn : n = q ^ e * m ^ 2) : Odd m :=
  ho.of_dvd_nat ⟨q ^ e * m, by rw [hn]; ring⟩

/-- If $q$ is prime and $\gcd(q, m) = 1$, $\{q\}$ is disjoint from $m.\mathrm{primeFactors}$. -/
theorem disjoint_singleton_primeFactors_of_coprime {q m : ℕ} (hq : q.Prime) (hcop : q.Coprime m) :
    Disjoint ({q} : Finset ℕ) m.primeFactors :=
  Finset.disjoint_singleton_left.mpr (hq.notMem_primeFactors_of_coprime hcop)

/-- Assuming `Nat.NielsenOddPerfectPrimeFactorBound`, in $n = q^e m^2$ for an odd perfect number
with $q$ prime, $e \ge 1$, and $\gcd(q, m) = 1$, one has $9 \le \omega(m)$. -/
theorem nine_le_card_primeFactors_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) : 9 ≤ m.primeFactors.card :=
  (nielsenOddPerfectPrimeFactorBound_iff_hasOddAbundancyPrimeFactorsLowerBound.mp hN
    ).le_card_primeFactors_base_of_perfect hp ho hq hcop (by omega) hn

/-- Assuming `Nat.NielsenOddPerfectPrimeFactorBound`, $1 < m$ in $n = q^e m^2$. -/
theorem one_lt_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) : 1 < m := by
  have h9 := nine_le_card_primeFactors_of_nielsen hN ho hp hn hq he hcop
  by_contra! hm; interval_cases m <;> simp at h9

private lemma prod_range_nine_odd_primes :
    (∏ j ∈ Finset.range 9, Nat.nth Nat.Prime (j + 1)) =
      3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 := by
  have h5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_eq_of_count (by decide) (by decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_eq_of_count (by decide) (by decide)
  have h7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_eq_of_count (by decide) (by decide)
  have h8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_eq_of_count (by decide) (by decide)
  have h9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_eq_of_count (by decide) (by decide)
  simp [Finset.prod_range_succ, h5, h6, h7, h8, h9]

/-- Product of the first nine odd primes: $\prod_{j=0}^{8} p_{j+1} = 3{,}234{,}846{,}615$. -/
theorem prod_first_nine_odd_primes_eq :
    (∏ j ∈ Finset.range 9, Nat.nth Nat.Prime (j + 1)) = 3234846615 := by
  rw [prod_range_nine_odd_primes]

/-- Product of the first ten odd primes: $\prod_{j=0}^{9} p_{j+1} = 100{,}280{,}245{,}065$. -/
theorem prod_first_ten_odd_primes_eq :
    (∏ j ∈ Finset.range 10, Nat.nth Nat.Prime (j + 1)) = 100280245065 := by
  have h10 : Nat.nth Nat.Prime 10 = 31 := nth_prime_eq_of_count (by decide) (by decide)
  rw [Finset.prod_range_succ, prod_first_nine_odd_primes_eq, h10]; norm_num

/-- Factored radical lower bound under `Nat.NielsenOddPerfectPrimeFactorBound`. -/
theorem prod_first_ten_odd_primes_le_radical_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 ≤ radical n := by
  have heval : 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 =
      ∏ j ∈ Finset.range 10, Nat.nth Nat.Prime (j + 1) := by
    rw [prod_first_ten_odd_primes_eq]
  exact heval ▸ prod_nth_prime_succ_le_radical_of_odd ho (hN n ho hp)

/-- Decimal radical lower bound $100{,}280{,}245{,}065 \le \mathrm{rad}(n)$ under Nielsen. -/
theorem le_radical_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    100280245065 ≤ radical n :=
  prod_first_ten_odd_primes_eq ▸ prod_nth_prime_succ_le_radical_of_odd ho (hN n ho hp)

/-- Factored magnitude lower bound under `Nat.NielsenOddPerfectPrimeFactorBound`. -/
theorem prod_first_ten_odd_primes_le_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 ≤ n :=
  (prod_first_ten_odd_primes_le_radical_of_nielsen hN ho hp).trans
    (radical_le_self_iff.mpr hp.2.ne')

/-- Decimal magnitude lower bound $100{,}280{,}245{,}065 \le n$ under Nielsen's bound. -/
theorem le_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n : ℕ} (ho : Odd n) (hp : n.Perfect) :
    100280245065 ≤ n :=
  (le_radical_of_nielsen hN ho hp).trans (radical_le_self_iff.mpr hp.2.ne')

/-- Factored radical lower bound on the square part $m$ in $n = q^e m^2$ under Nielsen's bound. -/
theorem prod_first_nine_odd_primes_le_radical_base_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 ≤ radical m :=
  prod_range_nine_odd_primes ▸ prod_nth_prime_succ_le_radical_of_odd
    (odd_of_odd_eq_pow_mul_sq ho hn) (nine_le_card_primeFactors_of_nielsen hN ho hp hn hq he hcop)

/-- Decimal radical lower bound $3{,}234{,}846{,}615 \le \mathrm{rad}(m)$ on the square part $m$. -/
theorem le_radical_base_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) : 3234846615 ≤ radical m :=
  prod_first_nine_odd_primes_eq ▸ prod_nth_prime_succ_le_radical_of_odd
    (odd_of_odd_eq_pow_mul_sq ho hn) (nine_le_card_primeFactors_of_nielsen hN ho hp hn hq he hcop)

/-- Factored magnitude lower bound on the square part $m$ in $n = q^e m^2$ under Nielsen's bound. -/
theorem prod_first_nine_odd_primes_le_base_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 ≤ m :=
  (prod_first_nine_odd_primes_le_radical_base_of_nielsen hN ho hp hn hq he hcop).trans
    (radical_le_self_iff.mpr (odd_of_odd_eq_pow_mul_sq ho hn).pos.ne')

/-- Decimal magnitude lower bound $3{,}234{,}846{,}615 \le m$ on the square part $m$. -/
theorem le_base_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) : 3234846615 ≤ m :=
  (le_radical_base_of_nielsen hN ho hp hn hq he hcop).trans
    (radical_le_self_iff.mpr (odd_of_odd_eq_pow_mul_sq ho hn).pos.ne')

/-- Any perfect number with $\omega(n) \le 11$ satisfies $n.\mathrm{minFac} \le 11$. -/
theorem minFac_le_eleven_of_perfect_of_card_le_eleven {n : ℕ} (hp : n.Perfect)
    (hle : n.primeFactors.card ≤ 11) : n.minFac ≤ 11 :=
  hp.minFac_le_card_primeFactors.trans hle

/-- Any odd perfect number with $\omega(n) \le 10$ satisfies $n.\mathrm{minFac} \le 7$. -/
theorem minFac_le_seven_of_odd_of_perfect_of_card_le_ten {n : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hle : n.primeFactors.card ≤ 10) : n.minFac ≤ 7 := by
  have hn945 := nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex ho
    hp.abundancyIndex_eq_two.ge
  have hp_min : n.minFac.Prime := minFac_prime (by omega)
  have h10 : n.minFac ≤ 10 := hp.minFac_le_card_primeFactors.trans hle
  by_contra! hgt; interval_cases n.minFac <;> revert hp_min <;> decide

/-- Under Nielsen's bound, any odd perfect number with $\omega(n) \le 10$ has $\omega(n) = 10$. -/
theorem card_primeFactors_eq_ten_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hle : n.primeFactors.card ≤ 10) : n.primeFactors.card = 10 :=
  le_antisymm hle (hN n ho hp)

/-- Under Nielsen's bound, any odd perfect number with $\omega(n) \ne 10$ has $11 \le \omega(n)$. -/
theorem eleven_le_card_primeFactors_of_nielsen_of_ne_ten
    (hN : NielsenOddPerfectPrimeFactorBound) {n : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hne : n.primeFactors.card ≠ 10) : 11 ≤ n.primeFactors.card := by
  have h10 := hN n ho hp; omega

end NielsenStatementAndConsequences

section ExactQValuationAndComponents

/-- Prime-power factorization $m^2 = \prod_{p \mid m} p^{2 v_p(m)}$ for $m \ne 0$. -/
theorem sq_eq_prod_primeFactors_pow {m : ℕ} (hm0 : m ≠ 0) :
    m ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
  have hm_prod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hm0
  conv_lhs => rw [← hm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]

/-- Exact $q$-adic valuation $v_q(\sigma_1(m^2)) = e$ for an odd perfect number $n = q^e m^2$
with $q$ prime, $e \ge 1$, and $\gcd(q, m) = 1$. -/
theorem factorization_sigma_one_sq_eq_of_odd_perfect {n q e m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ e * m ^ 2)
    (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m) :
    (σ 1 (m ^ 2)).factorization q = e := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hm20 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hsig_qe0 : σ 1 (q ^ e) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ hqe0).ne'
  have hsig_m20 : σ 1 (m ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ hm20).ne'
  have hperf_eq : σ 1 (q ^ e) * σ 1 (m ^ 2) = 2 * (q ^ e * m ^ 2) := by
    have h1 := hp.sigma_one_eq_two_mul
    rwa [hn, (hcop.pow e 2).sigma_one_mul] at h1
  have hndvd_sig_qe : ¬ q ∣ σ 1 (q ^ e) := hq.coprime_iff_not_dvd.mp (hq.coprime_sigma_one_pow e)
  have hq_odd : Odd q :=
    ho.of_dvd_nat (hn ▸ dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) (m ^ 2))
  have hndvd_two : ¬ q ∣ 2 := fun hdvd ↦
    absurd ((prime_dvd_prime_iff_eq hq prime_two).mp hdvd ▸ hq_odd) (by decide)
  have hndvd_m2 : ¬ q ∣ m ^ 2 := fun hdvd ↦ hq.coprime_iff_not_dvd.mp hcop (hq.dvd_of_dvd_pow hdvd)
  have hfac := congr_arg (fun k : ℕ ↦ k.factorization q) hperf_eq
  rw [factorization_mul hsig_qe0 hsig_m20, factorization_mul two_ne_zero (mul_ne_zero hqe0 hm20),
    factorization_mul hqe0 hm20] at hfac
  simp only [add_apply, factorization_eq_zero_of_not_dvd hndvd_sig_qe,
    factorization_eq_zero_of_not_dvd hndvd_two, factorization_eq_zero_of_not_dvd hndvd_m2,
    hq.factorization_pow, Finsupp.single_eq_same] at hfac
  omega

/-- Specialization of `Nat.factorization_sigma_one_sq_eq_of_odd_perfect` to $e = 5$. -/
theorem factorization_sigma_one_sq_eq_five_of_odd_perfect {n q m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ 5 * m ^ 2) (hq : q.Prime) (hcop : q.Coprime m) :
    (σ 1 (m ^ 2)).factorization q = 5 :=
  factorization_sigma_one_sq_eq_of_odd_perfect ho hp hn hq (by decide) hcop

/-- Divisibility $q^e \mid \sigma_1\bigl(m^2 / \prod_{p \in S} p^{2 v_p(m)}\bigr)$ when
$q \nmid \sigma_1(p^{2 v_p(m)})$ for all $p \in S \subseteq m.\mathrm{primeFactors}$. -/
theorem dvd_sigma_one_sq_div_prod_of_not_dvd {n q e m : ℕ}
    (hp : n.Perfect) (hn : n = q ^ e * m ^ 2) (hq : q.Prime) (hcop : q.Coprime m)
    {S : Finset ℕ} (hsub : S ⊆ m.primeFactors)
    (hndvd : ∀ p ∈ S, ¬ q ∣ σ 1 (p ^ (2 * m.factorization p))) :
    q ^ e ∣ σ 1 (m ^ 2 / ∏ p ∈ S, p ^ (2 * m.factorization p)) := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  let f : ℕ → ℕ := fun p ↦ 2 * m.factorization p
  set u := ∏ p ∈ S, p ^ f p
  set v := ∏ p ∈ m.primeFactors \ S, p ^ f p
  have hm2_eq : m ^ 2 = v * u := by rw [sq_eq_prod_primeFactors_pow hm0, ← Finset.prod_sdiff hsub]
  have hu_pos : 0 < u := Finset.prod_pos fun p hpS ↦ pow_pos (pos_of_mem_primeFactors (hsub hpS)) _
  have hv_cop_u : v.Coprime u := Coprime.prod_left fun p₁ hp₁ ↦ Coprime.prod_right fun p₂ hp₂ ↦
    ((prime_of_mem_primeFactors (sdiff_subset hp₁)).coprime_iff_not_dvd.mpr fun hd ↦
      (Finset.mem_sdiff.mp hp₁).2 (((prime_dvd_prime_iff_eq
        (prime_of_mem_primeFactors (sdiff_subset hp₁))
        (prime_of_mem_primeFactors (hsub hp₂))).mp hd) ▸ hp₂)).pow _ _
  have hqe_cop_u : (q ^ e).Coprime (σ 1 u) := by
    rw [sigma_one_prod_prime_pow (fun p hpS ↦ prime_of_mem_primeFactors (hsub hpS)) f]
    exact (Coprime.prod_right fun p hpS ↦ hq.coprime_iff_not_dvd.mpr (hndvd p hpS)).pow_left e
  have hqe_dvd_m2 := hp.prime_pow_dvd_sigma_one_sq_of_eq_prime_pow_mul_sq hq hcop hn
  rw [hm2_eq, Nat.mul_div_cancel _ hu_pos]
  rw [hm2_eq, hv_cop_u.sigma_one_mul, mul_comm] at hqe_dvd_m2
  exact hqe_cop_u.dvd_of_dvd_mul_left hqe_dvd_m2

/-- Strict bound $q^e \prod_{p \in S} p^{2 v_p(m)} < 2 m^2$ when $e \ge 1$ and
$q \nmid \sigma_1(p^{2 v_p(m)})$ for all $p \in S \subseteq m.\mathrm{primeFactors}$. -/
theorem pow_mul_prod_lt_two_mul_sq_of_not_dvd {n q e m : ℕ}
    (hp : n.Perfect) (hn : n = q ^ e * m ^ 2) (hq : q.Prime) (he : 1 ≤ e) (hcop : q.Coprime m)
    {S : Finset ℕ} (hsub : S ⊆ m.primeFactors)
    (hndvd : ∀ p ∈ S, ¬ q ∣ σ 1 (p ^ (2 * m.factorization p))) :
    q ^ e * ∏ p ∈ S, p ^ (2 * m.factorization p) < 2 * m ^ 2 := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  set u := ∏ p ∈ S, p ^ (2 * m.factorization p)
  have hu_dvd_m2 : u ∣ m ^ 2 := by
    rw [sq_eq_prod_primeFactors_pow hm0, ← Finset.prod_sdiff hsub]; exact dvd_mul_left u _
  have hu_pos : 0 < u := Finset.prod_pos fun p hpS ↦ pow_pos (pos_of_mem_primeFactors (hsub hpS)) _
  set v := m ^ 2 / u
  have hv_mul : v * u = m ^ 2 := Nat.div_mul_cancel hu_dvd_m2
  have hv_pos : 0 < v :=
    pos_of_ne_zero (left_ne_zero_of_mul (hv_mul.trans_ne (pow_ne_zero 2 hm0)))
  have hm2_lt_n : m ^ 2 < n :=
    hn ▸ lt_mul_of_one_lt_left (pow_pos (pos_of_ne_zero hm0) 2) (one_lt_pow₀ hq.one_lt (by omega))
  have hv_mem : v ∈ n.properDivisors := mem_properDivisors.mpr
    ⟨(Nat.div_dvd_of_dvd hu_dvd_m2).trans (hn ▸ dvd_mul_left (m ^ 2) (q ^ e)),
      (Nat.div_le_self (m ^ 2) u).trans_lt hm2_lt_n⟩
  have hv_def : σ 1 v < 2 * v :=
    deficient_iff_sigma_one_lt_two_mul.mp (hp.deficient_of_mem_properDivisors hv_mem)
  have hqe_le : q ^ e ≤ σ 1 v := Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 v hv_pos.ne')
    (dvd_sigma_one_sq_div_prod_of_not_dvd hp hn hq hcop hsub hndvd)
  calc q ^ e * u
      ≤ σ 1 v * u := Nat.mul_le_mul_right u hqe_le
    _ < (2 * v) * u := Nat.mul_lt_mul_of_pos_right hv_def hu_pos
    _ = 2 * m ^ 2 := by rw [mul_assoc, hv_mul]

/-- Under `Nat.NielsenOddPerfectPrimeFactorBound`, in $n = q^5 m^2$ there exists a subset
$S \subseteq m.\mathrm{primeFactors}$ of cardinality at least $4$ whose prime-power divisor sums
are not divisible by $q$. -/
theorem exists_finset_card_ge_four_not_dvd_sigma_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n q m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ 5 * m ^ 2) (hq : q.Prime) (hcop : q.Coprime m) :
    ∃ S ⊆ m.primeFactors, 4 ≤ S.card ∧
      (∀ p ∈ S, ¬ q ∣ σ 1 (p ^ (2 * m.factorization p))) ∧
      q ^ 5 ∣ σ 1 (m ^ 2 / ∏ p ∈ S, p ^ (2 * m.factorization p)) ∧
      q ^ 5 * (∏ p ∈ S, p ^ (2 * m.factorization p)) < 2 * m ^ 2 := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  have h9 := nine_le_card_primeFactors_of_nielsen hN ho hp hn hq (by decide) hcop
  have hfac5 := factorization_sigma_one_sq_eq_five_of_odd_perfect ho hp hn hq hcop
  let g : ℕ → ℕ := fun p ↦ σ 1 (p ^ (2 * m.factorization p))
  have hg_ne : ∀ p ∈ m.primeFactors, g p ≠ 0 := fun p hp_mem ↦
    (ArithmeticFunction.sigma_pos 1 _
      (pow_ne_zero _ (prime_of_mem_primeFactors hp_mem).ne_zero)).ne'
  have hsig_prod : σ 1 (m ^ 2) = ∏ p ∈ m.primeFactors, g p :=
    sq_eq_prod_primeFactors_pow hm0 ▸
      sigma_one_prod_prime_pow (fun _ h ↦ prime_of_mem_primeFactors h) _
  have hsum5 : ∑ p ∈ m.primeFactors, (g p).factorization q = 5 := by
    rw [← sum_apply, ← factorization_prod hg_ne, ← hsig_prod, hfac5]
  set D := m.primeFactors.filter (fun p ↦ q ∣ g p)
  set S := m.primeFactors.filter (fun p ↦ ¬ q ∣ g p)
  have hD_le5 : D.card ≤ 5 := calc
    D.card = ∑ x ∈ D, 1 := by simp
    _ ≤ ∑ p ∈ D, (g p).factorization q := Finset.sum_le_sum fun p hpD ↦
        hq.factorization_pos_of_dvd (hg_ne p (mem_of_mem_filter p hpD)) (mem_filter.mp hpD).2
    _ ≤ ∑ p ∈ m.primeFactors, (g p).factorization q :=
        Finset.sum_le_sum_of_subset (filter_subset _ _)
    _ = 5 := hsum5
  have hpart : D.card + S.card = m.primeFactors.card := Finset.card_filter_add_card_filter_not _
  have hsub : S ⊆ m.primeFactors := filter_subset _ _
  have hndvd : ∀ p ∈ S, ¬ q ∣ g p := fun p hpS ↦ (mem_filter.mp hpS).2
  exact ⟨S, hsub, by omega, hndvd,
    dvd_sigma_one_sq_div_prod_of_not_dvd hp hn hq hcop hsub hndvd,
    pow_mul_prod_lt_two_mul_sq_of_not_dvd hp hn hq (by decide) hcop hsub hndvd⟩

/-- Four-element specialization of `Nat.exists_finset_card_ge_four_not_dvd_sigma_of_nielsen`. -/
theorem exists_finset_card_eq_four_not_dvd_sigma_of_nielsen
    (hN : NielsenOddPerfectPrimeFactorBound) {n q m : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hn : n = q ^ 5 * m ^ 2) (hq : q.Prime) (hcop : q.Coprime m) :
    ∃ T ⊆ m.primeFactors, T.card = 4 ∧
      (∀ p ∈ T, ¬ q ∣ σ 1 (p ^ (2 * m.factorization p))) ∧
      q ^ 5 ∣ σ 1 (m ^ 2 / ∏ p ∈ T, p ^ (2 * m.factorization p)) ∧
      q ^ 5 * (∏ p ∈ T, p ^ (2 * m.factorization p)) < 2 * m ^ 2 := by
  obtain ⟨S, hS_sub, h4, hS_ndvd, _, _⟩ :=
    exists_finset_card_ge_four_not_dvd_sigma_of_nielsen hN ho hp hn hq hcop
  obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq h4
  have hT_sub : T ⊆ m.primeFactors := hTS.trans hS_sub
  have hT_ndvd : ∀ p ∈ T, ¬ q ∣ σ 1 (p ^ (2 * m.factorization p)) := fun p hpT ↦ hS_ndvd p (hTS hpT)
  exact ⟨T, hT_sub, hT_card, hT_ndvd,
    dvd_sigma_one_sq_div_prod_of_not_dvd hp hn hq hcop hT_sub hT_ndvd,
    pow_mul_prod_lt_two_mul_sq_of_not_dvd hp hn hq (by decide) hcop hT_sub hT_ndvd⟩

end ExactQValuationAndComponents

end Nat
