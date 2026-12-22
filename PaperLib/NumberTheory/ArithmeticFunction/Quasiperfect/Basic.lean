module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct

import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Quasiperfect Numbers: Cattaneo's Theorem, Base Structure, and Abundancy Corridor

This module develops the foundational arithmetic theory of quasiperfect numbers, i.e., positive
natural numbers $n$ satisfying $\sigma_1(n) = 2 n + 1$, reusing the abundancy index and
Euler-product infrastructure of `AbundancyEulerProduct`:
* definition `PaperLib.Nat.IsQuasiperfect` and basic API: abundancy index $I(n) = 2 + 1 / n$,
  Euler product bound $2 < H(n)$, coprimality $\gcd(n, \sigma_1(n)) = 1$, non-divisibility of
  prime-power divisor sums by any prime factor of $n$, small negative witnesses ($0, 1, 2, 6$),
  and exclusion of prime powers and numbers with $H(n) \le 2$;
* Cattaneo's theorem (1951): every quasiperfect number is an odd square greater than $1$ with at
  least two distinct prime factors (and even valuation $2 \mid v_p(n)$ at every prime $p$);
* proper-divisor deficiency ($\sigma_1(v) < 2 v$ for every proper divisor $v \mid n$, $v < n$),
  whence `PaperLib.Nat.IsQuasiperfect.primitiveNonDeficient`, together with the congruences
  $n \equiv 1 \pmod 8$, $\sigma_1(n) \equiv 3 \pmod 8$, and exact modulo-$8$ formulas for
  $\sigma_1(p^{2 a})$;
* abundancy monotonicity along prime powers and exclusion of $105 = 3 \cdot 5 \cdot 7$ via the
  minimal corridor overshoot $I(3^2 \cdot 5^2 \cdot 7^2) = 22971 / 11025 > 2 + 1 / 11025$.

## Main definitions

- `PaperLib.Nat.IsQuasiperfect`: predicate for positive integers $n$ satisfying
  $\sigma_1(n) = 2 n + 1$.

## Main results

- Basic API: `PaperLib.Nat.isQuasiperfect_iff`,
  `PaperLib.Nat.isQuasiperfect_iff_sigma_one_eq`,
  `PaperLib.Nat.isQuasiperfect_iff_abundancyIndex_eq`,
  `PaperLib.Nat.IsQuasiperfect.abundant`, `PaperLib.Nat.IsQuasiperfect.abundancyIndex_eq`,
  `PaperLib.Nat.IsQuasiperfect.two_lt_abundancyIndex`,
  `PaperLib.Nat.IsQuasiperfect.abundancyIndex_lt_three`,
  `PaperLib.Nat.IsQuasiperfect.three_le`,
  `PaperLib.Nat.IsQuasiperfect.two_lt_abundancyEulerProd`,
  `PaperLib.Nat.IsQuasiperfect.coprime_sigma_one`,
  `PaperLib.Nat.IsQuasiperfect.prime_not_dvd_sigma_one_pow`,
  `PaperLib.Nat.sigma_one_prime_pow_lt`, `PaperLib.Nat.not_isQuasiperfect_prime_pow`,
  `PaperLib.Nat.not_isQuasiperfect_of_abundancyEulerProd_le_two`.
- Cattaneo's theorem: `PaperLib.Nat.IsQuasiperfect.odd`,
  `PaperLib.Nat.IsQuasiperfect.even_factorization`, `PaperLib.Nat.IsQuasiperfect.isSquare`,
  `PaperLib.Nat.IsQuasiperfect.eq_sq_of_odd`,
  `PaperLib.Nat.IsQuasiperfect.eq_prod_primeFactors`,
  `PaperLib.Nat.IsQuasiperfect.two_le_card_primeFactors`.
- Base structure & mod-$8$ congruences:
  `PaperLib.Nat.IsQuasiperfect.deficient_of_mem_properDivisors`,
  `PaperLib.Nat.IsQuasiperfect.sigma_one_lt_two_mul_of_mem_properDivisors`,
  `PaperLib.Nat.IsQuasiperfect.primitiveNonDeficient`,
  `PaperLib.Nat.IsQuasiperfect.mod_eight_eq_one`,
  `PaperLib.Nat.IsQuasiperfect.sigma_one_mod_eight_eq_three`,
  `PaperLib.Nat.sigma_one_prime_pow_two_mul_mod_eight`,
  `PaperLib.Nat.IsQuasiperfect.odd_card_primeFactors_mod_four_eq_one_and_mod_four_eq_two`,
  `PaperLib.Nat.IsQuasiperfect.exists_prime_mod_four_eq_one_and_mod_four_eq_two`,
  `PaperLib.Nat.IsQuasiperfect.not_eq_pow_four`.
- Monotone corridor & exclusions: `PaperLib.Nat.abundancyIndex_prime_pow_succ_sub`,
  `PaperLib.Nat.abundancyIndex_prime_pow_strictMono`,
  `PaperLib.Nat.abundancyIndex_prime_pow_mono`, `PaperLib.Nat.abundancyIndex_lt_of_dvd_of_lt`,
  `PaperLib.Nat.Prime.abundancyIndex_pow_lt_div_pred`, `PaperLib.Nat.div_pred_lt_of_lt`,
  `PaperLib.Nat.IsQuasiperfect.not_one_hundred_five_dvd`.

## References

- P. Cattaneo, *Sui numeri quasiperfetti*, Boll. Un. Mat. Ital. (3) 6 (1951), 59–62.
- H. L. Abbott, C. E. Aull, E. Brown, and D. Suryanarayana, *Quasiperfect numbers*, Acta Arith.
  22 (1973), 439–447, `doi:10.4064/aa-22-4-439-447`.
- P. Hagis and G. L. Cohen, *Some results concerning quasiperfect numbers*, J. Austral. Math. Soc.
  Ser. A 33 (1982), 275–286, `doi:10.1017/s1446788700018401`.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
  `doi:10.1007/978-0-387-26677-0`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics 163, AMS, 2015, `doi:10.1090/gsm/163`.
* Akira Toyohara, Ye Tao, Siqiong Yao, *Every quasiperfect number has at least eight distinct
  prime factors*, arXiv:2608.02066 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat PaperLib Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.sigma ArithmeticFunction.omega

section QuasiperfectAPI

/-- A natural number $n$ is *quasiperfect* if $n > 0$ and $\sigma_1(n) = 2 n + 1$. -/
@[expose] def IsQuasiperfect (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * n + 1
deriving Decidable

/-- Characterization of `PaperLib.Nat.IsQuasiperfect`. -/
theorem isQuasiperfect_iff {n : ℕ} : IsQuasiperfect n ↔ 0 < n ∧ σ 1 n = 2 * n + 1 :=
  Iff.rfl

/-- A natural number satisfies $\sigma_1(n) = 2 n + 1$ if and only if it is quasiperfect
(since $\sigma_1(0) = 0 \ne 1$). -/
theorem isQuasiperfect_iff_sigma_one_eq {n : ℕ} : σ 1 n = 2 * n + 1 ↔ IsQuasiperfect n := by
  constructor
  · intro h
    refine ⟨?_, h⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at h
    · exact hpos
  · exact fun h ↦ h.2

/-- Every quasiperfect number is strictly positive. -/
theorem IsQuasiperfect.pos {n : ℕ} (hq : IsQuasiperfect n) : 0 < n := hq.1

/-- Every quasiperfect number is nonzero. -/
theorem IsQuasiperfect.ne_zero {n : ℕ} (hq : IsQuasiperfect n) : n ≠ 0 := hq.1.ne'

/-- Every quasiperfect number $n$ satisfies $\sigma_1(n) = 2 n + 1$. -/
theorem IsQuasiperfect.sigma_one_eq {n : ℕ} (hq : IsQuasiperfect n) : σ 1 n = 2 * n + 1 := hq.2

/-- Every quasiperfect number is abundant. -/
theorem IsQuasiperfect.abundant {n : ℕ} (hq : IsQuasiperfect n) : n.Abundant := by
  rw [abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply, hq.sigma_one_eq]
  omega

/-- The abundancy index of a quasiperfect number $n$ equals $2 + 1 / n$. -/
theorem IsQuasiperfect.abundancyIndex_eq {n : ℕ} (hq : IsQuasiperfect n) :
    n.abundancyIndex = 2 + 1 / (n : ℚ) := by
  rw [abundancyIndex_eq_sigma_one_div, hq.sigma_one_eq]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  push_cast
  field_simp

/-- Every quasiperfect number has abundancy index strictly greater than $2$. -/
theorem IsQuasiperfect.two_lt_abundancyIndex {n : ℕ} (hq : IsQuasiperfect n) :
    2 < n.abundancyIndex :=
  abundant_iff_two_lt_abundancyIndex.mp hq.abundant

/-- A natural number $n$ is quasiperfect if and only if $n > 0$ and $I(n) = 2 + 1 / n$. -/
theorem isQuasiperfect_iff_abundancyIndex_eq {n : ℕ} :
    IsQuasiperfect n ↔ 0 < n ∧ n.abundancyIndex = 2 + 1 / (n : ℚ) := by
  constructor
  · intro hq
    exact ⟨hq.pos, hq.abundancyIndex_eq⟩
  · rintro ⟨hn, heq⟩
    refine ⟨hn, ?_⟩
    rw [abundancyIndex_eq_sigma_one_div] at heq
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul := congrArg (· * (n : ℚ)) heq
    rw [div_mul_cancel₀ _ hn0] at hmul
    have hmul2 : (σ 1 n : ℚ) = 2 * (n : ℚ) + 1 := by
      calc (σ 1 n : ℚ) = (2 + 1 / (n : ℚ)) * (n : ℚ) := hmul
        _ = 2 * (n : ℚ) + 1 := by field_simp
    exact_mod_cast hmul2

/-- Every quasiperfect number has abundancy Euler product strictly greater than $2$. -/
theorem IsQuasiperfect.two_lt_abundancyEulerProd {n : ℕ} (hq : IsQuasiperfect n) :
    2 < n.abundancyEulerProd :=
  two_lt_abundancyEulerProd_of_two_le_abundancyIndex hq.two_lt_abundancyIndex.le

/-- Every quasiperfect number $n$ is coprime to $\sigma_1(n)$. -/
theorem IsQuasiperfect.coprime_sigma_one {n : ℕ} (hq : IsQuasiperfect n) : n.Coprime (σ 1 n) := by
  rw [hq.sigma_one_eq, Nat.coprime_iff_gcd_eq_one]
  have h1 : n.gcd (2 * n + 1) ∣ 1 := by
    have hd1 : n.gcd (2 * n + 1) ∣ 2 * n :=
      (Nat.gcd_dvd_left n (2 * n + 1)).trans (dvd_mul_left n 2)
    have hd2 : n.gcd (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right n (2 * n + 1)
    exact (Nat.dvd_add_right hd1).mp hd2
  exact Nat.eq_one_of_dvd_one h1

/-- No prime factor $q$ of a quasiperfect number $n$ divides $\sigma_1(p^{v_p(n)})$ for any
prime factor $p$ of $n$. -/
theorem IsQuasiperfect.prime_not_dvd_sigma_one_pow {n p q : ℕ} (hn : IsQuasiperfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
    ¬ q ∣ σ 1 (p ^ n.factorization p) := by
  intro hdvd
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  have hq_n : q ∣ n := dvd_of_mem_primeFactors hq
  have hq_sig : q ∣ σ 1 n := hdvd.trans (sigma_one_prime_pow_factorization_dvd hp)
  exact hq_pr.coprime_iff_not_dvd.mp (hn.coprime_sigma_one.coprime_dvd_left hq_n) hq_sig

/-- $0$ is not quasiperfect. -/
theorem not_isQuasiperfect_zero : ¬ IsQuasiperfect 0 := fun h ↦ by
  have := h.pos; omega

/-- $1$ is not quasiperfect. -/
theorem not_isQuasiperfect_one : ¬ IsQuasiperfect 1 := by decide

/-- $2$ is not quasiperfect. -/
theorem not_isQuasiperfect_two : ¬ IsQuasiperfect 2 := by decide

/-- $6$ is not quasiperfect. -/
theorem not_isQuasiperfect_six : ¬ IsQuasiperfect 6 := by decide

/-- Every quasiperfect number satisfies $3 \le n$. -/
theorem IsQuasiperfect.three_le {n : ℕ} (hq : IsQuasiperfect n) : 3 ≤ n := by
  by_contra! hlt
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · exact not_isQuasiperfect_zero hq
  · exact not_isQuasiperfect_one hq
  · exact not_isQuasiperfect_two hq

/-- Every quasiperfect number satisfies $I(n) < 3$. -/
theorem IsQuasiperfect.abundancyIndex_lt_three {n : ℕ} (hq : IsQuasiperfect n) :
    n.abundancyIndex < 3 := by
  rw [hq.abundancyIndex_eq]
  have h3 : (3 : ℚ) ≤ n := Nat.ofNat_le_cast.mpr hq.three_le
  have hdiv : 1 / (n : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
  linarith

/-- For every prime $p$ and exponent $a \in \mathbb{N}$, $\sigma_1(p^a) < 2 p^a + 1$. -/
theorem sigma_one_prime_pow_lt {p : ℕ} (hp : p.Prime) (a : ℕ) : σ 1 (p ^ a) < 2 * p ^ a + 1 := by
  have hmul := mul_pred_sigma_one_prime_pow hp a
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : 1 ≤ p ^ a := one_le_pow₀ hp.one_le
  have h1 : 1 ≤ p ^ (a + 1) := one_le_pow₀ hp.one_le
  have hmul_lt : (p - 1) * σ 1 (p ^ a) < (p - 1) * (2 * p ^ a + 1) := by
    zify [hp.one_le, h1] at hmul ⊢
    have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp2
    have hpowz : (1 : ℤ) ≤ (p : ℤ) ^ a := by exact_mod_cast hpow
    have hmul' : ((p : ℤ) - 1) * (σ 1 (p ^ a) : ℤ) = (p : ℤ) * (p : ℤ) ^ a - 1 := by
      rw [hmul, pow_succ]; ring
    nlinarith [hpz, hpowz]
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- No prime power $p^k$ is quasiperfect. -/
theorem not_isQuasiperfect_prime_pow {p k : ℕ} (hp : p.Prime) : ¬ IsQuasiperfect (p ^ k) := by
  intro hq
  exact (sigma_one_prime_pow_lt hp k).ne hq.sigma_one_eq

/-- No natural number with abundancy Euler product at most $2$ is quasiperfect. -/
theorem not_isQuasiperfect_of_abundancyEulerProd_le_two {n : ℕ} (h : n.abundancyEulerProd ≤ 2) :
    ¬ IsQuasiperfect n :=
  fun hq ↦ not_le_of_gt hq.two_lt_abundancyEulerProd h

end QuasiperfectAPI

section CattaneoTheorem

private lemma sigma_one_odd_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    σ 1 (p ^ a) % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one, Nat.add_mod, Nat.mul_mod,
      odd_iff.mp ho, ih]
    omega

private lemma exists_prime_mod_four_eq_three_of_mod_four_eq_three {k : ℕ} (hk : k % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q % 4 = 3 := by
  have hk0 : k ≠ 0 := by omega
  have hk_odd : Odd k := odd_iff.mpr (by omega)
  by_contra! hno
  have hmod1 : ∀ p ∈ k.primeFactors, (p ^ k.factorization p) % 4 = 1 := fun p hp ↦ by
    have hpr : p.Prime := prime_of_mem_primeFactors hp
    have hpdvd : p ∣ k := dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := hk_odd.of_dvd_nat hpdvd
    have hp_ne3 : p % 4 ≠ 3 := hno p hpr hpdvd
    have hp_mod2 : p % 2 = 1 := odd_iff.mp hp_odd
    have hp_mod4 : p % 4 = 1 := by omega
    clear hp hpdvd hpr hp_odd hp_ne3 hp_mod2
    induction k.factorization p with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hp_mod4]
  have hprod1 : ∀ S : Finset ℕ, (∀ p ∈ S, (p ^ k.factorization p) % 4 = 1) →
      (∏ p ∈ S, p ^ k.factorization p) % 4 = 1 := fun S hS ↦ by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Nat.mul_mod, hS a (Finset.mem_cons_self a s),
        ih (fun p hp ↦ hS p (Finset.mem_cons_of_mem hp))]
  have hprod_k := hprod1 k.primeFactors hmod1
  have hk_prod : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hk0
  rw [hk_prod] at hprod_k
  omega

/-- Cattaneo's theorem (parity part): every quasiperfect number is odd. -/
theorem IsQuasiperfect.odd {n : ℕ} (hq : IsQuasiperfect n) : Odd n := by
  have hn0 : n ≠ 0 := hq.ne_zero
  have hsig : σ 1 n = 2 * n + 1 := hq.sigma_one_eq
  have hsig_odd : Odd (σ 1 n) := ⟨n, hsig⟩
  have heven_odd_primes : ∀ p ∈ n.primeFactors, p ≠ 2 → 2 ∣ n.factorization p := by
    intro p hp hp2
    have hpr : p.Prime := prime_of_mem_primeFactors hp
    have hp_odd : Odd p := odd_iff.mpr (hpr.eq_two_or_odd.resolve_left hp2)
    have hsig_p_odd : Odd (σ 1 (p ^ n.factorization p)) :=
      hsig_odd.of_dvd_nat (sigma_one_prime_pow_factorization_dvd hp)
    have hmod := sigma_one_odd_prime_pow_mod_two hpr hp_odd (n.factorization p)
    rw [odd_iff.mp hsig_p_odd] at hmod
    omega
  set e := n.factorization 2
  set m := ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p / 2)
  have hm_odd : Odd m := odd_finset_prod fun p hp ↦ by
    have hmem := mem_of_mem_erase hp
    exact (odd_iff.mpr ((prime_of_mem_primeFactors hmem).eq_two_or_odd.resolve_left
      (ne_of_mem_erase hp))).pow
  have hm_sq : m ^ 2 = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [← pow_mul, Nat.div_mul_cancel (heven_odd_primes p (mem_of_mem_erase hp)
        (ne_of_mem_erase hp))]
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn0
  have hn_eq : n = 2 ^ e * m ^ 2 := by
    rw [hm_sq]
    by_cases h2 : 2 ∈ n.primeFactors
    · change n = 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
      rw [Finset.mul_prod_erase n.primeFactors (fun p ↦ p ^ n.factorization p) h2, hn_prod]
    · have he0 : e = 0 :=
        Finsupp.notMem_support_iff.mp (support_factorization n ▸ h2)
      rw [he0, pow_zero, one_mul, Finset.erase_eq_of_notMem h2, hn_prod]
  have he_zero : e = 0 := by
    by_contra he0
    have hcop_2m : (2 ^ e).Coprime (m ^ 2) := (Nat.coprime_two_left.mpr hm_odd).pow e 2
    have hsig_2e : σ 1 (2 ^ e) = 2 ^ (e + 1) - 1 := by
      simpa using mul_pred_sigma_one_prime_pow prime_two e
    have hmul_eq : (2 ^ (e + 1) - 1) * σ 1 (m ^ 2) = 2 ^ (e + 1) * m ^ 2 + 1 := by
      have h1 := hsig
      conv_lhs at h1 => rw [hn_eq, hcop_2m.sigma_one_mul, hsig_2e]
      rw [h1, hn_eq]
      ring
    rcases Nat.even_or_odd e with he_even | he_odd
    · have he2 : 2 ≤ e := by obtain ⟨t, ht⟩ := he_even; omega
      have h8_dvd : 8 ∣ 2 ^ (e + 1) := by
        refine ⟨2 ^ (e - 2), ?_⟩
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
        congr 1; omega
      have h8_le : 8 ≤ 2 ^ (e + 1) := Nat.le_of_dvd (by positivity) h8_dvd
      have hmod4 : (2 ^ (e + 1) - 1) % 4 = 3 := by
        obtain ⟨r, hr⟩ := h8_dvd
        omega
      obtain ⟨q, hq_pr, hq_dvd_pow, hq_mod4⟩ :=
        exists_prime_mod_four_eq_three_of_mod_four_eq_three hmod4
      have hsplit : 2 ^ (e + 1) * m ^ 2 + 1 = (2 ^ (e + 1) - 1) * m ^ 2 + (m ^ 2 + 1) := by
        have hpos : 1 ≤ 2 ^ (e + 1) := by omega
        calc 2 ^ (e + 1) * m ^ 2 + 1
            = ((2 ^ (e + 1) - 1) + 1) * m ^ 2 + 1 := by rw [Nat.sub_add_cancel hpos]
          _ = (2 ^ (e + 1) - 1) * m ^ 2 + (m ^ 2 + 1) := by ring
      rw [hsplit] at hmul_eq
      have hq_lhs : q ∣ (2 ^ (e + 1) - 1) * σ 1 (m ^ 2) := dvd_mul_of_dvd_left hq_dvd_pow _
      have hq_term : q ∣ (2 ^ (e + 1) - 1) * m ^ 2 := dvd_mul_of_dvd_left hq_dvd_pow _
      have hq_m2 : q ∣ m ^ 2 + 1 := (Nat.dvd_add_right hq_term).mp (hmul_eq ▸ hq_lhs)
      have hfact : Fact q.Prime := ⟨hq_pr⟩
      have hz : ((m ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (m ^ 2 + 1) q).mpr hq_m2
      push_cast at hz
      have hsq : (m : ZMod q) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq hq_mod4
    · obtain ⟨k, hk⟩ := he_odd
      have h4pow : ∀ j : ℕ, 4 ^ j % 3 = 1 := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
      have h3_dvd : 3 ∣ 2 ^ (e + 1) - 1 := by
        have hpow_eq : 2 ^ (e + 1) = 4 ^ (k + 1) := by
          rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
          norm_num
        have h41 : 4 ^ (k + 1) % 3 = 1 := h4pow (k + 1)
        have hpos : 1 ≤ 4 ^ (k + 1) := one_le_pow₀ (by decide)
        rw [hpow_eq]
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have h3_sig : 3 ∣ 2 * n + 1 := by
        rw [← hsig, hn_eq, hcop_2m.sigma_one_mul, hsig_2e]
        exact dvd_mul_of_dvd_left h3_dvd _
      have hn_mod3 : n % 3 = 1 := by
        have := Nat.mod_eq_zero_of_dvd h3_sig
        omega
      set x := 2 ^ k * m
      have hn_x : n = 2 * x ^ 2 := by
        rw [hn_eq, hk]
        change 2 ^ (2 * k + 1) * m ^ 2 = 2 * (2 ^ k * m) ^ 2
        ring
      have hx3 : x % 3 < 3 := Nat.mod_lt x (by decide)
      rw [hn_x, pow_two, Nat.mul_mod, Nat.mul_mod x x] at hn_mod3
      interval_cases (x % 3) <;> simp at hn_mod3
  rw [hn_eq, he_zero, pow_zero, one_mul]
  exact hm_odd.pow

/-- Every prime valuation $v_p(n)$ of a quasiperfect number $n$ is even. -/
theorem IsQuasiperfect.even_factorization {n : ℕ} (hq : IsQuasiperfect n) (p : ℕ) :
    2 ∣ n.factorization p := by
  by_cases hp : p ∈ n.primeFactors
  · have hpr : p.Prime := prime_of_mem_primeFactors hp
    have hp_odd : Odd p := hq.odd.of_dvd_nat (dvd_of_mem_primeFactors hp)
    have hsig_odd : Odd (σ 1 (p ^ n.factorization p)) :=
      Odd.of_dvd_nat ⟨n, hq.sigma_one_eq⟩ (sigma_one_prime_pow_factorization_dvd hp)
    have hmod := sigma_one_odd_prime_pow_mod_two hpr hp_odd (n.factorization p)
    rw [odd_iff.mp hsig_odd] at hmod
    omega
  · have hz : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (support_factorization n ▸ hp)
    rw [hz]
    exact dvd_zero 2

/-- Every quasiperfect number is a perfect square. -/
theorem IsQuasiperfect.isSquare {n : ℕ} (hq : IsQuasiperfect n) : IsSquare n := by
  set m := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  refine ⟨m, ?_⟩
  have hm_sq : m * m = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    rw [← pow_two, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [← pow_mul, Nat.div_mul_cancel (hq.even_factorization p)]
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hq.ne_zero
  exact (hm_sq.trans hn_prod).symm

/-- Cattaneo's theorem: every quasiperfect number equals $m^2$ for an odd integer $m > 1$. -/
theorem IsQuasiperfect.eq_sq_of_odd {n : ℕ} (hq : IsQuasiperfect n) :
    ∃ m : ℕ, Odd m ∧ 1 < m ∧ n = m ^ 2 := by
  obtain ⟨m, hm⟩ := hq.isSquare
  have hm_sq : n = m ^ 2 := by rw [hm, pow_two]
  have hm_odd : Odd m := hq.odd.of_dvd_nat ⟨m, hm⟩
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hm_sq
    exact hq.ne_zero hm_sq
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    simp only [one_pow] at hm_sq
    exact not_isQuasiperfect_one (hm_sq ▸ hq)
  exact ⟨m, hm_odd, by omega, hm_sq⟩

/-- Prime-power product factorization of a quasiperfect number $n$ with explicitly even exponents
$2 (v_p(n) / 2)$. -/
theorem IsQuasiperfect.eq_prod_primeFactors {n : ℕ} (hq : IsQuasiperfect n) :
    n = ∏ p ∈ n.primeFactors, p ^ (2 * (n.factorization p / 2)) := by
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hq.ne_zero
  conv_lhs => rw [← hn_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [Nat.mul_div_cancel' (hq.even_factorization p)]

/-- Every prime factor $p \mid n$ of a quasiperfect number $n$ satisfies $p^2 \mid n$. -/
theorem IsQuasiperfect.sq_dvd_of_prime_dvd {n p : ℕ} (hq : IsQuasiperfect n) (hp : p.Prime)
    (hdvd : p ∣ n) : p ^ 2 ∣ n := by
  have hpos := hp.factorization_pos_of_dvd hq.ne_zero hdvd
  have heven := hq.even_factorization p
  exact (hp.pow_dvd_iff_le_factorization hq.ne_zero).mpr (by omega)

/-- Every quasiperfect number has at least three distinct prime factors. -/
theorem IsQuasiperfect.three_le_card_primeFactors {n : ℕ} (hq : IsQuasiperfect n) :
    3 ≤ n.primeFactors.card :=
  three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex hq.odd hq.two_lt_abundancyIndex.le

/-- Every quasiperfect number has at least two distinct prime factors. -/
theorem IsQuasiperfect.two_le_card_primeFactors {n : ℕ} (hq : IsQuasiperfect n) :
    2 ≤ n.primeFactors.card :=
  le_trans (by decide) hq.three_le_card_primeFactors

end CattaneoTheorem

section BaseStructureAndModEight

/-- Every proper divisor of a quasiperfect number is deficient. -/
theorem IsQuasiperfect.deficient_of_mem_properDivisors {n v : ℕ} (hq : IsQuasiperfect n)
    (hv : v ∈ n.properDivisors) : v.Deficient := by
  by_cases hv_pp : IsPrimePow v
  · exact hv_pp.deficient
  rcases eq_or_ne v 1 with rfl | hv1
  · exact deficient_one
  have hv_pos : 0 < v := pos_of_mem_properDivisors hv
  have hv_card_ne1 : v.primeFactors.card ≠ 1 := by
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ne_eq,
      ArithmeticFunction.cardDistinctFactors_eq_one_iff]
    exact hv_pp
  have hv_card_pos : 0 < v.primeFactors.card := Finset.card_pos.mpr
    ⟨v.minFac, mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd v, hv_pos.ne'⟩⟩
  have hv_card2 : 2 ≤ v.primeFactors.card := by omega
  obtain ⟨⟨k, hk⟩, hv_lt⟩ := mem_properDivisors.mp hv
  have hk_gt : 1 < k := by
    by_contra! hle
    have := Nat.mul_le_mul_left v hle
    omega
  have hex_q : ∃ q ∈ v.primeFactors, q ≠ k := by
    by_contra! hall
    have hsub : v.primeFactors ⊆ {k} := fun q hq_mem ↦ Finset.mem_singleton.mpr (hall q hq_mem)
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  obtain ⟨q, hq_mem, hqk⟩ := hex_q
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := (dvd_of_mem_primeFactors hq_mem).trans ⟨k, hk⟩
  let S : Finset ℕ := v.divisors.map ⟨(· * k), mul_left_injective₀ (by omega)⟩
  have hS_sub : S ⊆ n.divisors := fun x hx ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
    exact mem_divisors.mpr ⟨hk ▸ mul_dvd_mul_right (dvd_of_mem_divisors hd) k, hq.ne_zero⟩
  have h1_notMem : 1 ∉ S := fun hmem ↦ by
    obtain ⟨d, _, hdk⟩ := Finset.mem_map.mp hmem
    have := eq_one_of_mul_eq_one_left hdk
    omega
  have hq_notMem : q ∉ insert 1 S := by
    simp only [Finset.mem_insert, hq_pr.ne_one, false_or]
    intro hmem
    obtain ⟨d, _, hdk⟩ := Finset.mem_map.mp hmem
    have hk_dvd_q : k ∣ q := ⟨d, by simpa [mul_comm] using hdk.symm⟩
    rcases (Nat.dvd_prime hq_pr).mp hk_dvd_q with hk1 | hkq
    · omega
    · exact hqk hkq.symm
  have hsub_n : insert q (insert 1 S) ⊆ n.divisors :=
    Finset.insert_subset_iff.mpr ⟨mem_divisors.mpr ⟨hq_dvd_n, hq.ne_zero⟩,
      Finset.insert_subset_iff.mpr ⟨one_mem_divisors.mpr hq.ne_zero, hS_sub⟩⟩
  have hsum_le : ∑ x ∈ insert q (insert 1 S), x ≤ ∑ x ∈ n.divisors, x :=
    Finset.sum_le_sum_of_subset hsub_n
  have hsum_S : ∑ x ∈ S, x = (∑ d ∈ v.divisors, d) * k := by
    simp [S, Finset.sum_mul]
  rw [Finset.sum_insert hq_notMem, Finset.sum_insert h1_notMem, hsum_S,
    ← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
    hq.sigma_one_eq, hk] at hsum_le
  have hq2 : 2 ≤ q := hq_pr.two_le
  rw [deficient_iff_sigma_one_lt_two_mul]
  exact Nat.lt_of_mul_lt_mul_right (a := k) (by nlinarith)

/-- Every proper divisor $v$ of a quasiperfect number $n$ satisfies $\sigma_1(v) < 2 v$. -/
theorem IsQuasiperfect.sigma_one_lt_two_mul_of_mem_properDivisors {n v : ℕ} (hq : IsQuasiperfect n)
    (hv : v ∈ n.properDivisors) : σ 1 v < 2 * v :=
  deficient_iff_sigma_one_lt_two_mul.mp (hq.deficient_of_mem_properDivisors hv)

/-- Every quasiperfect number is primitive non-deficient. -/
theorem IsQuasiperfect.primitiveNonDeficient {n : ℕ} (hq : IsQuasiperfect n) :
    n.PrimitiveNonDeficient :=
  ⟨hq.pos, (not_deficient_iff_two_le_abundancyIndex hq.pos).mpr hq.two_lt_abundancyIndex.le,
    fun _ hd ↦ hq.deficient_of_mem_properDivisors hd⟩

/-- Any divisor $d \mid n$ of a quasiperfect number $n$ with $2 \le I(d)$ equals $n$. -/
theorem IsQuasiperfect.eq_of_dvd_of_two_le_abundancyIndex {d n : ℕ} (hq : IsQuasiperfect n)
    (hd : d ∣ n) (h2 : 2 ≤ d.abundancyIndex) : d = n :=
  by_contra fun hne ↦
    ((not_deficient_iff_two_le_abundancyIndex (pos_of_two_le_abundancyIndex h2)).mpr h2)
      (hq.deficient_of_mem_properDivisors
        (mem_properDivisors.mpr ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hq.pos hd) hne⟩))

/-- Every quasiperfect number satisfies $n \equiv 1 \pmod 8$. -/
theorem IsQuasiperfect.mod_eight_eq_one {n : ℕ} (hq : IsQuasiperfect n) : n % 8 = 1 := by
  obtain ⟨m, hm_odd, _, rfl⟩ := hq.eq_sq_of_odd
  obtain ⟨k, rfl⟩ := hm_odd
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> ring_nf <;> omega

/-- Every quasiperfect number satisfies $\sigma_1(n) \equiv 3 \pmod 8$. -/
theorem IsQuasiperfect.sigma_one_mod_eight_eq_three {n : ℕ} (hq : IsQuasiperfect n) :
    σ 1 n % 8 = 3 := by
  rw [hq.sigma_one_eq]
  have h8 := hq.mod_eight_eq_one
  omega

/-- Unified modulo-$8$ recurrence formula for $\sigma_1(p^{2 a})$ when $p$ is an odd prime:
$\sigma_1(p^{2 a}) \equiv 1 + a (p + 1) \pmod 8$. -/
theorem sigma_one_prime_pow_two_mul_mod_eight {p : ℕ} (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    σ 1 (p ^ (2 * a)) % 8 = (1 + a * (p + 1)) % 8 := by
  have hp2_mod8 : p ^ 2 % 8 = 1 := by
    obtain ⟨k, rfl⟩ := ho
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> ring_nf <;> omega
  induction a with
  | zero => simp
  | succ m ih =>
    have hstep : σ 1 (p ^ (2 * (m + 1))) = p ^ 2 * σ 1 (p ^ (2 * m)) + p + 1 := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, ArithmeticFunction.sigma_prime_pow_succ hp (2 * m + 1),
        ArithmeticFunction.sigma_prime_pow_succ hp (2 * m), pow_one]
      ring
    calc σ 1 (p ^ (2 * (m + 1))) % 8
        = (p ^ 2 * σ 1 (p ^ (2 * m)) + (p + 1)) % 8 := by rw [hstep, add_assoc]
      _ = (1 + (m + 1) * (p + 1)) % 8 := by
          rw [Nat.add_mod, Nat.mul_mod (p ^ 2), hp2_mod8, ih, one_mul, Nat.mod_mod, ← Nat.add_mod]
          congr 1; ring

private lemma sigma_one_prime_pow_two_mul_mod_eight_of_mod {p r : ℕ} (hp : p.Prime)
    (hr : p % 8 = r) (ho : Odd p) (a : ℕ) :
    σ 1 (p ^ (2 * a)) % 8 = ((r + 1) * a + 1) % 8 := by
  rw [sigma_one_prime_pow_two_mul_mod_eight hp ho a, Nat.add_mod, Nat.mul_mod a (p + 1),
    Nat.add_mod p 1, hr, ← Nat.mul_mod a (r + 1), ← Nat.add_mod]
  congr 1; ring

/-- For a prime $p \equiv 1 \pmod 8$, $\sigma_1(p^{2 a}) \equiv 2 a + 1 \pmod 8$. -/
theorem sigma_one_prime_pow_two_mul_mod_eight_of_one {p : ℕ} (hp : p.Prime) (h1 : p % 8 = 1)
    (a : ℕ) : σ 1 (p ^ (2 * a)) % 8 = (2 * a + 1) % 8 :=
  sigma_one_prime_pow_two_mul_mod_eight_of_mod hp h1 (odd_iff.mpr (by omega)) a

/-- For a prime $p \equiv 3 \pmod 8$, $\sigma_1(p^{2 a}) \equiv 4 a + 1 \pmod 8$
(equal to $1$ for even $a$ and $5$ for odd $a$). -/
theorem sigma_one_prime_pow_two_mul_mod_eight_of_three {p : ℕ} (hp : p.Prime) (h3 : p % 8 = 3)
    (a : ℕ) : σ 1 (p ^ (2 * a)) % 8 = (4 * a + 1) % 8 :=
  sigma_one_prime_pow_two_mul_mod_eight_of_mod hp h3 (odd_iff.mpr (by omega)) a

/-- For a prime $p \equiv 5 \pmod 8$, $\sigma_1(p^{2 a}) \equiv 6 a + 1 \pmod 8$. -/
theorem sigma_one_prime_pow_two_mul_mod_eight_of_five {p : ℕ} (hp : p.Prime) (h5 : p % 8 = 5)
    (a : ℕ) : σ 1 (p ^ (2 * a)) % 8 = (6 * a + 1) % 8 :=
  sigma_one_prime_pow_two_mul_mod_eight_of_mod hp h5 (odd_iff.mpr (by omega)) a

/-- For a prime $p \equiv 7 \pmod 8$, $\sigma_1(p^{2 a}) \equiv 1 \pmod 8$. -/
theorem sigma_one_prime_pow_two_mul_mod_eight_of_seven {p : ℕ} (hp : p.Prime) (h7 : p % 8 = 7)
    (a : ℕ) : σ 1 (p ^ (2 * a)) % 8 = 1 := by
  simpa using sigma_one_prime_pow_two_mul_mod_eight_of_mod hp h7 (odd_iff.mpr (by omega)) a

/-- For a prime $p \equiv 3 \pmod 4$, $\sigma_1(p^{2 a}) \equiv 1 \pmod 4$. -/
theorem sigma_one_prime_pow_two_mul_mod_four_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (h3 : p % 4 = 3) (a : ℕ) : σ 1 (p ^ (2 * a)) % 4 = 1 := by
  have ho : Odd p := odd_iff.mpr (by omega)
  have h8 := sigma_one_prime_pow_two_mul_mod_eight hp ho a
  have h4 : (σ 1 (p ^ (2 * a)) % 8) % 4 = σ 1 (p ^ (2 * a)) % 4 :=
    Nat.mod_mod_of_dvd _ (by decide)
  rw [← h4, h8, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, Nat.mul_mod a (p + 1),
    Nat.add_mod p 1, h3]
  simp

/-- If a natural number $n$ is quasiperfect, the number of prime factors $p \in P(n)$ with
$p \equiv 1 \pmod 4$ and $v_p(n) \equiv 2 \pmod 4$ is odd. -/
theorem IsQuasiperfect.odd_card_primeFactors_mod_four_eq_one_and_mod_four_eq_two
    {n : ℕ} (hq : IsQuasiperfect n) :
    Odd (n.primeFactors.filter fun p ↦ p % 4 = 1 ∧ n.factorization p % 4 = 2).card := by
  let pred : ℕ → Prop := fun p ↦ p % 4 = 1 ∧ n.factorization p % 4 = 2
  have hsig3 : (σ 1 n : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod,
      show σ 1 n % 4 = (σ 1 n % 8) % 4 from (Nat.mod_mod_of_dvd _ (by decide)).symm,
      hq.sigma_one_mod_eight_eq_three]
    decide
  have hprod : (σ 1 n : ZMod 4) =
      ∏ p ∈ n.primeFactors, (σ 1 (p ^ n.factorization p) : ZMod 4) := by
    rw [sigma_one_eq_prod_primeFactors hq.ne_zero, Nat.cast_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors pred] at hprod
  have hfactor_pos : ∀ p ∈ n.primeFactors, pred p →
      (σ 1 (p ^ n.factorization p) : ZMod 4) = 3 := by
    intro p hp hpred
    have hp_pr : p.Prime := prime_of_mem_primeFactors hp
    have hp_odd : Odd p := hq.odd.of_dvd_nat (dvd_of_mem_primeFactors hp)
    have heven : 2 ∣ n.factorization p := hq.even_factorization p
    let a := n.factorization p / 2
    have ha_eq : n.factorization p = 2 * a := (Nat.mul_div_cancel' heven).symm
    have hmod4 : σ 1 (p ^ (2 * a)) % 4 = (1 + a * (p + 1)) % 4 := by
      have h8 := sigma_one_prime_pow_two_mul_mod_eight hp_pr hp_odd a
      rw [← Nat.mod_mod_of_dvd (σ 1 (p ^ (2 * a))) (by decide : 4 ∣ 8), h8,
        Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
    obtain ⟨t, ht⟩ : ∃ t, p = 4 * t + 1 := ⟨p / 4, by have := hpred.1; omega⟩
    obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by have := hpred.2; omega⟩
    have hm : σ 1 (p ^ (2 * a)) % 4 = 3 := by
      rw [hmod4, ht, hk]
      have heq : 1 + (2 * k + 1) * (4 * t + 1 + 1) = 4 * (2 * k * t + k + t) + 3 := by ring
      rw [heq]
      omega
    rw [ha_eq, ← ZMod.natCast_mod, hm]
    rfl
  have hfactor_neg : ∀ p ∈ n.primeFactors, ¬ pred p →
      (σ 1 (p ^ n.factorization p) : ZMod 4) = 1 := by
    intro p hp hpred
    have hp_pr : p.Prime := prime_of_mem_primeFactors hp
    have hp_odd : Odd p := hq.odd.of_dvd_nat (dvd_of_mem_primeFactors hp)
    have heven : 2 ∣ n.factorization p := hq.even_factorization p
    let a := n.factorization p / 2
    have ha_eq : n.factorization p = 2 * a := (Nat.mul_div_cancel' heven).symm
    have hmod4 : σ 1 (p ^ (2 * a)) % 4 = (1 + a * (p + 1)) % 4 := by
      have h8 := sigma_one_prime_pow_two_mul_mod_eight hp_pr hp_odd a
      rw [← Nat.mod_mod_of_dvd (σ 1 (p ^ (2 * a))) (by decide : 4 ∣ 8), h8,
        Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
    have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
      obtain ⟨r, hr⟩ := hp_odd
      omega
    have hm : σ 1 (p ^ (2 * a)) % 4 = 1 := by
      rcases hp_mod with hp1 | hp3
      · obtain ⟨t, ht⟩ : ∃ t, p = 4 * t + 1 := ⟨p / 4, by omega⟩
        have ha_even : a % 2 = 0 := by
          by_contra ha_ne
          exact hpred ⟨hp1, by omega⟩
        obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
        rw [hmod4, ht, hk]
        have heq : 1 + 2 * k * (4 * t + 1 + 1) = 4 * (2 * k * t + k) + 1 := by ring
        rw [heq]
        omega
      · exact sigma_one_prime_pow_two_mul_mod_four_of_mod_four_eq_three hp_pr hp3 a
    rw [ha_eq, ← ZMod.natCast_mod, hm]
    rfl
  have h1 : ∏ p ∈ n.primeFactors.filter pred, (σ 1 (p ^ n.factorization p) : ZMod 4) =
      (3 : ZMod 4) ^ (n.primeFactors.filter pred).card := by
    rw [Finset.prod_congr rfl fun p hp ↦
        hfactor_pos p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2,
      Finset.prod_const]
  have h2 : ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ pred p),
      (σ 1 (p ^ n.factorization p) : ZMod 4) = 1 :=
    Finset.prod_eq_one fun p hp ↦
      hfactor_neg p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  rw [h1, h2, mul_one, hsig3] at hprod
  by_contra hnot
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
  have hsq : (3 : ZMod 4) ^ (k + k) = 1 := by
    rw [← two_mul, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow]
  rw [hk, hsq] at hprod
  exact (by decide : (3 : ZMod 4) ≠ 1) hprod

/-- Every quasiperfect number has at least one prime factor $p \equiv 1 \pmod 4$ with
$v_p(n) \equiv 2 \pmod 4$. -/
theorem IsQuasiperfect.exists_prime_mod_four_eq_one_and_mod_four_eq_two
    {n : ℕ} (hq : IsQuasiperfect n) :
    ∃ p ∈ n.primeFactors, p % 4 = 1 ∧ n.factorization p % 4 = 2 := by
  have hcard : 0 < (n.primeFactors.filter fun p ↦ p % 4 = 1 ∧ n.factorization p % 4 = 2).card :=
    hq.odd_card_primeFactors_mod_four_eq_one_and_mod_four_eq_two.pos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

/-- No quasiperfect number is a fourth power of a natural number. -/
theorem IsQuasiperfect.not_eq_pow_four {n : ℕ} (hq : IsQuasiperfect n) :
    ¬ ∃ m : ℕ, n = m ^ 4 := by
  rintro ⟨m, rfl⟩
  obtain ⟨p, _, _, hp4⟩ := hq.exists_prime_mod_four_eq_one_and_mod_four_eq_two
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hp4
  omega

end BaseStructureAndModEight

section MonotoneCorridorAndExclusions

/-- Consecutive prime-power abundancy difference: for a prime $p$ and exponent $a \in \mathbb{N}$,
$I(p^{a + 1}) - I(p^a) = 1 / p^{a + 1}$ in $\mathbb{Q}$. -/
theorem abundancyIndex_prime_pow_succ_sub {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ (a + 1)).abundancyIndex - (p ^ a).abundancyIndex = 1 / (p : ℚ) ^ (a + 1) := by
  rw [hp.abundancyIndex_pow_eq_sub_div (a + 1), hp.abundancyIndex_pow_eq_sub_div a]
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hpa : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a hp0
  field_simp
  ring

/-- For any prime $p$, the prime-power abundancy index $a \mapsto I(p^a)$ is strictly increasing. -/
theorem abundancyIndex_prime_pow_strictMono {p : ℕ} (hp : p.Prime) :
    StrictMono fun a ↦ (p ^ a).abundancyIndex := by
  intro a b hab
  dsimp only
  have hpow : p ^ b = p ^ a * p ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab.le]
  rw [hpow]
  exact abundancyIndex_lt_mul_right (pow_ne_zero a hp.ne_zero)
    (one_lt_pow₀ hp.one_lt (by omega))

/-- For any prime $p$, the prime-power abundancy index $a \mapsto I(p^a)$ is monotone increasing. -/
theorem abundancyIndex_prime_pow_mono {p : ℕ} (hp : p.Prime) :
    Monotone fun a ↦ (p ^ a).abundancyIndex :=
  (abundancyIndex_prime_pow_strictMono hp).monotone

/-- For positive natural numbers $d \mid n$ with $d < n$, $I(d) < I(n)$. -/
theorem abundancyIndex_lt_of_dvd_of_lt {d n : ℕ} (hd_pos : 0 < d) (hd : d ∣ n) (hlt : d < n) :
    d.abundancyIndex < n.abundancyIndex := by
  have hk_gt : 1 < n / d := by
    by_contra! hle
    have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
    have := Nat.mul_le_mul_left d hle
    omega
  conv_rhs => rw [← Nat.mul_div_cancel' hd]
  exact abundancyIndex_lt_mul_right hd_pos.ne' hk_gt

/-- For every prime $p$ and exponent $a \in \mathbb{N}$, $I(p^a) < p / (p - 1)$ in $\mathbb{Q}$. -/
theorem Prime.abundancyIndex_pow_lt_div_pred {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).abundancyIndex < (p : ℚ) / ((p : ℚ) - 1) := by
  rw [hp.abundancyIndex_pow_eq_sub_div a]
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hpa_pos : (0 : ℚ) < (p : ℚ) ^ a := pow_pos (by linarith) a
  rw [div_lt_div_iff₀ (mul_pos hpa_pos (by linarith)) (by linarith),
    show (p : ℚ) ^ (a + 1) = (p : ℚ) * (p : ℚ) ^ a by ring]
  nlinarith

/-- Strict antitonicity of the rational Euler factor $p / (p - 1)$ for $2 \le p < q$. -/
theorem div_pred_lt_of_lt {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    (q : ℚ) / ((q : ℚ) - 1) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp
  have hpq_q : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  have h1 : σ 1 p = p + 1 := by
    simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hp 0
  rw [show (2 : ℕ) = 1 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 1, pow_one, h1]
  ring

/-- No quasiperfect number is divisible by $105 = 3 \cdot 5 \cdot 7$. -/
theorem IsQuasiperfect.not_one_hundred_five_dvd {n : ℕ} (hq : IsQuasiperfect n) : ¬ 105 ∣ n := by
  intro h105
  have h3 : 3 ^ 2 ∣ n := hq.sq_dvd_of_prime_dvd prime_three ((by decide : 3 ∣ 105).trans h105)
  have h5 : 5 ^ 2 ∣ n := hq.sq_dvd_of_prime_dvd prime_five ((by decide : 5 ∣ 105).trans h105)
  have h7 : 7 ^ 2 ∣ n := hq.sq_dvd_of_prime_dvd prime_seven ((by decide : 7 ∣ 105).trans h105)
  have h11025 : (11025 : ℕ) ∣ n := by
    have hd : 3 ^ 2 * (5 ^ 2 * 7 ^ 2) ∣ n :=
      (by decide : (3 ^ 2 : ℕ).Coprime (5 ^ 2 * 7 ^ 2)).mul_dvd_of_dvd_of_dvd h3
        ((by decide : (5 ^ 2 : ℕ).Coprime (7 ^ 2)).mul_dvd_of_dvd_of_dvd h5 h7)
    simpa [show (11025 : ℕ) = 3 ^ 2 * (5 ^ 2 * 7 ^ 2) by norm_num] using hd
  have hsig : σ 1 11025 = 22971 := by
    have hc1 : (3 ^ 2 : ℕ).Coprime (5 ^ 2 * 7 ^ 2) := by decide
    have hc2 : (5 ^ 2 : ℕ).Coprime (7 ^ 2) := by decide
    rw [show (11025 : ℕ) = 3 ^ 2 * (5 ^ 2 * 7 ^ 2) by norm_num, hc1.sigma_one_mul,
      hc2.sigma_one_mul, sigma_one_prime_sq prime_three, sigma_one_prime_sq prime_five,
      sigma_one_prime_sq prime_seven]
    norm_num
  have hab : (2 : ℚ) ≤ (11025 : ℕ).abundancyIndex := by
    rw [abundancyIndex_eq_sigma_one_div, hsig]
    norm_num
  have h_eq : (11025 : ℕ) = n := hq.eq_of_dvd_of_two_le_abundancyIndex h11025 hab
  have hsig_n := hq.sigma_one_eq
  rw [← h_eq, hsig] at hsig_n
  omega

end MonotoneCorridorAndExclusions

end PaperLib.Nat
