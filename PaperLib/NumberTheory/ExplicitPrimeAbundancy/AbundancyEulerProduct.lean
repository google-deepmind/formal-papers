module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddAbundancy
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Data.Nat.ExactDivisor

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Abundancy Euler Product, Primitive Non-Deficient Numbers, and Extreme Prime Factors

Multiplicative, asymptotic, and extremal prime-factor infrastructure for the abundancy index
$I(n) = \sigma_1(n) / n$ on top of `OddAbundancy` and `TauCeti.Data.Nat.ExactDivisor`:
* elementary inequalities for $p / (p - 1)$, odd prime-factor helpers, exact-divisor
  characterization via `TauCeti.Nat.IsExactDivisor`, and closed-form $\sigma_1(p^a)$ identities;
* complete `Nat.abundancyIndex` API: divisor-reciprocal representation $\sum_{d \mid n} 1 / d$,
  monotonicity and strict multiplication laws, coprime multiplicativity, prime-factor product
  decomposition, geometric-sum formulas over $\mathbb{Q}$ and $\mathbb{R}$, and single-prime
  quotient identity;
* `Nat.PrimitiveNonDeficient` (primitive non-deficient numbers), characterizations via
  $I(n) \ge 2$ and prime quotients $n / p$, existence of a primitive non-deficient divisor,
  witnesses ($6$, $945$, and non-examples $0$, $1$, $12$), and `IsLeast` minimality of $945$;
* `Nat.primeRecipSum` ($T(n) = \sum_{p \mid n} 1 / p$), `Nat.abundancyEulerProd`
  ($H(n) = \prod_{p \mid n} p / (p - 1)$) with $\lim_{k \to \infty} I(n^k) = H(n)$, and
  `Nat.abundancySurplus` ($S(n) = H(n) - 2$);
* generalized Puchta lemma bounding $\min_{p \mid n} p^{v_p(n) + 1}$ in
  terms of $\omega(n)$, $n.\mathrm{minFac}$, and any positive lower bound $\alpha \le S(n)$;
* `Nat.greatestPrimeFactor` and `Nat.secondGreatestPrimeFactor` with full API and bridges to
  `Finset.orderEmbOfFin`.

## Main declarations

- Helpers & exact divisors: `Nat.nat_div_pred_le`, `Nat.one_lt_prime_div_pred`,
  `Nat.odd_and_three_le_of_odd_of_mem_primeFactors`, `Nat.odd_finset_prod`,
  `Nat.isExactDivisor_prime_pow_iff_factorization_eq`, `Nat.mul_pred_sigma_one_prime_pow`,
  `Nat.sigma_one_prime_pow_eq_div`, `Nat.sigma_one_eq_prod_primeFactors`.
- Abundancy API: `Nat.abundancyIndex_eq_sigma_one_div`,
  `Nat.abundancyIndex_eq_sum_one_div_divisors`, `Nat.abundancyIndex_lt_mul_right`,
  `Nat.Coprime.abundancyIndex_mul`, `Nat.abundancyIndex_eq_prod_primeFactors`,
  `Nat.Prime.cast_abundancyIndex_pow_eq_mul_one_sub`, `Nat.abundancyIndex_mul_div_prime`.
- Primitive non-deficient, Euler product, Puchta, & extreme primes: `Nat.PrimitiveNonDeficient`,
  `Nat.exists_primitiveNonDeficient_dvd`, `Nat.isLeast_odd_primitiveNonDeficient`,
  `Nat.primeRecipSum`, `Nat.abundancyEulerProd`, `Nat.abundancySurplus`,
  `Nat.tendsto_abundancyIndex_pow`,
  `Nat.PrimitiveNonDeficient.exists_prime_pow_factorization_succ_lt`,
  `Nat.greatestPrimeFactor`, `Nat.secondGreatestPrimeFactor`.

## References

* Joshua Zelinsky, *The sum of the reciprocals of the prime divisors of an odd perfect or odd
  primitive non-deficient number*, arXiv:2402.14234 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset Filter UniqueFactorizationMonoid
open scoped ArithmeticFunction.sigma Topology

section HelpersAndExactDivisor

/-- The Euler-factor ratio $x / (x - 1)$ is antitone on integers $\ge 2$. -/
theorem nat_div_pred_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
  have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- For every prime $p$, the Euler factor $p / (p - 1)$ strictly exceeds $1$. -/
theorem one_lt_prime_div_pred {p : ℕ} (hp : p.Prime) : 1 < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
  rw [one_lt_div (by linarith)]; linarith

/-- Every prime factor $p$ of an odd natural number $n$ is odd and satisfies $3 \le p$. -/
theorem odd_and_three_le_of_odd_of_mem_primeFactors {n p : ℕ} (ho : Odd n)
    (hp : p ∈ n.primeFactors) : Odd p ∧ 3 ≤ p := by
  have hpr : p.Prime := prime_of_mem_primeFactors hp
  have hodd : Odd p := ho.of_dvd_nat (dvd_of_mem_primeFactors hp)
  have hne2 : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hodd) (by decide)
  exact ⟨hodd, by have := hpr.two_le; omega⟩

/-- A finite product of odd natural numbers is odd. -/
theorem odd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    exact (h a (mem_cons_self a t)).mul (ih fun i hi ↦ h i (mem_cons_of_mem hi))

/-- For a prime $p$ and nonzero $k, n$, `TauCeti.Nat.IsExactDivisor (p ^ k) n` holds iff
$v_p(n) = k$. -/
theorem isExactDivisor_prime_pow_iff_factorization_eq {p k n : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hn : n ≠ 0) :
    TauCeti.Nat.IsExactDivisor (p ^ k) n ↔ n.factorization p = k := by
  constructor
  · intro h
    rcases ((TauCeti.Nat.isExactDivisor_iff_factorization hn).mp h).2 p with h0 | heq
    · rw [hp.factorization_pow, Finsupp.single_eq_same] at h0; exact absurd h0 hk
    · rw [hp.factorization_pow, Finsupp.single_eq_same] at heq; exact heq.symm
  · rintro rfl; exact TauCeti.Nat.isExactDivisor_primePow

/-- Geometric-sum product identity $(p - 1) \sigma_1(p^a) = p^{a+1} - 1$ for prime $p$. -/
theorem mul_pred_sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) = p ^ (a + 1) - 1 := by
  have hadd : (p - 1) * σ 1 (p ^ a) + 1 = p ^ (a + 1) := by
    induction a with
    | zero => simp [Nat.sub_add_cancel hp.one_lt.le]
    | succ m ih =>
      rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one]
      calc (p - 1) * (p * σ 1 (p ^ m) + 1) + 1
          = p * ((p - 1) * σ 1 (p ^ m)) + ((p - 1) + 1) := by ring
        _ = p * ((p - 1) * σ 1 (p ^ m) + 1) := by rw [Nat.sub_add_cancel hp.one_lt.le]; ring
        _ = p * p ^ (m + 1) := by rw [ih]
        _ = p ^ (m + 2) := by ring
  omega

/-- Closed-form quotient identity $\sigma_1(p^a) = (p^{a+1} - 1) / (p - 1)$ in $\mathbb{N}$. -/
theorem sigma_one_prime_pow_eq_div {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ a) = (p ^ (a + 1) - 1) / (p - 1) := by
  rw [← mul_pred_sigma_one_prime_pow hp a,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- Prime-power product factorization of $\sigma_1(n)$ for nonzero $n \in \mathbb{N}$. -/
theorem sigma_one_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hn_prod]
  exact sigma_one_prod_prime_pow (fun _ h ↦ prime_of_mem_primeFactors h) _

/-- For every $p \in n.\mathrm{primeFactors}$, $\sigma_1(p^{v_p(n)}) \mid \sigma_1(n)$. -/
theorem sigma_one_prime_pow_factorization_dvd {n p : ℕ} (hp : p ∈ n.primeFactors) :
    σ 1 (p ^ n.factorization p) ∣ σ 1 n := by
  rw [sigma_one_eq_prod_primeFactors (mem_primeFactors.mp hp).2.2]
  exact Finset.dvd_prod_of_mem _ hp

/-- For an odd prime $p$ and an even exponent $a$, $\sigma_1(p^a)$ is odd. -/
theorem odd_sigma_one_prime_pow_of_even {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : Even a) :
    Odd (σ 1 (p ^ a)) := by
  have hmod : ∀ m : ℕ, σ 1 (p ^ m) % 2 = (m + 1) % 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ArithmeticFunction.sigma_prime_pow_succ hp k, pow_one, Nat.add_mod, Nat.mul_mod,
        odd_iff.mp ho, ih]; omega
  obtain ⟨k, rfl⟩ := ha; exact odd_iff.mpr (by rw [hmod]; omega)

end HelpersAndExactDivisor

section AbundancyIndexAPI

/-- Express `Nat.abundancyIndex` via the divisor-sum function $\sigma_1$. -/
theorem abundancyIndex_eq_sigma_one_div (n : ℕ) :
    n.abundancyIndex = (σ 1 n : ℚ) / (n : ℚ) := by
  rw [abundancyIndex, ArithmeticFunction.sigma_one_apply]

/-- The abundancy index of $0$ is $0$ (by totalized division $0 / 0 = 0$). -/
@[simp] theorem abundancyIndex_zero : (0 : ℕ).abundancyIndex = 0 := by simp [abundancyIndex]

/-- The abundancy index of $1$ is $1$. -/
@[simp] theorem abundancyIndex_one : (1 : ℕ).abundancyIndex = 1 := by simp [abundancyIndex]

/-- For nonzero $n$, $I(n) = \sum_{d \mid n} 1 / d$ in $\mathbb{Q}$. -/
theorem abundancyIndex_eq_sum_one_div_divisors {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ) := by
  rw [abundancyIndex_eq_sigma_one_div, ArithmeticFunction.sigma_eq_sum_div]
  simp only [pow_one, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_mem_divisors hd).ne'
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcast : ((n / d : ℕ) : ℚ) * (d : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (dvd_of_mem_divisors hd)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hn0 hd0]; linarith

/-- For nonzero $n$, $(I(n) : \mathbb{R}) = \sum_{d \mid n} 1 / d$ in $\mathbb{R}$. -/
theorem cast_abundancyIndex_eq_sum_one_div_divisors_real {n : ℕ} (hn : n ≠ 0) :
    (n.abundancyIndex : ℝ) = ∑ d ∈ n.divisors, (1 : ℝ) / (d : ℝ) := by
  rw [abundancyIndex_eq_sum_one_div_divisors hn]; push_cast; rfl

/-- The abundancy index of every natural number is nonnegative. -/
theorem abundancyIndex_nonneg (n : ℕ) : 0 ≤ n.abundancyIndex := by
  rw [abundancyIndex_eq_sigma_one_div]; positivity

/-- The abundancy index of every positive natural number is strictly positive. -/
theorem abundancyIndex_pos {n : ℕ} (hn : 0 < n) : 0 < n.abundancyIndex := by
  rw [abundancyIndex_eq_sigma_one_div]
  exact _root_.div_pos (Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 n hn.ne'))
    (Nat.cast_pos.mpr hn)

/-- Any natural number with $2 \le I(n)$ is positive. -/
theorem pos_of_two_le_abundancyIndex {n : ℕ} (h : 2 ≤ n.abundancyIndex) : 0 < n := by
  by_contra! h0
  rw [Nat.le_zero.mp h0, abundancyIndex_zero] at h; norm_num at h

/-- Any natural number with $2 \le I(n)$ satisfies $2 \le n$. -/
theorem two_le_of_two_le_abundancyIndex {n : ℕ} (h : 2 ≤ n.abundancyIndex) : 2 ≤ n := by
  by_contra! hlt; interval_cases n <;> norm_num at h

/-- A positive natural number $n$ is deficient if and only if $I(n) < 2$. -/
theorem deficient_iff_abundancyIndex_lt_two {n : ℕ} (hn : 0 < n) :
    n.Deficient ↔ n.abundancyIndex < 2 := by
  rw [deficient_iff_sigma_one_lt_two_mul, abundancyIndex_eq_sigma_one_div,
    div_lt_iff₀ (Nat.cast_pos.mpr hn)]
  exact_mod_cast Iff.rfl

/-- A positive natural number $n$ is non-deficient if and only if $2 \le I(n)$. -/
theorem not_deficient_iff_two_le_abundancyIndex {n : ℕ} (hn : 0 < n) :
    ¬ n.Deficient ↔ 2 ≤ n.abundancyIndex := by
  rw [deficient_iff_abundancyIndex_lt_two hn, not_lt]

/-- Multiplying by a nonzero natural number does not decrease the abundancy index. -/
theorem abundancyIndex_le_mul_right {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a.abundancyIndex ≤ (a * b).abundancyIndex :=
  abundancyIndex_le_of_dvd (mul_ne_zero ha hb) (dvd_mul_right a b)

/-- Multiplying a nonzero natural number by $b > 1$ strictly increases the abundancy index. -/
theorem abundancyIndex_lt_mul_right {a b : ℕ} (ha : a ≠ 0) (hb : 1 < b) :
    a.abundancyIndex < (a * b).abundancyIndex := by
  have hab0 : a * b ≠ 0 := mul_ne_zero ha (by omega)
  rw [abundancyIndex_eq_sum_one_div_divisors ha, abundancyIndex_eq_sum_one_div_divisors hab0]
  have hsub : a.divisors ⊆ (a * b).divisors := fun d hd ↦
    mem_divisors.mpr ⟨(dvd_of_mem_divisors hd).trans (dvd_mul_right a b), hab0⟩
  have hnot : a * b ∉ a.divisors := fun h ↦ by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (dvd_of_mem_divisors h)
    have := lt_mul_of_one_lt_right (Nat.pos_of_ne_zero ha) hb; omega
  exact Finset.sum_lt_sum_of_subset hsub (mem_divisors_self _ hab0) hnot
    (by positivity) fun _ _ _ ↦ by positivity

/-- For nonzero $a, b$, $(a b).\mathrm{abundancyIndex} = a.\mathrm{abundancyIndex}$ iff $b = 1$. -/
theorem abundancyIndex_mul_eq_left_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).abundancyIndex = a.abundancyIndex ↔ b = 1 :=
  ⟨fun heq ↦ by by_contra hne; exact (abundancyIndex_lt_mul_right ha (by omega)).ne' heq,
    fun h ↦ by simp [h]⟩

/-- Every proper multiple $m n$ ($m > 1$) of a number $n$ with $2 \le I(n)$ is abundant. -/
theorem abundant_mul_of_two_le_abundancyIndex {m n : ℕ} (hn : 2 ≤ n.abundancyIndex)
    (hm : 1 < m) : (m * n).Abundant := by
  rw [abundant_iff_two_lt_abundancyIndex, mul_comm]
  exact hn.trans_lt (abundancyIndex_lt_mul_right (pos_of_two_le_abundancyIndex hn).ne' hm)

/-- Multiplicativity of `Nat.abundancyIndex` on coprime natural numbers (unconditional,
including when $m = 0$ or $n = 0$). -/
theorem Coprime.abundancyIndex_mul {m n : ℕ} (h : m.Coprime n) :
    (m * n).abundancyIndex = m.abundancyIndex * n.abundancyIndex := by
  simp_rw [abundancyIndex_eq_sigma_one_div]; rw [h.sigma_one_mul]; push_cast; ring

/-- Multiplicativity of `Nat.abundancyIndex` across finite prime-power products. -/
theorem abundancyIndex_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ) :
    (∏ p ∈ S, p ^ f p).abundancyIndex = ∏ p ∈ S, (p ^ f p).abundancyIndex := by
  simp_rw [abundancyIndex_eq_sigma_one_div]
  rw [sigma_one_prod_prime_pow hS f, Finset.prod_natCast, Finset.prod_natCast,
    ← Finset.prod_div_distrib]

/-- Factorization of `Nat.abundancyIndex` over the prime powers $p^{v_p(n)}$ for $n \ne 0$. -/
theorem abundancyIndex_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, (p ^ n.factorization p).abundancyIndex := by
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hn_prod]
  exact abundancyIndex_prod_prime_pow (fun _ h ↦ prime_of_mem_primeFactors h) _

/-- Closed-form rational formula for the abundancy index of a prime power $p^a$. -/
theorem Prime.abundancyIndex_pow_eq_sub_div {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).abundancyIndex = ((p : ℚ) ^ (a + 1) - 1) / ((p : ℚ) ^ a * ((p : ℚ) - 1)) := by
  rw [abundancyIndex_eq_sigma_one_div]
  have hsub : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp.two_le; linarith
  have hpa : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hid : ((p : ℚ) - 1) * (σ 1 (p ^ a) : ℚ) = (p : ℚ) ^ (a + 1) - 1 := by
    have hcast : (((p - 1) * σ 1 (p ^ a) : ℕ) : ℚ) = ((p ^ (a + 1) - 1 : ℕ) : ℚ) := by
      exact_mod_cast mul_pred_sigma_one_prime_pow hp a
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
      Nat.cast_sub (one_le_pow₀ hp.one_le), Nat.cast_pow, Nat.cast_one] at hcast
  rw [Nat.cast_pow, div_eq_div_iff hpa (mul_ne_zero hpa hsub)]
  calc (σ 1 (p ^ a) : ℚ) * ((p : ℚ) ^ a * ((p : ℚ) - 1))
      = (p : ℚ) ^ a * (((p : ℚ) - 1) * (σ 1 (p ^ a) : ℚ)) := by ring
    _ = ((p : ℚ) ^ (a + 1) - 1) * (p : ℚ) ^ a := by rw [hid]; ring

/-- Real Euler-factor form $I(p^a) = \frac{p}{p - 1}\bigl(1 - p^{-(a+1)}\bigr)$. -/
theorem Prime.cast_abundancyIndex_pow_eq_mul_one_sub {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((p ^ a).abundancyIndex : ℝ) =
      ((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (a + 1)) := by
  rw [hp.abundancyIndex_pow_eq_sub_div a]; push_cast
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

/-- Geometric-sum representation of $(I(p^a) : \mathbb{R})$ for a prime $p$. -/
theorem Prime.cast_abundancyIndex_pow_eq_geom_sum_real {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((p ^ a).abundancyIndex : ℝ) = ∑ i ∈ Finset.range (a + 1), (1 : ℝ) / (p : ℝ) ^ i := by
  rw [cast_abundancyIndex_eq_sum_one_div_divisors_real (pow_ne_zero a hp.ne_zero),
    divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow]

/-- Real product of geometric sums representing $(I(n) : \mathbb{R})$ for nonzero $n$. -/
theorem cast_abundancyIndex_eq_prod_geom_sum_real {n : ℕ} (hn : n ≠ 0) :
    (n.abundancyIndex : ℝ) =
      ∏ p ∈ n.primeFactors,
        ∑ i ∈ Finset.range (n.factorization p + 1), (1 : ℝ) / (p : ℝ) ^ i := by
  rw [abundancyIndex_eq_prod_primeFactors hn]; push_cast
  exact Finset.prod_congr rfl fun p hp ↦
    (prime_of_mem_primeFactors hp).cast_abundancyIndex_pow_eq_geom_sum_real _

/-- Single-prime quotient identity for $q \in n.\mathrm{primeFactors}$:
$I(q^{v_q(n) - 1}) \cdot I(n) = I(q^{v_q(n)}) \cdot I(n / q)$. -/
theorem abundancyIndex_mul_div_prime {n q : ℕ} (hq : q ∈ n.primeFactors) :
    (q ^ (n.factorization q - 1)).abundancyIndex * n.abundancyIndex =
      (q ^ n.factorization q).abundancyIndex * (n / q).abundancyIndex := by
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  set a := n.factorization q
  have ha_pos : 1 ≤ a :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hq))
  have hexact : TauCeti.Nat.IsExactDivisor (q ^ a) n := TauCeti.Nat.isExactDivisor_primePow
  set m := n / q ^ a
  have hcop_qa_m : (q ^ a).Coprime m := hexact.coprime
  have hcop_prev : (q ^ (a - 1)).Coprime m :=
    ((Nat.coprime_pow_left_iff ha_pos q m).mp hcop_qa_m).pow_left (a - 1)
  have hn_eq : n = q ^ a * m := (Nat.mul_div_cancel' hexact.dvd).symm
  have hdiv_eq : n / q = q ^ (a - 1) * m := by
    have ha_eq : a = a - 1 + 1 := by omega
    conv_lhs =>
      rw [hn_eq, ha_eq, pow_succ, mul_assoc, mul_comm q m, ← mul_assoc,
        Nat.mul_div_cancel _ hq_pr.pos]
  rw [hdiv_eq, hn_eq, hcop_qa_m.abundancyIndex_mul, hcop_prev.abundancyIndex_mul]; ring

end AbundancyIndexAPI

section PrimitiveNonDeficient

/-- A natural number $n$ is *primitive non-deficient* if $n > 0$, $n$ is not deficient
($I(n) \ge 2$), and every proper divisor of $n$ is deficient ($I(d) < 2$). -/
def PrimitiveNonDeficient (n : ℕ) : Prop :=
  0 < n ∧ ¬ n.Deficient ∧ ∀ d ∈ n.properDivisors, d.Deficient

/-- Unfolding characterization of `Nat.PrimitiveNonDeficient`. -/
@[grind =]
theorem primitiveNonDeficient_iff {n : ℕ} :
    n.PrimitiveNonDeficient ↔
      0 < n ∧ ¬ n.Deficient ∧ ∀ d ∈ n.properDivisors, d.Deficient :=
  Iff.rfl

/-- Characterization of `Nat.PrimitiveNonDeficient` via `Nat.abundancyIndex`. -/
theorem primitiveNonDeficient_iff_abundancyIndex {n : ℕ} :
    n.PrimitiveNonDeficient ↔
      2 ≤ n.abundancyIndex ∧ ∀ d ∈ n.properDivisors, d.abundancyIndex < 2 := by
  constructor
  · rintro ⟨hn, hnd, hprop⟩
    exact ⟨(not_deficient_iff_two_le_abundancyIndex hn).mp hnd, fun d hd ↦
      (deficient_iff_abundancyIndex_lt_two (pos_of_mem_properDivisors hd)).mp (hprop d hd)⟩
  · rintro ⟨h2, hprop⟩
    have hn : 0 < n := pos_of_two_le_abundancyIndex h2
    exact ⟨hn, (not_deficient_iff_two_le_abundancyIndex hn).mpr h2, fun d hd ↦
      (deficient_iff_abundancyIndex_lt_two (pos_of_mem_properDivisors hd)).mpr (hprop d hd)⟩

/-- Characterization of `Nat.PrimitiveNonDeficient` via prime quotients $n / p$:
$n$ is primitive non-deficient iff $2 \le I(n)$ and $n / p$ is deficient for every $p \mid n$. -/
theorem primitiveNonDeficient_iff_div_primeFactors {n : ℕ} :
    n.PrimitiveNonDeficient ↔
      2 ≤ n.abundancyIndex ∧ ∀ p ∈ n.primeFactors, (n / p).Deficient := by
  constructor
  · intro h
    refine ⟨(not_deficient_iff_two_le_abundancyIndex h.1).mp h.2.1,
      fun p hp ↦ h.2.2 (n / p) ?_⟩
    exact mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd (dvd_of_mem_primeFactors hp),
      Nat.div_lt_self h.1 (prime_of_mem_primeFactors hp).one_lt⟩
  · rintro ⟨h2, hdiv⟩
    have hn_pos : 0 < n := pos_of_two_le_abundancyIndex h2
    refine ⟨hn_pos, (not_deficient_iff_two_le_abundancyIndex hn_pos).mpr h2, fun d hd ↦ ?_⟩
    obtain ⟨hd_dvd, hd_lt⟩ := mem_properDivisors.mp hd
    set k := n / d
    have hdk : d * k = n := Nat.mul_div_cancel' hd_dvd
    have hk_gt : 1 < k := by
      by_contra! hle; have := Nat.mul_le_mul_left d hle; omega
    set p := k.minFac
    have hp_pr : p.Prime := minFac_prime (by omega)
    have hp_dvd_k : p ∣ k := minFac_dvd k
    have hp_dvd_n : p ∣ n := hdk ▸ dvd_mul_of_dvd_right hp_dvd_k d
    have hp_mem : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨hp_pr, hp_dvd_n, hn_pos.ne'⟩
    have hd_dvd_np : d ∣ n / p := by
      obtain ⟨r, hr⟩ := hp_dvd_k
      refine ⟨r, ?_⟩
      rw [show n = d * r * p by rw [← hdk, hr]; ring, Nat.mul_div_cancel _ hp_pr.pos]
    have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hp_dvd_n) hp_pr.pos
    exact (deficient_iff_abundancyIndex_lt_two (pos_of_mem_properDivisors hd)).mpr
      ((abundancyIndex_le_of_dvd hnp_pos.ne' hd_dvd_np).trans_lt
        ((deficient_iff_abundancyIndex_lt_two hnp_pos).mp (hdiv p hp_mem)))

/-- A primitive non-deficient number is positive. -/
theorem PrimitiveNonDeficient.pos {n : ℕ} (h : n.PrimitiveNonDeficient) : 0 < n := h.1

/-- A primitive non-deficient number is nonzero. -/
theorem PrimitiveNonDeficient.ne_zero {n : ℕ} (h : n.PrimitiveNonDeficient) : n ≠ 0 := h.1.ne'

/-- A primitive non-deficient number is not deficient. -/
theorem PrimitiveNonDeficient.not_deficient {n : ℕ} (h : n.PrimitiveNonDeficient) :
    ¬ n.Deficient := h.2.1

/-- A primitive non-deficient number satisfies $2 \le I(n)$. -/
theorem PrimitiveNonDeficient.two_le_abundancyIndex {n : ℕ} (h : n.PrimitiveNonDeficient) :
    2 ≤ n.abundancyIndex :=
  (not_deficient_iff_two_le_abundancyIndex h.pos).mp h.not_deficient

/-- A primitive non-deficient number satisfies $2 \le n$. -/
theorem PrimitiveNonDeficient.two_le {n : ℕ} (h : n.PrimitiveNonDeficient) : 2 ≤ n :=
  two_le_of_two_le_abundancyIndex h.two_le_abundancyIndex

/-- Every proper divisor of a primitive non-deficient number is deficient. -/
theorem PrimitiveNonDeficient.deficient_of_mem_properDivisors {n d : ℕ}
    (h : n.PrimitiveNonDeficient) (hd : d ∈ n.properDivisors) : d.Deficient :=
  h.2.2 d hd

/-- Every primitive non-deficient number has at least two distinct prime factors. -/
theorem PrimitiveNonDeficient.two_le_card_primeFactors {n : ℕ} (h : n.PrimitiveNonDeficient) :
    2 ≤ n.primeFactors.card :=
  (minFac_prime (by have := h.two_le; omega)).two_le.trans
    (minFac_le_card_primeFactors_of_two_le_abundancyIndex h.two_le_abundancyIndex)

/-- Every perfect number is primitive non-deficient. -/
theorem Perfect.primitiveNonDeficient {n : ℕ} (hp : n.Perfect) : n.PrimitiveNonDeficient :=
  ⟨hp.2, (not_deficient_iff_two_le_abundancyIndex hp.2).mpr hp.abundancyIndex_eq_two.ge,
    fun _ hd ↦ hp.deficient_of_mem_properDivisors hd⟩

/-- Every positive non-deficient natural number is divisible by a primitive non-deficient number. -/
theorem exists_primitiveNonDeficient_dvd {n : ℕ} (hn : 0 < n) (hnd : ¬ n.Deficient) :
    ∃ d, d ∣ n ∧ d.PrimitiveNonDeficient := by
  classical
  have hex : ∃ d : ℕ, d ∣ n ∧ 0 < d ∧ ¬ d.Deficient := ⟨n, dvd_rfl, hn, hnd⟩
  set d := Nat.find hex
  have hd_spec : d ∣ n ∧ 0 < d ∧ ¬ d.Deficient := Nat.find_spec hex
  refine ⟨d, hd_spec.1, hd_spec.2.1, hd_spec.2.2, fun e he ↦ ?_⟩
  by_contra hnot
  exact Nat.find_min hex (mem_properDivisors.mp he).2
    ⟨(mem_properDivisors.mp he).1.trans hd_spec.1, pos_of_mem_properDivisors he, hnot⟩

/-- $0$ is not primitive non-deficient. -/
@[simp]
theorem not_primitiveNonDeficient_zero : ¬ (0 : ℕ).PrimitiveNonDeficient := fun h ↦ by
  have := h.pos; omega

/-- $1$ is not primitive non-deficient. -/
@[simp]
theorem not_primitiveNonDeficient_one : ¬ (1 : ℕ).PrimitiveNonDeficient := fun h ↦
  h.not_deficient deficient_one

/-- $6$ is primitive non-deficient (as a perfect number). -/
theorem primitiveNonDeficient_six : (6 : ℕ).PrimitiveNonDeficient :=
  (show (6 : ℕ).Perfect by decide).primitiveNonDeficient

/-- $12$ is not primitive non-deficient, since its proper divisor $6$ is not deficient. -/
theorem not_primitiveNonDeficient_twelve : ¬ (12 : ℕ).PrimitiveNonDeficient := fun h ↦
  primitiveNonDeficient_six.not_deficient
    (h.deficient_of_mem_properDivisors (by decide : 6 ∈ (12 : ℕ).properDivisors))

/-- $945 = 3^3 \cdot 5 \cdot 7$ is primitive non-deficient. -/
theorem primitiveNonDeficient_945 : (945 : ℕ).PrimitiveNonDeficient := by
  have h2 : (2 : ℚ) ≤ (945 : ℕ).abundancyIndex := by
    rw [abundancyIndex_nine_hundred_forty_five]; norm_num
  refine primitiveNonDeficient_iff_div_primeFactors.mpr ⟨h2, fun p hp ↦ ?_⟩
  have hp_dvd : p ∣ 945 := dvd_of_mem_primeFactors hp
  have hp_pr : p.Prime := prime_of_mem_primeFactors hp
  have h945 : Odd (945 : ℕ) := ⟨472, rfl⟩
  have hq_odd : Odd (945 / p) := h945.of_dvd_nat (Nat.div_dvd_of_dvd hp_dvd)
  have hq_lt : 945 / p < 945 := Nat.div_lt_self (by norm_num) hp_pr.one_lt
  have hq_pos : 0 < 945 / p := Nat.div_pos (Nat.le_of_dvd (by norm_num) hp_dvd) hp_pr.pos
  by_contra hnd
  have := nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex hq_odd
    ((not_deficient_iff_two_le_abundancyIndex hq_pos).mp hnd)
  omega

/-- Non-vacuity witness for `Nat.PrimitiveNonDeficient`. -/
theorem exists_primitiveNonDeficient : ∃ n : ℕ, n.PrimitiveNonDeficient :=
  ⟨6, primitiveNonDeficient_six⟩

/-- Non-tautology witness for `Nat.PrimitiveNonDeficient`. -/
theorem exists_not_primitiveNonDeficient : ∃ n : ℕ, ¬ n.PrimitiveNonDeficient :=
  ⟨1, not_primitiveNonDeficient_one⟩

/-- Every odd primitive non-deficient natural number is at least $945$. -/
theorem PrimitiveNonDeficient.nine_hundred_forty_five_le_of_odd {n : ℕ}
    (hn : n.PrimitiveNonDeficient) (ho : Odd n) : 945 ≤ n :=
  nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex ho hn.two_le_abundancyIndex

/-- $945$ is the least odd primitive non-deficient natural number. -/
theorem isLeast_odd_primitiveNonDeficient :
    IsLeast {n : ℕ | Odd n ∧ n.PrimitiveNonDeficient} 945 :=
  ⟨⟨⟨472, rfl⟩, primitiveNonDeficient_945⟩, fun _ ⟨ho, hp⟩ ↦
    hp.nine_hundred_forty_five_le_of_odd ho⟩

end PrimitiveNonDeficient

section EulerProductAndSurplus

/-- Sum of reciprocals of distinct prime factors: $T(n) = \sum_{p \mid n} 1 / p$. -/
noncomputable def primeRecipSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ)

/-- Definitional unfolding of `Nat.primeRecipSum`. -/
theorem primeRecipSum_def (n : ℕ) :
    n.primeRecipSum = ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := rfl

/-- `primeRecipSum 0 = 0`. -/
@[simp] theorem primeRecipSum_zero : (0 : ℕ).primeRecipSum = 0 := by simp [primeRecipSum]

/-- `primeRecipSum 1 = 0`. -/
@[simp] theorem primeRecipSum_one : (1 : ℕ).primeRecipSum = 0 := by simp [primeRecipSum]

/-- For a prime $p$, $T(p) = 1 / p$. -/
theorem Prime.primeRecipSum {p : ℕ} (hp : p.Prime) : p.primeRecipSum = 1 / (p : ℝ) := by
  simp [Nat.primeRecipSum, hp.primeFactors]

/-- For every nonzero exponent $k$, $T(n^k) = T(n)$. -/
theorem primeRecipSum_pow {n k : ℕ} (hk : k ≠ 0) : (n ^ k).primeRecipSum = n.primeRecipSum := by
  simp [primeRecipSum, primeFactors_pow n hk]

/-- $T(\mathrm{rad}(n)) = T(n)$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem primeRecipSum_radical (n : ℕ) : (radical n).primeRecipSum = n.primeRecipSum := by
  simp [primeRecipSum, Nat.primeFactors_radical]

/-- Additivity of `Nat.primeRecipSum` on coprime natural numbers. -/
theorem Coprime.primeRecipSum_mul {m n : ℕ} (h : m.Coprime n) :
    (m * n).primeRecipSum = m.primeRecipSum + n.primeRecipSum := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hn1 : n = 1 := by simpa using h
    simp [hn1]
  rcases eq_or_ne n 0 with rfl | hn
  · have hm1 : m = 1 := by simpa using h
    simp [hm1]
  rw [primeRecipSum, primeRecipSum, primeRecipSum, Nat.primeFactors_mul hm hn,
    Finset.sum_union ((Nat.disjoint_primeFactors hm hn).mpr h)]

/-- `Nat.primeRecipSum` is nonnegative. -/
theorem primeRecipSum_nonneg (n : ℕ) : 0 ≤ n.primeRecipSum :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Monotonicity of `Nat.primeRecipSum` under divisibility for nonzero $n$. -/
theorem primeRecipSum_le_of_dvd {m n : ℕ} (hd : m ∣ n) (hn : n ≠ 0) :
    m.primeRecipSum ≤ n.primeRecipSum :=
  Finset.sum_le_sum_of_subset_of_nonneg (primeFactors_mono hd hn) fun _ _ _ ↦ by positivity

/-- The abundancy Euler product: $H(n) = \prod_{p \mid n} p / (p - 1)$. -/
noncomputable def abundancyEulerProd (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)

/-- Definitional unfolding of `Nat.abundancyEulerProd`. -/
theorem abundancyEulerProd_def (n : ℕ) :
    n.abundancyEulerProd = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := rfl

/-- `abundancyEulerProd 0 = 1`. -/
@[simp] theorem abundancyEulerProd_zero : (0 : ℕ).abundancyEulerProd = 1 := by
  simp [abundancyEulerProd]

/-- `abundancyEulerProd 1 = 1`. -/
@[simp] theorem abundancyEulerProd_one : (1 : ℕ).abundancyEulerProd = 1 := by
  simp [abundancyEulerProd]

/-- For a prime $p$, $H(p) = p / (p - 1)$. -/
theorem Prime.abundancyEulerProd {p : ℕ} (hp : p.Prime) :
    p.abundancyEulerProd = (p : ℝ) / ((p : ℝ) - 1) := by
  simp [Nat.abundancyEulerProd, hp.primeFactors]

/-- For every nonzero exponent $k$, $H(n^k) = H(n)$. -/
theorem abundancyEulerProd_pow {n k : ℕ} (hk : k ≠ 0) :
    (n ^ k).abundancyEulerProd = n.abundancyEulerProd := by
  simp [abundancyEulerProd, primeFactors_pow n hk]

/-- $H(\mathrm{rad}(n)) = H(n)$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem abundancyEulerProd_radical (n : ℕ) :
    (radical n).abundancyEulerProd = n.abundancyEulerProd := by
  simp [abundancyEulerProd, Nat.primeFactors_radical]

/-- Multiplicativity of `Nat.abundancyEulerProd` on coprime natural numbers. -/
theorem Coprime.abundancyEulerProd_mul {m n : ℕ} (h : m.Coprime n) :
    (m * n).abundancyEulerProd = m.abundancyEulerProd * n.abundancyEulerProd := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hn1 : n = 1 := by simpa using h
    simp [hn1]
  rcases eq_or_ne n 0 with rfl | hn
  · have hm1 : m = 1 := by simpa using h
    simp [hm1]
  rw [abundancyEulerProd, abundancyEulerProd, abundancyEulerProd, Nat.primeFactors_mul hm hn,
    Finset.prod_union ((Nat.disjoint_primeFactors hm hn).mpr h)]

/-- For every $n \in \mathbb{N}$, $1 \le H(n)$. -/
theorem one_le_abundancyEulerProd (n : ℕ) : 1 ≤ n.abundancyEulerProd :=
  Finset.one_le_prod₀ fun _ hp ↦ (one_lt_prime_div_pred (prime_of_mem_primeFactors hp)).le

/-- For every $n \in \mathbb{N}$, $0 < H(n)$. -/
theorem abundancyEulerProd_pos (n : ℕ) : 0 < n.abundancyEulerProd :=
  lt_of_lt_of_le zero_lt_one (one_le_abundancyEulerProd n)

/-- $1 < H(n)$ if and only if $2 \le n$. -/
theorem one_lt_abundancyEulerProd_iff {n : ℕ} : 1 < n.abundancyEulerProd ↔ 2 ≤ n := by
  constructor
  · intro h; by_contra! hlt; interval_cases n <;> simp at h
  · intro hn
    have hne : n.primeFactors.Nonempty :=
      ⟨n.minFac, mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, by omega⟩⟩
    rw [abundancyEulerProd]
    simpa only [Finset.prod_const_one] using
      Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ zero_lt_one)
        (fun _ hp ↦ one_lt_prime_div_pred (prime_of_mem_primeFactors hp)) hne

/-- Monotonicity of `Nat.abundancyEulerProd` under divisibility for nonzero $n$. -/
theorem abundancyEulerProd_le_of_dvd {m n : ℕ} (hd : m ∣ n) (hn : n ≠ 0) :
    m.abundancyEulerProd ≤ n.abundancyEulerProd :=
  Finset.prod_le_prod_of_subset_of_one_le₀ (primeFactors_mono hd hn)
    (fun _ hp ↦ zero_le_one.trans (one_lt_prime_div_pred (prime_of_mem_primeFactors hp)).le)
    (fun _ hp _ ↦ (one_lt_prime_div_pred (prime_of_mem_primeFactors hp)).le)

/-- Euler-product defect identity for nonzero $n$:
$(I(n) : \mathbb{R}) = H(n) \cdot \prod_{p \mid n} \bigl(1 - p^{-(v_p(n) + 1)}\bigr)$. -/
theorem cast_abundancyIndex_eq_abundancyEulerProd_mul {n : ℕ} (hn : n ≠ 0) :
    (n.abundancyIndex : ℝ) =
      n.abundancyEulerProd *
        ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ (n.factorization p + 1)) := by
  rw [abundancyIndex_eq_prod_primeFactors hn, abundancyEulerProd]; push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp ↦
    (prime_of_mem_primeFactors hp).cast_abundancyIndex_pow_eq_mul_one_sub _

private lemma defect_factor_bounds {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < 1 - 1 / (p : ℝ) ^ (n.factorization p + 1) ∧
      1 - 1 / (p : ℝ) ^ (n.factorization p + 1) < 1 := by
  have hpr : p.Prime := prime_of_mem_primeFactors hp
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hpr.two_le
  have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (n.factorization p + 1) := by
    calc (2 : ℝ) ≤ (p : ℝ) := hp_r
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (n.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hdiv_pos : (0 : ℝ) < 1 / (p : ℝ) ^ (n.factorization p + 1) := by positivity
  have hdiv_lt : 1 / (p : ℝ) ^ (n.factorization p + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨by linarith, by linarith⟩

/-- For every $n \in \mathbb{N}$, $(I(n) : \mathbb{R}) \le H(n)$. -/
theorem abundancyIndex_le_abundancyEulerProd (n : ℕ) :
    (n.abundancyIndex : ℝ) ≤ n.abundancyEulerProd := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [cast_abundancyIndex_eq_abundancyEulerProd_mul hn]
    have hle : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ (n.factorization p + 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ hp ↦ (defect_factor_bounds hp).1.le)
        (fun _ hp ↦ (defect_factor_bounds hp).2.le)
    exact mul_le_of_le_one_right (abundancyEulerProd_pos n).le hle

/-- For every $n \ge 2$, the strict inequality $(I(n) : \mathbb{R}) < H(n)$ holds. -/
theorem abundancyIndex_lt_abundancyEulerProd_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (n.abundancyIndex : ℝ) < n.abundancyEulerProd := by
  have hn0 : n ≠ 0 := by omega
  rw [cast_abundancyIndex_eq_abundancyEulerProd_mul hn0]
  have hne : n.primeFactors.Nonempty :=
    ⟨n.minFac, mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, hn0⟩⟩
  have hlt1 : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ (n.factorization p + 1)) < 1 := by
    simpa only [Finset.prod_const_one] using
      Finset.prod_lt_prod_of_nonempty₀ (fun _ hp ↦ (defect_factor_bounds hp).1)
        (fun _ hp ↦ (defect_factor_bounds hp).2) hne
  exact (mul_lt_iff_lt_one_right (abundancyEulerProd_pos n)).mpr hlt1

/-- $(I(n) : \mathbb{R}) = H(n)$ holds if and only if $n = 1$. -/
theorem abundancyIndex_eq_abundancyEulerProd_iff {n : ℕ} :
    (n.abundancyIndex : ℝ) = n.abundancyEulerProd ↔ n = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at heq
  · exact (abundancyIndex_lt_abundancyEulerProd_of_two_le (by omega)).ne heq

/-- Any natural number with $2 \le I(n)$ satisfies the strict bound $2 < H(n)$. -/
theorem two_lt_abundancyEulerProd_of_two_le_abundancyIndex {n : ℕ}
    (h : 2 ≤ n.abundancyIndex) : 2 < n.abundancyEulerProd :=
  (show (2 : ℝ) ≤ (n.abundancyIndex : ℝ) by exact_mod_cast h).trans_lt
    (abundancyIndex_lt_abundancyEulerProd_of_two_le (two_le_of_two_le_abundancyIndex h))

/-- Asymptotic characterization of the Euler product: for $1 \le n$,
$\lim_{k \to \infty} I(n^k) = H(n)$. -/
theorem tendsto_abundancyIndex_pow {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ ↦ ((n ^ k).abundancyIndex : ℝ)) atTop (𝓝 n.abundancyEulerProd) := by
  have hn0 : n ≠ 0 := by omega
  have hev : (fun k : ℕ ↦ ((n ^ k).abundancyIndex : ℝ)) =ᶠ[atTop]
      (fun k : ℕ ↦ n.abundancyEulerProd *
        ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ (k * n.factorization p + 1))) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : k ≠ 0 := by omega
    rw [cast_abundancyIndex_eq_abundancyEulerProd_mul (pow_ne_zero k hn0),
      abundancyEulerProd_pow hk0, primeFactors_pow n hk0]
    congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [factorization_pow, smul_apply, smul_eq_mul]
  rw [tendsto_congr' hev]
  have hfactor : ∀ p ∈ n.primeFactors,
      Tendsto (fun k : ℕ ↦ 1 - 1 / (p : ℝ) ^ (k * n.factorization p + 1)) atTop (𝓝 1) := by
    intro p hp
    have hpr : p.Prime := prime_of_mem_primeFactors hp
    have ha_pos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hp))
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hpr.two_le
    have hpow_ge : (2 : ℝ) ≤ (p : ℝ) ^ n.factorization p := by
      calc (2 : ℝ) ≤ (p : ℝ) := hp_r
        _ = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ n.factorization p := pow_le_pow_right₀ (by linarith) ha_pos
    have hr1 : 1 / (p : ℝ) ^ n.factorization p < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hlim0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr1
    have hrew : (fun k : ℕ ↦ 1 - 1 / (p : ℝ) ^ (k * n.factorization p + 1)) =
        (fun k : ℕ ↦ 1 - (1 / (p : ℝ)) * (1 / (p : ℝ) ^ n.factorization p) ^ k) := by
      ext k; rw [pow_succ, mul_comm k (n.factorization p), pow_mul, one_div_pow]; ring
    rw [hrew]
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim0) :
      Tendsto (fun k : ℕ ↦ 1 - (1 / (p : ℝ)) * (1 / (p : ℝ) ^ n.factorization p) ^ k)
        atTop (𝓝 (1 - (1 / (p : ℝ)) * 0)))
  have hprod : Tendsto (fun k : ℕ ↦
      ∏ p ∈ n.primeFactors,
        (1 - 1 / (p : ℝ) ^ (k * n.factorization p + 1))) atTop (𝓝 1) := by
    simpa only [Finset.prod_const_one] using tendsto_finsetProd n.primeFactors hfactor
  simpa using tendsto_const_nhds.mul hprod

/-- The abundancy surplus $S(n) = H(n) - 2$. -/
noncomputable def abundancySurplus (n : ℕ) : ℝ := n.abundancyEulerProd - 2

/-- Definitional unfolding of `Nat.abundancySurplus`. -/
theorem abundancySurplus_def (n : ℕ) : n.abundancySurplus = n.abundancyEulerProd - 2 := rfl

/-- `abundancySurplus 0 = -1`. -/
@[simp] theorem abundancySurplus_zero : (0 : ℕ).abundancySurplus = -1 := by
  rw [abundancySurplus, abundancyEulerProd_zero]; norm_num

/-- `abundancySurplus 1 = -1`. -/
@[simp] theorem abundancySurplus_one : (1 : ℕ).abundancySurplus = -1 := by
  rw [abundancySurplus, abundancyEulerProd_one]; norm_num

/-- Identity $2 + S(n) = H(n)$. -/
theorem two_add_abundancySurplus (n : ℕ) : 2 + n.abundancySurplus = n.abundancyEulerProd := by
  rw [abundancySurplus]; ring

/-- Any natural number with $2 \le I(n)$ has strictly positive surplus $0 < S(n)$. -/
theorem abundancySurplus_pos_of_two_le_abundancyIndex {n : ℕ} (h : 2 ≤ n.abundancyIndex) :
    0 < n.abundancySurplus := by
  rw [abundancySurplus, sub_pos]; exact two_lt_abundancyEulerProd_of_two_le_abundancyIndex h

/-- Every primitive non-deficient natural number has strictly positive abundancy surplus. -/
theorem PrimitiveNonDeficient.abundancySurplus_pos {n : ℕ} (hn : n.PrimitiveNonDeficient) :
    0 < n.abundancySurplus :=
  abundancySurplus_pos_of_two_le_abundancyIndex hn.two_le_abundancyIndex

end EulerProductAndSurplus

section GeneralizedPuchta

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    have hsq : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma puchta_algebraic_bound {k p M : ℝ} (hk : 2 ≤ k) (hp : 2 ≤ p) (hpk : p ≤ k)
    (hM : k * (k + 1) ≤ M) :
    (1 + (p - 1) / (M - p)) * (1 + k / (M - k)) ≤ 1 + (k + 2 + p) / M := by
  have hM_pos : 0 < M := by nlinarith
  have hMk_pos : 0 < M - k := by nlinarith
  have hMp_pos : 0 < M - p := by nlinarith
  have h1 : (p - 1) / (M - p) ≤ p / M := by rw [div_le_div_iff₀ hMp_pos hM_pos]; nlinarith
  have h2 : k / (M - k) ≤ (k + 1) / M := by rw [div_le_div_iff₀ hMk_pos hM_pos]; nlinarith
  have h3 : p * (k + 1) / M ^ 2 ≤ 1 / M := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) hM_pos]
    have : p * (k + 1) ≤ k * (k + 1) := by nlinarith
    nlinarith
  have hpos_r : 0 ≤ 1 + k / (M - k) := by positivity
  calc (1 + (p - 1) / (M - p)) * (1 + k / (M - k))
      ≤ (1 + p / M) * (1 + (k + 1) / M) :=
        mul_le_mul (by linarith) (by linarith) hpos_r (by positivity)
    _ = 1 + (k + 1 + p) / M + p * (k + 1) / M ^ 2 := by ring
    _ ≤ 1 + (k + 1 + p) / M + 1 / M := by linarith
    _ = 1 + (k + 2 + p) / M := by ring

private lemma prime_pow_abundancy_ratio {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((p ^ a).abundancyIndex : ℝ) / ((p ^ (a - 1)).abundancyIndex : ℝ) =
      1 + ((p : ℝ) - 1) / ((p : ℝ) ^ (a + 1) - p) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hpow_gt1 : (1 : ℝ) < (p : ℝ) ^ a := one_lt_pow₀ (by linarith) (by omega)
  have h1_sub : 1 - 1 / (p : ℝ) ^ a ≠ 0 := by
    have : 1 / (p : ℝ) ^ a < 1 := by rw [div_lt_one (by positivity)]; exact hpow_gt1
    linarith
  have hpow_gt_p : (p : ℝ) < (p : ℝ) ^ (a + 1) := by
    have : (p : ℝ) ^ 1 < (p : ℝ) ^ (a + 1) := pow_lt_pow_right₀ (by linarith) (by omega)
    simpa using this
  have hden : (p : ℝ) ^ (a + 1) - (p : ℝ) ≠ 0 := by linarith
  rw [hp.cast_abundancyIndex_pow_eq_mul_one_sub a,
    hp.cast_abundancyIndex_pow_eq_mul_one_sub (a - 1), show a - 1 + 1 = a by omega]
  field_simp [hp_sub, hp_ne, h1_sub, hden]; rw [pow_succ]; ring

/-- **Generalized Puchta Lemma**: if $n$ is primitive non-deficient and
$\alpha > 0$ satisfies $\alpha \le S(n) = H(n) - 2$, then some prime factor $p \mid n$ satisfies
$$p^{v_p(n) + 1} < \max\!\left(\frac{2 (\omega(n) + 2 + n.\mathrm{minFac})}{\alpha},\,
\omega(n)(\omega(n) + 1)\right).$$
This holds for every $\alpha > 0$ (no $\alpha < 1$ restriction is needed). -/
theorem PrimitiveNonDeficient.exists_prime_pow_factorization_succ_lt {n : ℕ}
    (hn : n.PrimitiveNonDeficient) {α : ℝ} (hα : 0 < α) (hS : α ≤ n.abundancySurplus) :
    ∃ p ∈ n.primeFactors,
      ((p ^ (n.factorization p + 1) : ℕ) : ℝ) <
        max (2 * ((n.primeFactors.card : ℝ) + 2 + n.minFac) / α)
          ((n.primeFactors.card : ℝ) * (n.primeFactors.card + 1)) := by
  set k := n.primeFactors.card; set p₁ := n.minFac
  set M : ℝ := max (2 * ((k : ℝ) + 2 + p₁) / α) ((k : ℝ) * (k + 1))
  by_contra! hge
  have hn2 : 2 ≤ n := hn.two_le; have hn0 : n ≠ 0 := hn.ne_zero
  have hp₁_pr : p₁.Prime := minFac_prime (by omega)
  have hp₁_mem : p₁ ∈ n.primeFactors := mem_primeFactors.mpr ⟨hp₁_pr, minFac_dvd n, hn0⟩
  have hp₁_r : (2 : ℝ) ≤ (p₁ : ℝ) := Nat.ofNat_le_cast.mpr hp₁_pr.two_le
  have hp₁_sub_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := by linarith
  have hp₁_le_k : (p₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr
    (minFac_le_card_primeFactors_of_two_le_abundancyIndex hn.two_le_abundancyIndex)
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hn.two_le_card_primeFactors
  have hM_kk1 : (k : ℝ) * (k + 1) ≤ M := le_max_right _ _
  have hM_alpha : 2 * ((k : ℝ) + 2 + p₁) / α ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by nlinarith
  have hMk_pos : 0 < M - k := by nlinarith
  have hMp₁_pos : 0 < M - p₁ := by nlinarith
  -- Step 1: Upper bound (I(n) : ℝ) using deficiency of n / p₁.
  set a₁ := n.factorization p₁
  have ha₁_pos : 1 ≤ a₁ :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hp₁_mem))
  have hdiv_lt2 : ((n / p₁).abundancyIndex : ℝ) < 2 := by
    exact_mod_cast (deficient_iff_abundancyIndex_lt_two
      (Nat.div_pos (Nat.le_of_dvd hn.pos (minFac_dvd n)) hp₁_pr.pos)).mp
      ((primitiveNonDeficient_iff_div_primeFactors.mp hn).2 p₁ hp₁_mem)
  have hratio_eq :
      ((p₁ ^ (a₁ - 1)).abundancyIndex : ℝ) * (n.abundancyIndex : ℝ) =
        ((p₁ ^ a₁).abundancyIndex : ℝ) * ((n / p₁).abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_mul_div_prime hp₁_mem
  have hpa_pos : (0 : ℝ) < ((p₁ ^ (a₁ - 1)).abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (pow_pos hp₁_pr.pos (a₁ - 1))
  have hp₁_pow_ge : M ≤ (p₁ : ℝ) ^ (a₁ + 1) := by
    simpa [Nat.cast_pow] using hge p₁ hp₁_mem
  have hIn_lt : (n.abundancyIndex : ℝ) < 2 * (1 + ((p₁ : ℝ) - 1) / (M - p₁)) := by
    have hIn_eq : (n.abundancyIndex : ℝ) =
        (((p₁ ^ a₁).abundancyIndex : ℝ) / ((p₁ ^ (a₁ - 1)).abundancyIndex : ℝ)) *
          ((n / p₁).abundancyIndex : ℝ) := by field_simp [hpa_pos.ne']; linarith
    have hden_pos : (0 : ℝ) < (p₁ : ℝ) ^ (a₁ + 1) - p₁ := by linarith
    have hfrac_pos : (0 : ℝ) < 1 + ((p₁ : ℝ) - 1) / ((p₁ : ℝ) ^ (a₁ + 1) - p₁) := by
      positivity
    calc (n.abundancyIndex : ℝ)
        = (1 + ((p₁ : ℝ) - 1) / ((p₁ : ℝ) ^ (a₁ + 1) - p₁)) *
            ((n / p₁).abundancyIndex : ℝ) := by
            rw [hIn_eq, prime_pow_abundancy_ratio hp₁_pr ha₁_pos]
      _ < (1 + ((p₁ : ℝ) - 1) / ((p₁ : ℝ) ^ (a₁ + 1) - p₁)) * 2 :=
          mul_lt_mul_of_pos_left hdiv_lt2 hfrac_pos
      _ = 2 * (1 + ((p₁ : ℝ) - 1) / ((p₁ : ℝ) ^ (a₁ + 1) - p₁)) := mul_comm _ _
      _ ≤ 2 * (1 + ((p₁ : ℝ) - 1) / (M - p₁)) := by gcongr
  -- Step 2: Lower bound on the Euler-product defect via Bernoulli's inequality.
  have h1M_le : 1 / M ≤ 1 := by rw [div_le_one hM_pos]; nlinarith
  have hprod_ge : (1 - 1 / M) ^ k ≤
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ (n.factorization p + 1)) := by
    rw [show (1 - 1 / M) ^ k = ∏ _p ∈ n.primeFactors, (1 - 1 / M) by rw [Finset.prod_const]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun p hp ↦ ?_
    have hMp : M ≤ (p : ℝ) ^ (n.factorization p + 1) := by simpa [Nat.cast_pow] using hge p hp
    have := one_div_le_one_div_of_le hM_pos hMp; linarith
  have hbern : 1 - (k : ℝ) / M ≤ (1 - 1 / M) ^ k := by
    have hb := one_sub_mul_le_one_sub_pow h1M_le k; rwa [mul_one_div] at hb
  have h1kM_pos : 0 < 1 - (k : ℝ) / M := by rw [sub_pos, div_lt_one hM_pos]; nlinarith
  have hHn_mul : n.abundancyEulerProd * (1 - (k : ℝ) / M) ≤ (n.abundancyIndex : ℝ) := by
    rw [cast_abundancyIndex_eq_abundancyEulerProd_mul hn0]
    exact mul_le_mul_of_nonneg_left (hbern.trans hprod_ge) (abundancyEulerProd_pos n).le
  -- Step 3: Combine via `puchta_algebraic_bound`.
  have hinv : (1 - (k : ℝ) / M)⁻¹ = 1 + (k : ℝ) / (M - k) := by
    field_simp [hM_pos.ne', hMk_pos.ne']; ring
  have hHn_lt : n.abundancyEulerProd <
      2 * (1 + ((p₁ : ℝ) - 1) / (M - p₁)) * (1 + (k : ℝ) / (M - k)) := by
    calc n.abundancyEulerProd
        = (n.abundancyEulerProd * (1 - (k : ℝ) / M)) * (1 - (k : ℝ) / M)⁻¹ := by
            field_simp [h1kM_pos.ne']
      _ < (2 * (1 + ((p₁ : ℝ) - 1) / (M - p₁))) * (1 - (k : ℝ) / M)⁻¹ :=
          mul_lt_mul_of_pos_right (hHn_mul.trans_lt hIn_lt) (inv_pos.mpr h1kM_pos)
      _ = 2 * (1 + ((p₁ : ℝ) - 1) / (M - p₁)) * (1 + (k : ℝ) / (M - k)) := by rw [hinv]
  have hbound := puchta_algebraic_bound hk_r hp₁_r hp₁_le_k hM_kk1
  have halpha_le : 2 * ((k : ℝ) + 2 + p₁) / M ≤ α := by
    rw [div_le_iff₀ hM_pos]; have := (div_le_iff₀ hα).mp hM_alpha; linarith
  have : n.abundancyEulerProd < 2 + α := by
    calc n.abundancyEulerProd
        < 2 * ((1 + ((p₁ : ℝ) - 1) / (M - p₁)) * (1 + (k : ℝ) / (M - k))) := by linarith
      _ ≤ 2 * (1 + ((k : ℝ) + 2 + p₁) / M) := by linarith
      _ = 2 + 2 * ((k : ℝ) + 2 + p₁) / M := by ring
      _ ≤ 2 + α := by linarith
  rw [abundancySurplus] at hS; linarith

end GeneralizedPuchta

section GreatestPrimeFactors

/-- The greatest prime factor of $n$, returning $0$ when $n \le 1$ (empty `primeFactors`). -/
def greatestPrimeFactor (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

/-- Definitional unfolding of `Nat.greatestPrimeFactor`. -/
theorem greatestPrimeFactor_def (n : ℕ) :
    n.greatestPrimeFactor =
      if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0 := rfl

/-- `greatestPrimeFactor 0 = 0`. -/
@[simp] theorem greatestPrimeFactor_zero : (0 : ℕ).greatestPrimeFactor = 0 := by
  simp [greatestPrimeFactor]

/-- `greatestPrimeFactor 1 = 0`. -/
@[simp] theorem greatestPrimeFactor_one : (1 : ℕ).greatestPrimeFactor = 0 := by
  simp [greatestPrimeFactor]

/-- For a prime $p$, its greatest prime factor is $p$ itself. -/
theorem Prime.greatestPrimeFactor {p : ℕ} (hp : p.Prime) : p.greatestPrimeFactor = p := by
  simp [Nat.greatestPrimeFactor, hp.primeFactors]

/-- For every nonzero exponent $k$, `(n ^ k).greatestPrimeFactor = n.greatestPrimeFactor`. -/
theorem greatestPrimeFactor_pow {n k : ℕ} (hk : k ≠ 0) :
    (n ^ k).greatestPrimeFactor = n.greatestPrimeFactor := by
  simp [greatestPrimeFactor, primeFactors_pow n hk]

/-- `(radical n).greatestPrimeFactor = n.greatestPrimeFactor`. -/
@[simp]
theorem greatestPrimeFactor_radical (n : ℕ) :
    (radical n).greatestPrimeFactor = n.greatestPrimeFactor := by
  simp [greatestPrimeFactor, Nat.primeFactors_radical]

/-- For $n \ge 2$, `n.greatestPrimeFactor` belongs to `n.primeFactors`. -/
theorem greatestPrimeFactor_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    n.greatestPrimeFactor ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty :=
    ⟨n.minFac, mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, by omega⟩⟩
  rw [greatestPrimeFactor, dite_eq_left hne]
  exact Finset.max'_mem _ hne

/-- For $n \ge 2$, `n.greatestPrimeFactor` is prime. -/
theorem greatestPrimeFactor_prime {n : ℕ} (hn : 2 ≤ n) : n.greatestPrimeFactor.Prime :=
  prime_of_mem_primeFactors (greatestPrimeFactor_mem_primeFactors hn)

/-- For $n \ge 2$, `n.greatestPrimeFactor` divides $n$. -/
theorem greatestPrimeFactor_dvd {n : ℕ} (hn : 2 ≤ n) : n.greatestPrimeFactor ∣ n :=
  dvd_of_mem_primeFactors (greatestPrimeFactor_mem_primeFactors hn)

/-- Every $p \in n.\mathrm{primeFactors}$ satisfies $p \le n.\mathrm{greatestPrimeFactor}$. -/
theorem le_greatestPrimeFactor_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p ≤ n.greatestPrimeFactor := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  rw [greatestPrimeFactor, dite_eq_left hne]
  exact Finset.le_max' _ p hp

/-- Characterization of `Nat.greatestPrimeFactor` as the maximum of `n.primeFactors`. -/
theorem greatestPrimeFactor_eq_iff {n p : ℕ} (hn : 2 ≤ n) :
    n.greatestPrimeFactor = p ↔ p ∈ n.primeFactors ∧ ∀ q ∈ n.primeFactors, q ≤ p :=
  ⟨fun h ↦ h ▸ ⟨greatestPrimeFactor_mem_primeFactors hn, fun _ hq ↦
      le_greatestPrimeFactor_of_mem_primeFactors hq⟩,
    fun ⟨hp, hmax⟩ ↦ le_antisymm (hmax _ (greatestPrimeFactor_mem_primeFactors hn))
      (le_greatestPrimeFactor_of_mem_primeFactors hp)⟩

/-- The second greatest prime factor of $n$, returning $0$ when $\omega(n) < 2$. -/
def secondGreatestPrimeFactor (n : ℕ) : ℕ :=
  if h : (n.primeFactors.erase n.greatestPrimeFactor).Nonempty then
    (n.primeFactors.erase n.greatestPrimeFactor).max' h
  else 0

/-- Definitional unfolding of `Nat.secondGreatestPrimeFactor`. -/
theorem secondGreatestPrimeFactor_def (n : ℕ) :
    n.secondGreatestPrimeFactor =
      if h : (n.primeFactors.erase n.greatestPrimeFactor).Nonempty then
        (n.primeFactors.erase n.greatestPrimeFactor).max' h
      else 0 := rfl

/-- `secondGreatestPrimeFactor 0 = 0`. -/
@[simp] theorem secondGreatestPrimeFactor_zero : (0 : ℕ).secondGreatestPrimeFactor = 0 := by
  simp [secondGreatestPrimeFactor]

/-- `secondGreatestPrimeFactor 1 = 0`. -/
@[simp] theorem secondGreatestPrimeFactor_one : (1 : ℕ).secondGreatestPrimeFactor = 0 := by
  simp [secondGreatestPrimeFactor]

/-- A prime has only one prime factor, so its second greatest prime factor is $0$. -/
theorem Prime.secondGreatestPrimeFactor {p : ℕ} (hp : p.Prime) :
    p.secondGreatestPrimeFactor = 0 := by
  simp [Nat.secondGreatestPrimeFactor, hp.primeFactors, hp.greatestPrimeFactor]

/-- For every nonzero exponent $k$,
`(n ^ k).secondGreatestPrimeFactor = n.secondGreatestPrimeFactor`. -/
theorem secondGreatestPrimeFactor_pow {n k : ℕ} (hk : k ≠ 0) :
    (n ^ k).secondGreatestPrimeFactor = n.secondGreatestPrimeFactor := by
  simp [secondGreatestPrimeFactor, primeFactors_pow n hk, greatestPrimeFactor_pow hk]

/-- `(radical n).secondGreatestPrimeFactor = n.secondGreatestPrimeFactor`. -/
@[simp]
theorem secondGreatestPrimeFactor_radical (n : ℕ) :
    (radical n).secondGreatestPrimeFactor = n.secondGreatestPrimeFactor := by
  simp [secondGreatestPrimeFactor, Nat.primeFactors_radical]

private lemma erase_greatestPrimeFactor_nonempty {n : ℕ} (h : 2 ≤ n.primeFactors.card) :
    (n.primeFactors.erase n.greatestPrimeFactor).Nonempty := by
  have hn2 : 2 ≤ n := by by_contra! hlt; interval_cases n <;> simp at h
  have := Finset.card_erase_of_mem (greatestPrimeFactor_mem_primeFactors hn2)
  exact Finset.card_pos.mp (by omega)

/-- When $\omega(n) \ge 2$, `n.secondGreatestPrimeFactor` belongs to `n.primeFactors`. -/
theorem secondGreatestPrimeFactor_mem_primeFactors {n : ℕ} (h : 2 ≤ n.primeFactors.card) :
    n.secondGreatestPrimeFactor ∈ n.primeFactors := by
  have hne := erase_greatestPrimeFactor_nonempty h
  rw [secondGreatestPrimeFactor, dite_eq_left hne]
  exact Finset.mem_of_mem_erase (Finset.max'_mem _ hne)

/-- When $\omega(n) \ge 2$, `n.secondGreatestPrimeFactor` is prime. -/
theorem secondGreatestPrimeFactor_prime {n : ℕ} (h : 2 ≤ n.primeFactors.card) :
    n.secondGreatestPrimeFactor.Prime :=
  prime_of_mem_primeFactors (secondGreatestPrimeFactor_mem_primeFactors h)

/-- When $\omega(n) \ge 2$, `n.secondGreatestPrimeFactor` divides $n$. -/
theorem secondGreatestPrimeFactor_dvd {n : ℕ} (h : 2 ≤ n.primeFactors.card) :
    n.secondGreatestPrimeFactor ∣ n :=
  dvd_of_mem_primeFactors (secondGreatestPrimeFactor_mem_primeFactors h)

/-- When $\omega(n) \ge 2$, `n.secondGreatestPrimeFactor < n.greatestPrimeFactor`. -/
theorem secondGreatestPrimeFactor_lt_greatestPrimeFactor {n : ℕ} (h : 2 ≤ n.primeFactors.card) :
    n.secondGreatestPrimeFactor < n.greatestPrimeFactor := by
  have hne := erase_greatestPrimeFactor_nonempty h
  have hmem_er : n.secondGreatestPrimeFactor ∈ n.primeFactors.erase n.greatestPrimeFactor := by
    rw [secondGreatestPrimeFactor, dite_eq_left hne]; exact Finset.max'_mem _ hne
  exact lt_of_le_of_ne
    (le_greatestPrimeFactor_of_mem_primeFactors (Finset.mem_of_mem_erase hmem_er))
    (Finset.ne_of_mem_erase hmem_er)

/-- Every prime factor strictly smaller than `n.greatestPrimeFactor` is at most
`n.secondGreatestPrimeFactor`. -/
theorem le_secondGreatestPrimeFactor_of_mem_primeFactors_of_lt {n p : ℕ}
    (hp : p ∈ n.primeFactors) (hlt : p < n.greatestPrimeFactor) :
    p ≤ n.secondGreatestPrimeFactor := by
  have hmem_er : p ∈ n.primeFactors.erase n.greatestPrimeFactor :=
    Finset.mem_erase.mpr ⟨hlt.ne, hp⟩
  have hne : (n.primeFactors.erase n.greatestPrimeFactor).Nonempty := ⟨p, hmem_er⟩
  rw [secondGreatestPrimeFactor, dite_eq_left hne]
  exact Finset.le_max' _ p hmem_er

private lemma exists_orderEmbOfFin_eq {n k p : ℕ} (hk : n.primeFactors.card = k)
    (hp : p ∈ n.primeFactors) : ∃ j : Fin k, n.primeFactors.orderEmbOfFin hk j = p := by
  have : p ∈ Set.range (n.primeFactors.orderEmbOfFin hk) := by
    rw [Finset.range_orderEmbOfFin]; exact hp
  exact this

/-- The index-$0$ element of `n.primeFactors.orderEmbOfFin` equals `n.minFac`. -/
theorem orderEmbOfFin_primeFactors_zero {n k : ℕ} (hk : n.primeFactors.card = k) (h0 : 0 < k) :
    n.primeFactors.orderEmbOfFin hk ⟨0, h0⟩ = n.minFac := by
  have hn2 : 2 ≤ n := by by_contra! hlt; interval_cases n <;> simp at hk <;> omega
  have hmem0 := Finset.orderEmbOfFin_mem n.primeFactors hk ⟨0, h0⟩
  have hle1 : n.minFac ≤ n.primeFactors.orderEmbOfFin hk ⟨0, h0⟩ :=
    minFac_le_of_dvd (prime_of_mem_primeFactors hmem0).two_le (dvd_of_mem_primeFactors hmem0)
  obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq hk
    (mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, by omega⟩)
  exact le_antisymm (hj ▸ (n.primeFactors.orderEmbOfFin hk).monotone (Nat.zero_le j.val)) hle1

/-- The last element (`i.1 + 1 = k`) of `n.primeFactors.orderEmbOfFin` equals
`n.greatestPrimeFactor`. -/
theorem orderEmbOfFin_primeFactors_of_add_one_eq {n k : ℕ} (hk : n.primeFactors.card = k)
    (i : Fin k) (hi : i.val + 1 = k) :
    n.primeFactors.orderEmbOfFin hk i = n.greatestPrimeFactor := by
  have hn2 : 2 ≤ n := by by_contra! hlt; interval_cases n <;> simp at hk <;> omega
  have hle1 := le_greatestPrimeFactor_of_mem_primeFactors
    (Finset.orderEmbOfFin_mem n.primeFactors hk i)
  obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq hk (greatestPrimeFactor_mem_primeFactors hn2)
  exact le_antisymm hle1
    (hj ▸ (n.primeFactors.orderEmbOfFin hk).monotone (show j.val ≤ i.val by omega))

/-- The second-to-last element (`i.1 + 2 = k`) of `n.primeFactors.orderEmbOfFin` equals
`n.secondGreatestPrimeFactor`. -/
theorem orderEmbOfFin_primeFactors_of_add_two_eq {n k : ℕ} (hk : n.primeFactors.card = k)
    (i : Fin k) (hi : i.val + 2 = k) :
    n.primeFactors.orderEmbOfFin hk i = n.secondGreatestPrimeFactor := by
  have hcard2 : 2 ≤ n.primeFactors.card := by omega
  let i_last : Fin k := ⟨i.val + 1, by omega⟩
  have hlast_eq : n.primeFactors.orderEmbOfFin hk i_last = n.greatestPrimeFactor :=
    orderEmbOfFin_primeFactors_of_add_one_eq hk i_last (by simp [i_last]; omega)
  have hlt_last : n.primeFactors.orderEmbOfFin hk i < n.greatestPrimeFactor :=
    hlast_eq ▸ (n.primeFactors.orderEmbOfFin hk).strictMono
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
  have hle1 := le_secondGreatestPrimeFactor_of_mem_primeFactors_of_lt
    (Finset.orderEmbOfFin_mem n.primeFactors hk i) hlt_last
  obtain ⟨j, hj⟩ :=
    exists_orderEmbOfFin_eq hk (secondGreatestPrimeFactor_mem_primeFactors hcard2)
  have hj_lt : j < i_last := by
    by_contra! hge
    have h1 := (n.primeFactors.orderEmbOfFin hk).monotone hge
    rw [hlast_eq, hj] at h1
    exact (secondGreatestPrimeFactor_lt_greatestPrimeFactor hcard2).not_ge h1
  have hji : j ≤ i := Fin.le_def.mpr (by have : j.val < i.val + 1 := hj_lt; omega)
  exact le_antisymm hle1 (hj ▸ (n.primeFactors.orderEmbOfFin hk).monotone hji)

end GreatestPrimeFactors

end Nat
