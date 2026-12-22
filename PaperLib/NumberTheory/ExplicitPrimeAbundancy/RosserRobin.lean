module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Radical.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Radical.NatInt

/-!
# Rosser–Schoenfeld $n$-th Prime Upper Bound and Robin's Distinct Prime Factor Bound

This module develops unconditional primorial radical lower bounds, sharpness and positive-parameter
witnesses, and the explicit upper-bound interfaces of Rosser–Schoenfeld (1962) on the $n$-th prime
and Robin (1983) on the distinct-prime-divisor counting function $\omega(n)$:
* `Nat.RosserSchoenfeldNthPrimeUpperBound` ($p_{n - 1} \le n(\log n + \log \log n)$ for $n \ge 6$),
  the parameterized distinct-prime-factor predicate `Nat.HasRobinPrimeFactorBound`, and Robin's
  canonical five-decimal bound `Nat.RobinPrimeFactorUpperBound`
  ($\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$ for $n \ge 3$);
* architectural context: proving the sharp threshold $n \ge 6$
  in $p_{n - 1} \le n(\log n + \log \log n)$ and the global maximum of
  $\omega(n)\frac{\log \log n}{\log n}$ at the ninth primorial $N_9 = 223{,}092{,}870$ rests on
  the explicit Backlund–Riemann–von Mangoldt zero-counting formula, certified isolation of tens of
  millions of critical-line zeros of $\zeta(s)$ up to height $T_0 > 3.25 \times 10^7$, explicit
  de la Vallée Poussin and Stechkin zero-free regions with smoothed Perron bounds on $\psi(x)$ and
  $\vartheta(x)$, inversion of explicit $\pi(x)$ lower bounds, and Robin's primorial reduction;
* unconditional primorial and radical lower bounds (`Nat.prod_nth_prime_le_prod_primeFactors`,
  `Nat.prod_nth_prime_le_radical`, `Nat.prod_nth_prime_le_of_pos`, and $30{,}030 \le b$ when
  $6 \le \omega(b)$);
* unconditional boundary sharpness at $n = 5, 6$, primorial witnesses at $n = 30$ and
  $N_9 = 223{,}092{,}870$ refuting $c = \frac{138401}{100000}$, parameter monotonicity, and the
  unconditional positive witness `Nat.hasRobinPrimeFactorBound_four` ($c = 4$);
* conditional eliminators and the combined bound
  $p_{\omega(b) - 1} \le \frac{157681}{100000}\log b$ for every $b \in \mathbb{N}$ with
  $6 \le \omega(b)$.

## Main declarations

- `Nat.RosserSchoenfeldNthPrimeUpperBound`, `Nat.HasRobinPrimeFactorBound`,
  `Nat.RobinPrimeFactorUpperBound`
- `Nat.prod_nth_prime_le_prod_primeFactors`, `Nat.prod_nth_prime_le_radical`,
  `Nat.prod_nth_prime_le_of_pos`, `Nat.thirty_thousand_thirty_le_of_six_le_cardDistinctFactors`
- `Nat.nth_prime_five_eq_thirteen`, `Nat.five_mul_log_add_log_log_lt_nth_prime_four`,
  `Nat.div_lt_cardDistinctFactors_primorial_nine_mul_log_log_div_log`,
  `Nat.not_hasRobinPrimeFactorBound_div`, `Nat.hasRobinPrimeFactorBound_four`
- `Nat.nth_prime_cardDistinctFactors_sub_one_le_of_rosser_robin`,
  `Nat.nth_prime_cardDistinctFactors_sub_one_le_mul_log_of_rosser_robin`
-/

@[expose] public section

open Finset

namespace Nat

section Statements

/-- The Rosser–Schoenfeld explicit $n$-th prime upper bound: for every natural number $n \ge 6$,
the one-indexed $n$-th prime $p_{n - 1}$ satisfies $p_{n - 1} \le n(\log n + \log \log n)$. -/
def RosserSchoenfeldNthPrimeUpperBound : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ n * (Real.log n + Real.log (Real.log n))

/-- Unfolding characterization of `Nat.RosserSchoenfeldNthPrimeUpperBound`. -/
@[grind =]
theorem rosserSchoenfeldNthPrimeUpperBound_iff :
    RosserSchoenfeldNthPrimeUpperBound ↔
      ∀ n : ℕ, 6 ≤ n →
        (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ n * (Real.log n + Real.log (Real.log n)) :=
  Iff.rfl

/-- Zero-indexed equivalence for `Nat.RosserSchoenfeldNthPrimeUpperBound`: the one-indexed bound
for $n \ge 6$ holds if and only if for every $k \ge 5$,
$p_k \le (k + 1)\bigl(\log(k + 1) + \log \log(k + 1)\bigr)$. -/
@[grind =]
theorem rosserSchoenfeldNthPrimeUpperBound_iff_zero_indexed :
    RosserSchoenfeldNthPrimeUpperBound ↔
      ∀ k : ℕ, 5 ≤ k →
        (Nat.nth Nat.Prime k : ℝ) ≤
          (k + 1 : ℝ) * (Real.log (k + 1 : ℝ) + Real.log (Real.log (k + 1 : ℝ))) := by
  rw [rosserSchoenfeldNthPrimeUpperBound_iff]
  constructor
  · intro h k hk
    simpa [Nat.cast_add, Nat.cast_one] using h (k + 1) (by omega)
  · intro h n hn
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
    simpa [hsub] using h (n - 1) (by omega)

/-- Parameterized Robin upper bound on the number of distinct prime factors with constant
$c \in \mathbb{R}$: for every natural number $n \ge 3$,
$\omega(n) \le c \frac{\log n}{\log \log n}$. -/
def HasRobinPrimeFactorBound (c : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ c * Real.log n / Real.log (Real.log n)

/-- Unfolding characterization of `Nat.HasRobinPrimeFactorBound`. -/
@[grind =]
theorem hasRobinPrimeFactorBound_iff {c : ℝ} :
    HasRobinPrimeFactorBound c ↔
      ∀ n : ℕ, 3 ≤ n →
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          c * Real.log n / Real.log (Real.log n) :=
  Iff.rfl

/-- Robin's explicit upper bound on the number of distinct prime factors: for every natural number
$n \ge 3$, $\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$. -/
def RobinPrimeFactorUpperBound : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
      (138402 / 100000 : ℝ) * Real.log n / Real.log (Real.log n)

/-- Unfolding characterization of `Nat.RobinPrimeFactorUpperBound`. -/
@[grind =]
theorem robinPrimeFactorUpperBound_iff :
    RobinPrimeFactorUpperBound ↔
      ∀ n : ℕ, 3 ≤ n →
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          (138402 / 100000 : ℝ) * Real.log n / Real.log (Real.log n) :=
  Iff.rfl

/-- `Nat.RobinPrimeFactorUpperBound` is equivalent to
`Nat.HasRobinPrimeFactorBound (138402 / 100000)`. -/
@[grind =]
theorem robinPrimeFactorUpperBound_iff_hasRobinPrimeFactorBound :
    RobinPrimeFactorUpperBound ↔ HasRobinPrimeFactorBound (138402 / 100000) := Iff.rfl

end Statements

section PrimorialAndSharpness

/-- The zero-indexed fifth prime (sixth prime overall) is $13$. -/
@[simp]
theorem nth_prime_five_eq_thirteen : nth Nat.Prime 5 = 13 := by
  have hp13 : Nat.Prime 13 := by decide
  have hc13 : count Nat.Prime 13 = 5 := by decide
  exact hc13 ▸ nth_count hp13

/-- Unconditional primorial prime-factor product lower bound: for every $b, k \in \mathbb{N}$ with
$k \le \omega(b)$, $\prod_{i = 0}^{k - 1} p_i \le \prod_{p \in b.\mathrm{primeFactors}} p$. -/
theorem prod_nth_prime_le_prod_primeFactors {b k : ℕ}
    (hk : k ≤ ArithmeticFunction.cardDistinctFactors b) :
    ∏ i ∈ range k, Nat.nth Nat.Prime i ≤ ∏ p ∈ b.primeFactors, p := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hk
  set S := b.primeFactors
  let emb := S.orderEmbOfFin rfl
  have hpS : ∀ j, (emb j).Prime := fun j ↦
    Nat.prime_of_mem_primeFactors (S.orderEmbOfFin_mem rfl j)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hemb_ge : ∀ i (hi : i < S.card), Nat.nth Nat.Prime i ≤ emb ⟨i, hi⟩ := by
    intro i hi
    induction i with
    | zero => exact Nat.nth_prime_zero_eq_two.le.trans (hpS ⟨0, hi⟩).two_le
    | succ i ih =>
      have hlt : Nat.nth Nat.Prime i <
          Nat.nth Nat.Prime (Nat.count Nat.Prime (emb ⟨i + 1, hi⟩)) :=
        (ih (Nat.lt_of_succ_lt hi)).trans_lt
          ((emb.strictMono (Nat.lt_succ_self i)).trans_eq
            (Nat.nth_count (hpS ⟨i + 1, hi⟩)).symm)
      exact (hmono.monotone (hmono.lt_iff_lt.mp hlt)).trans_eq
        (Nat.nth_count (hpS ⟨i + 1, hi⟩))
  have hprod_S : ∏ p ∈ S, p = ∏ j : Fin S.card, emb j := by
    have hmap : univ.map emb.toEmbedding = S := by ext; simp [emb]
    conv_lhs => rw [← hmap, prod_map]
    rfl
  have hsub_le : ∏ j : Fin k, emb (Fin.castLE hk j) ≤ ∏ j : Fin S.card, emb j := by
    have hmapk : (univ.map (Fin.castLEEmb hk)).prod (fun i ↦ emb i) =
        ∏ j : Fin k, emb (Fin.castLE hk j) := by rw [prod_map]; rfl
    rw [← hmapk]
    exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun i _ _ ↦ (hpS i).one_le
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ Nat.nth Nat.Prime j) k, hprod_S]
  exact (prod_le_prod fun j _ ↦ hemb_ge j.val (j.isLt.trans_le hk)).trans hsub_le

/-- Unconditional primorial radical lower bound: for every $b, k \in \mathbb{N}$ with
$k \le \omega(b)$, $\prod_{i = 0}^{k - 1} p_i \le \mathrm{rad}(b)$. -/
theorem prod_nth_prime_le_radical {b k : ℕ}
    (hk : k ≤ ArithmeticFunction.cardDistinctFactors b) :
    ∏ i ∈ range k, Nat.nth Nat.Prime i ≤ UniqueFactorizationMonoid.radical b :=
  Nat.radical_eq_prod_primeFactors.symm ▸ prod_nth_prime_le_prod_primeFactors hk

/-- Unconditional primorial lower bound on $b$: for every $b, k \in \mathbb{N}$ with
$1 \le k \le \omega(b)$, $\prod_{i = 0}^{k - 1} p_i \le b$. -/
theorem prod_nth_prime_le_of_pos {b k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ ArithmeticFunction.cardDistinctFactors b) :
    ∏ i ∈ range k, Nat.nth Nat.Prime i ≤ b := by
  have hb1 : 1 < b := ArithmeticFunction.cardDistinctFactors_pos.mp (hk1.trans hk)
  exact (prod_nth_prime_le_radical hk).trans (Nat.radical_le_self_iff.mpr (by omega))

private lemma prod_range_six_nth_prime : ∏ i ∈ range 6, Nat.nth Nat.Prime i = 30030 := by
  norm_num [prod_range_succ]

/-- Unconditional sixth-primorial prime-factor product lower bound: if $6 \le \omega(b)$, then
$30{,}030 \le \prod_{p \in b.\mathrm{primeFactors}} p$. -/
theorem primorial_six_le_prod_primeFactors_of_six_le_cardDistinctFactors {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    30030 ≤ ∏ p ∈ b.primeFactors, p :=
  prod_range_six_nth_prime ▸ prod_nth_prime_le_prod_primeFactors hb

/-- Unconditional sixth-primorial lower bound on $b$: if $6 \le \omega(b)$, then
$30{,}030 \le b$. -/
theorem thirty_thousand_thirty_le_of_six_le_cardDistinctFactors {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    30030 ≤ b :=
  prod_range_six_nth_prime ▸ prod_nth_prime_le_of_pos (by decide) hb

private lemma log_one_add_div_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5 ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤
        2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5 + 2 * x ^ 7 / (1 - x ^ 2) := by
  have hlo := Real.sum_range_le_log_div hx0 hx1 3
  have hhi := Real.log_div_le_sum_range_add hx0 hx1 3
  simp only [sum_range_succ, sum_range_zero] at hlo hhi
  norm_num at hlo hhi
  have hhi2 := mul_le_mul_of_nonneg_left hhi (by norm_num : (0 : ℝ) ≤ 2)
  have hr : 2 * (x ^ 7 / (1 - x ^ 2)) = 2 * x ^ 7 / (1 - x ^ 2) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma log_two_pow_mul_div_bounds {y x : ℝ} (m : ℕ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy : y = (2 : ℝ) ^ m * ((1 + x) / (1 - x))) :
    m * 0.6931471803 + (2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5) ≤ Real.log y ∧
      Real.log y ≤ m * 0.6931471808 +
        (2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5 + 2 * x ^ 7 / (1 - x ^ 2)) := by
  obtain ⟨hlo, hhi⟩ := log_one_add_div_one_sub_bounds hx0 hx1
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv_pos : 0 < (1 + x) / (1 - x) := _root_.div_pos (by linarith) (by linarith)
  have hlog : Real.log y = m * Real.log 2 + Real.log ((1 + x) / (1 - x)) := by
    rw [hy, Real.log_mul h2m_pos.ne' hdiv_pos.ne', Real.log_pow]
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact ⟨by nlinarith [Real.log_two_gt_d9.le], by nlinarith [Real.log_two_lt_d9.le]⟩

private lemma log_two_pow_mul_inv_div_bounds {y x : ℝ} (m : ℕ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy : y = (2 : ℝ) ^ m * ((1 - x) / (1 + x))) :
    m * 0.6931471803 -
        (2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5 + 2 * x ^ 7 / (1 - x ^ 2)) ≤ Real.log y ∧
      Real.log y ≤ m * 0.6931471808 - (2 * x + 2 / 3 * x ^ 3 + 2 / 5 * x ^ 5) := by
  obtain ⟨hlo, hhi⟩ := log_one_add_div_one_sub_bounds hx0 hx1
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1x : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have hlog : Real.log y = m * Real.log 2 - Real.log ((1 + x) / (1 - x)) := by
    rw [hy, Real.log_mul h2m_pos.ne' (_root_.div_pos h1mx h1x).ne', Real.log_pow,
      Real.log_div h1mx.ne' h1x.ne', Real.log_div h1x.ne' h1mx.ne']
    ring
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact ⟨by nlinarith [Real.log_two_gt_d9.le], by nlinarith [Real.log_two_lt_d9.le]⟩

private lemma one_lt_log_of_three_le_robin {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp3.trans_le hx)

/-- Boundary failure of the Rosser–Schoenfeld $n$-th prime upper bound at $n = 5$:
$5(\log 5 + \log \log 5) < p_{5 - 1}$. -/
theorem five_mul_log_add_log_log_lt_nth_prime_four :
    5 * (Real.log 5 + Real.log (Real.log 5)) < (Nat.nth Nat.Prime (5 - 1) : ℝ) := by
  have hp4 : (Nat.nth Nat.Prime (5 - 1) : ℝ) = 11 := by
    norm_num [Nat.nth_prime_four_eq_eleven]
  have hlog5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hlog5_lt : Real.log (5 : ℝ) < 161 / 100 := by
    have h := (log_two_pow_mul_div_bounds (y := 5) (x := 1 / 9) 2
      (by norm_num) (by norm_num) (by norm_num)).2
    linarith
  have hlog161_lt : Real.log (161 / 100 : ℝ) < 48 / 100 := by
    have h := (log_two_pow_mul_inv_div_bounds (y := 161 / 100) (x := 39 / 361) 1
      (by norm_num) (by norm_num) (by norm_num)).2
    linarith
  have hll5_lt : Real.log (Real.log (5 : ℝ)) < 48 / 100 :=
    (Real.log_lt_log hlog5_pos hlog5_lt).trans hlog161_lt
  linarith

/-- Sharpness of the threshold $n \ge 6$ in `Nat.RosserSchoenfeldNthPrimeUpperBound`: it is not the
case that $p_{n - 1} \le n(\log n + \log \log n)$ for every $n \ge 5$. -/
theorem not_nth_prime_sub_one_le_mul_log_add_log_log_of_five_le :
    ¬ ∀ n : ℕ, 5 ≤ n →
      (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ n * (Real.log n + Real.log (Real.log n)) := by
  intro h
  exact five_mul_log_add_log_log_lt_nth_prime_four.not_ge (by simpa using h 5 le_rfl)

/-- Unconditional strict verification at the threshold $n = 6$:
$p_{6 - 1} < 6(\log 6 + \log \log 6)$. -/
theorem nth_prime_five_lt_six_mul_log_add_log_log :
    (Nat.nth Nat.Prime (6 - 1) : ℝ) < 6 * (Real.log 6 + Real.log (Real.log 6)) := by
  have hp5 : (Nat.nth Nat.Prime (6 - 1) : ℝ) = 13 := by
    norm_num [nth_prime_five_eq_thirteen]
  have hlog6_gt : 179 / 100 < Real.log (6 : ℝ) := by
    have h := (log_two_pow_mul_div_bounds (y := 6) (x := 1 / 5) 2
      (by norm_num) (by norm_num) (by norm_num)).1
    linarith
  have hlog179_gt : 58 / 100 < Real.log (179 / 100 : ℝ) := by
    have h := (log_two_pow_mul_inv_div_bounds (y := 179 / 100) (x := 21 / 379) 1
      (by norm_num) (by norm_num) (by norm_num)).1
    linarith
  have hll6_gt : 58 / 100 < Real.log (Real.log (6 : ℝ)) :=
    hlog179_gt.trans (Real.log_lt_log (by norm_num) hlog6_gt)
  linarith

/-- Unconditional verification at the threshold $n = 6$:
$p_{6 - 1} \le 6(\log 6 + \log \log 6)$. -/
theorem nth_prime_five_le_six_mul_log_add_log_log :
    (Nat.nth Nat.Prime (6 - 1) : ℝ) ≤ 6 * (Real.log 6 + Real.log (Real.log 6)) :=
  nth_prime_five_lt_six_mul_log_add_log_log.le

private lemma cardDistinctFactors_eq_of_prod_primes {P : Finset ℕ} {n k : ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hprod : ∏ p ∈ P, p = n) (hcard : P.card = k) :
    ArithmeticFunction.cardDistinctFactors n = k := by
  have hcop : (P : Set ℕ).Pairwise Nat.Coprime := fun p hp q hq hpq ↦
    (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  rw [← hprod, ArithmeticFunction.cardDistinctFactors_prod hcop]
  calc ∑ p ∈ P, ArithmeticFunction.cardDistinctFactors p
      = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp ↦
          ArithmeticFunction.cardDistinctFactors_apply_prime (hprime p hp)
    _ = P.card := by simp
    _ = k := hcard

/-- The third primorial $30 = 2 \cdot 3 \cdot 5$ satisfies $\omega(30) = 3$. -/
theorem cardDistinctFactors_thirty : ArithmeticFunction.cardDistinctFactors 30 = 3 :=
  cardDistinctFactors_eq_of_prod_primes (P := {2, 3, 5}) (by decide) (by norm_num) (by decide)

/-- Unconditional lower-bound witness at the third primorial $n = 30$:
$1 < \omega(30)\frac{\log \log 30}{\log 30}$. -/
theorem one_lt_cardDistinctFactors_thirty_mul_log_log_div_log :
    1 < (ArithmeticFunction.cardDistinctFactors 30 : ℝ) *
      Real.log (Real.log 30) / Real.log 30 := by
  have hw : (ArithmeticFunction.cardDistinctFactors 30 : ℝ) = 3 := by
    exact_mod_cast cardDistinctFactors_thirty
  have h30 := log_two_pow_mul_inv_div_bounds (y := 30) (x := 1 / 31) 5
    (by norm_num) (by norm_num) (by norm_num)
  have hlog30_gt : 340 / 100 < Real.log (30 : ℝ) := by linarith [h30.1]
  have hlog30_lt : Real.log (30 : ℝ) < 341 / 100 := by linarith [h30.2]
  have hlog340_gt : 122 / 100 < Real.log (340 / 100 : ℝ) := by
    have h := (log_two_pow_mul_inv_div_bounds (y := 340 / 100) (x := 3 / 37) 2
      (by norm_num) (by norm_num) (by norm_num)).1
    linarith
  have hll30_gt : 122 / 100 < Real.log (Real.log (30 : ℝ)) :=
    hlog340_gt.trans (Real.log_lt_log (by norm_num) hlog30_gt)
  rw [hw, one_lt_div (by linarith)]
  linarith

/-- The ninth primorial $223{,}092{,}870 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17
\cdot 19 \cdot 23$ satisfies $\omega(223{,}092{,}870) = 9$. -/
theorem cardDistinctFactors_primorial_nine :
    ArithmeticFunction.cardDistinctFactors 223092870 = 9 :=
  cardDistinctFactors_eq_of_prod_primes (P := {2, 3, 5, 7, 11, 13, 17, 19, 23})
    (by decide) (by norm_num) (by decide)

/-- Unconditional five-decimal lower-bound witness at the ninth primorial $n = 223{,}092{,}870$:
$\frac{138401}{100000} <
  \omega(223{,}092{,}870)\frac{\log \log 223{,}092{,}870}{\log 223{,}092{,}870}$. -/
theorem div_lt_cardDistinctFactors_primorial_nine_mul_log_log_div_log :
    (138401 / 100000 : ℝ) <
      (ArithmeticFunction.cardDistinctFactors 223092870 : ℝ) *
        Real.log (Real.log 223092870) / Real.log 223092870 := by
  have hw : (ArithmeticFunction.cardDistinctFactors 223092870 : ℝ) = 9 := by
    exact_mod_cast cardDistinctFactors_primorial_nine
  have hN9 := log_two_pow_mul_inv_div_bounds (y := 223092870) (x := 22671293 / 245764163) 28
    (by norm_num) (by norm_num) (by norm_num)
  have hlogN9_gt : 1922309 / 100000 < Real.log (223092870 : ℝ) := by linarith [hN9.1]
  have hlogN9_lt : Real.log (223092870 : ℝ) < 1922310 / 100000 := by linarith [hN9.2]
  have hlog_lb_gt : 2956112 / 1000000 < Real.log (1922309 / 100000 : ℝ) := by
    have h := (log_two_pow_mul_div_bounds (y := 1922309 / 100000) (x := 322309 / 3522309) 4
      (by norm_num) (by norm_num) (by norm_num)).1
    linarith
  have hllN9_gt : 2956112 / 1000000 < Real.log (Real.log (223092870 : ℝ)) :=
    hlog_lb_gt.trans (Real.log_lt_log (by norm_num) hlogN9_gt)
  rw [hw, lt_div_iff₀ (by linarith)]
  nlinarith

/-- Five-decimal sharpness of Robin's constant $\frac{138402}{100000}$: it is not the case that
$\omega(n) \le \frac{138401}{100000}\frac{\log n}{\log \log n}$ for every $n \ge 3$. -/
theorem not_cardDistinctFactors_le_div_mul_log_div_log_log :
    ¬ ∀ n : ℕ, 3 ≤ n →
      (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
        (138401 / 100000 : ℝ) * Real.log n / Real.log (Real.log n) := by
  intro h
  have hN9 := h 223092870 (by norm_num)
  norm_num only [Nat.cast_ofNat] at hN9
  have hgt := div_lt_cardDistinctFactors_primorial_nine_mul_log_log_div_log
  have hlog3 : 1 < Real.log (223092870 : ℝ) := one_lt_log_of_three_le_robin (by norm_num)
  have hll_pos : 0 < Real.log (Real.log (223092870 : ℝ)) := Real.log_pos hlog3
  rw [le_div_iff₀ hll_pos] at hN9
  rw [lt_div_iff₀ (by linarith)] at hgt
  nlinarith

/-- Unconditional negative witness: `Nat.HasRobinPrimeFactorBound (138401 / 100000)` is false. -/
theorem not_hasRobinPrimeFactorBound_div : ¬ HasRobinPrimeFactorBound (138401 / 100000) :=
  not_cardDistinctFactors_le_div_mul_log_div_log_log

/-- Monotonicity of `Nat.HasRobinPrimeFactorBound` in the constant $c$. -/
theorem HasRobinPrimeFactorBound.mono {c₁ c₂ : ℝ}
    (h : HasRobinPrimeFactorBound c₁) (hc : c₁ ≤ c₂) :
    HasRobinPrimeFactorBound c₂ := by
  intro n hn
  have hlog1 : 1 < Real.log n := one_lt_log_of_three_le_robin (by exact_mod_cast hn)
  have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog1
  refine (h n hn).trans ?_; gcongr

/-- Unconditional positive witness: `Nat.HasRobinPrimeFactorBound 4` holds for all $n \ge 3$. -/
theorem hasRobinPrimeFactorBound_four : HasRobinPrimeFactorBound 4 := by
  intro n hn
  set k : ℕ := ArithmeticFunction.cardDistinctFactors n
  have hk1 : 1 ≤ k := ArithmeticFunction.cardDistinctFactors_pos.mpr (by omega)
  let m : ℕ := k - k / 2
  have hpow_le : (k / 2 + 2) ^ m ≤ n := by
    calc (k / 2 + 2) ^ m
        = ∏ _i ∈ Ico (k / 2) k, (k / 2 + 2) := by simp [m]
      _ ≤ ∏ i ∈ Ico (k / 2) k, Nat.nth Nat.Prime i :=
          prod_le_prod fun i hi ↦
            (Nat.add_le_add_right (mem_Ico.mp hi).1 2).trans (Nat.add_two_le_nth_prime i)
      _ ≤ ∏ i ∈ range k, Nat.nth Nat.Prime i :=
          prod_le_prod_of_subset_of_one_le (fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2)
            fun i _ _ ↦ (Nat.prime_nth_prime i).one_le
      _ ≤ n := prod_nth_prime_le_of_pos hk1 le_rfl
  let a : ℝ := (k : ℝ) / 2 + 1
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have ha1 : 1 < a := by dsimp [a]; linarith
  have ha_pos : 0 < a := zero_lt_one.trans ha1
  have hloga_pos : 0 < Real.log a := Real.log_pos ha1
  have ha_le : a ≤ ((k / 2 + 2 : ℕ) : ℝ) := by
    have hdiv : k ≤ 2 * (k / 2) + 1 := by omega
    have hdiv_r : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    dsimp [a]
    push_cast
    linarith
  have hm_ge : (k : ℝ) / 2 ≤ m := by
    have hm2 : k ≤ 2 * m := by dsimp [m]; omega
    have hm2_r : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm2
    linarith
  set L : ℝ := Real.log n
  have hL1 : 1 < L := one_lt_log_of_three_le_robin (by exact_mod_cast hn)
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hll_pos : 0 < Real.log L := Real.log_pos hL1
  have hk_loga_le : (k : ℝ) / 2 * Real.log a ≤ L := by
    have ham_le : a ^ m ≤ (n : ℝ) :=
      (pow_le_pow_left₀ ha_pos.le ha_le m).trans (by exact_mod_cast hpow_le)
    have hlog_am : (m : ℝ) * Real.log a ≤ L := by
      simpa [Real.log_pow] using Real.log_le_log (pow_pos ha_pos m) ham_le
    exact (mul_le_mul_of_nonneg_right hm_ge hloga_pos.le).trans hlog_am
  have hk_ll : (k : ℝ) * Real.log L ≤ 4 * L := by
    rcases le_or_gt L (a ^ 2) with hL_le | hL_gt
    · have hll_le : Real.log L ≤ 2 * Real.log a := by
        simpa [Real.log_pow] using Real.log_le_log hL_pos hL_le
      calc (k : ℝ) * Real.log L
          ≤ (k : ℝ) * (2 * Real.log a) := mul_le_mul_of_nonneg_left hll_le (by positivity)
        _ = 4 * ((k : ℝ) / 2 * Real.log a) := by ring
        _ ≤ 4 * L := by linarith
    · let s : ℝ := Real.sqrt L
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hL_pos
      have hs_sq : s ^ 2 = L := Real.sq_sqrt hL_pos.le
      have ha_lt_s : a < s := by nlinarith
      have hk_lt : (k : ℝ) ≤ 2 * s := by dsimp [a] at ha_lt_s; linarith
      have hll_le : Real.log L ≤ 2 * s := by
        have hls : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
        have hls_eq : Real.log s = Real.log L / 2 := Real.log_sqrt hL_pos.le
        linarith
      calc (k : ℝ) * Real.log L
          ≤ (2 * s) * (2 * s) := mul_le_mul hk_lt hll_le hll_pos.le (by positivity)
        _ = 4 * s ^ 2 := by ring
        _ = 4 * L := by rw [hs_sq]
  exact (le_div_iff₀ hll_pos).mpr hk_ll

end PrimorialAndSharpness

section CombinedBounds

private lemma log_bounds_of_six_le_cardDistinctFactors {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    3 ≤ b ∧ 1030995 / 100000 < Real.log b ∧
      2333109 / 1000000 < Real.log (Real.log b) := by
  have hb_ge : 30030 ≤ b := thirty_thousand_thirty_le_of_six_le_cardDistinctFactors hb
  have hb_real : (30030 : ℝ) ≤ b := by exact_mod_cast hb_ge
  have hlog30030 : 1030995 / 100000 < Real.log (30030 : ℝ) := by
    have h := (log_two_pow_mul_inv_div_bounds (y := 30030) (x := 1369 / 31399) 15
      (by norm_num) (by norm_num) (by norm_num)).1
    linarith
  have hll_lb : 2333109 / 1000000 < Real.log (1030995 / 100000 : ℝ) := by
    have h := (log_two_pow_mul_div_bounds (y := 1030995 / 100000) (x := 230995 / 1830995) 3
      (by norm_num) (by norm_num) (by norm_num)).1
    linarith
  have hlog_b : 1030995 / 100000 < Real.log b :=
    hlog30030.trans_le (Real.log_le_log (by norm_num) hb_real)
  exact ⟨by omega, hlog_b, hll_lb.trans (Real.log_lt_log (by norm_num) hlog_b)⟩

/-- One-indexed $n$-th prime upper bound eliminator: assuming
`Nat.RosserSchoenfeldNthPrimeUpperBound`, for every $n \ge 6$,
$p_{n - 1} \le n(\log n + \log \log n)$. -/
theorem nth_prime_sub_one_le_of_rosserSchoenfeldUpper
    (hRS : RosserSchoenfeldNthPrimeUpperBound) {n : ℕ} (hn : 6 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ n * (Real.log n + Real.log (Real.log n)) :=
  hRS n hn

/-- Zero-indexed $k$-th prime upper bound eliminator: assuming
`Nat.RosserSchoenfeldNthPrimeUpperBound`, for every $k \ge 5$,
$p_k \le (k + 1)\bigl(\log(k + 1) + \log \log(k + 1)\bigr)$. -/
theorem nth_prime_le_of_rosserSchoenfeldUpper
    (hRS : RosserSchoenfeldNthPrimeUpperBound) {k : ℕ} (hk : 5 ≤ k) :
    (Nat.nth Nat.Prime k : ℝ) ≤
      (k + 1 : ℝ) * (Real.log (k + 1 : ℝ) + Real.log (Real.log (k + 1 : ℝ))) :=
  rosserSchoenfeldNthPrimeUpperBound_iff_zero_indexed.mp hRS k hk

/-- One-indexed prime logarithm upper bound: assuming `Nat.RosserSchoenfeldNthPrimeUpperBound`, for
every $n \ge 6$, $\log p_{n - 1} \le \log n + \log(\log n + \log \log n)$. -/
theorem log_nth_prime_sub_one_le_of_rosserSchoenfeldUpper
    (hRS : RosserSchoenfeldNthPrimeUpperBound) {n : ℕ} (hn : 6 ≤ n) :
    Real.log (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      Real.log n + Real.log (Real.log n + Real.log (Real.log n)) := by
  have hp_pos : (0 : ℝ) < Nat.nth Nat.Prime (n - 1) := by
    exact_mod_cast (Nat.prime_nth_prime (n - 1)).pos
  have hn_real : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_gt1 : 1 < Real.log n := one_lt_log_of_three_le_robin (by linarith)
  have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog_gt1
  have hsum_pos : 0 < Real.log n + Real.log (Real.log n) := by linarith
  have hle := Real.log_le_log hp_pos (hRS n hn)
  rwa [Real.log_mul (by linarith : (n : ℝ) ≠ 0) hsum_pos.ne'] at hle

/-- Zero-indexed prime logarithm upper bound: assuming `Nat.RosserSchoenfeldNthPrimeUpperBound`, for
every $k \ge 5$, $\log p_k \le \log(k + 1) + \log\bigl(\log(k + 1) + \log \log(k + 1)\bigr)$. -/
theorem log_nth_prime_le_of_rosserSchoenfeldUpper
    (hRS : RosserSchoenfeldNthPrimeUpperBound) {k : ℕ} (hk : 5 ≤ k) :
    Real.log (Nat.nth Nat.Prime k : ℝ) ≤
      Real.log (k + 1 : ℝ) +
        Real.log (Real.log (k + 1 : ℝ) + Real.log (Real.log (k + 1 : ℝ))) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    log_nth_prime_sub_one_le_of_rosserSchoenfeldUpper hRS (n := k + 1) (by omega)

/-- Distinct prime factor upper bound eliminator: assuming `Nat.RobinPrimeFactorUpperBound`, for
every $n \ge 3$, $\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$. -/
theorem cardDistinctFactors_le_of_robin
    (hRob : RobinPrimeFactorUpperBound) {n : ℕ} (hn : 3 ≤ n) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
      (138402 / 100000 : ℝ) * Real.log n / Real.log (Real.log n) :=
  hRob n hn

/-- Strict logarithmic bound on $\omega(b)$ for $6 \le \omega(b)$: assuming
`Nat.RobinPrimeFactorUpperBound`, every $b \in \mathbb{N}$ with $6 \le \omega(b)$ satisfies
$\omega(b) < \log b$. -/
theorem cardDistinctFactors_lt_log_of_robin
    (hRob : RobinPrimeFactorUpperBound) {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (ArithmeticFunction.cardDistinctFactors b : ℝ) < Real.log b := by
  have ⟨hb3, hlog_gt, hll_gt⟩ := log_bounds_of_six_le_cardDistinctFactors hb
  have hll_pos : 0 < Real.log (Real.log b) := by linarith
  calc (ArithmeticFunction.cardDistinctFactors b : ℝ)
      ≤ (138402 / 100000 : ℝ) * Real.log b / Real.log (Real.log b) := hRob b hb3
    _ < Real.log b := by
        rw [div_lt_iff₀ hll_pos]
        nlinarith

/-- Non-strict logarithmic bound on $\omega(b)$ for $6 \le \omega(b)$: assuming
`Nat.RobinPrimeFactorUpperBound`, every $b \in \mathbb{N}$ with $6 \le \omega(b)$ satisfies
$\omega(b) \le \log b$. -/
theorem cardDistinctFactors_le_log_of_robin
    (hRob : RobinPrimeFactorUpperBound) {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (ArithmeticFunction.cardDistinctFactors b : ℝ) ≤ Real.log b :=
  (cardDistinctFactors_lt_log_of_robin hRob hb).le

/-- Combined Rosser–Schoenfeld and Robin logarithmic upper bound on $p_{\omega(b) - 1}$: assuming
`Nat.RosserSchoenfeldNthPrimeUpperBound` and `Nat.RobinPrimeFactorUpperBound`, every
$b \in \mathbb{N}$ with $6 \le \omega(b)$ satisfies
$p_{\omega(b) - 1} \le \bigl(\frac{138402}{100000} +
  \frac{\frac{138402}{100000}\log\frac{138402}{100000}}{\log \log b}\bigr)\log b$. -/
theorem nth_prime_cardDistinctFactors_sub_one_le_of_rosser_robin
    (hRS : RosserSchoenfeldNthPrimeUpperBound) (hRob : RobinPrimeFactorUpperBound)
    {b : ℕ} (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (Nat.nth Nat.Prime (ArithmeticFunction.cardDistinctFactors b - 1) : ℝ) ≤
      (138402 / 100000 +
        (138402 / 100000) * Real.log (138402 / 100000) / Real.log (Real.log b)) *
        Real.log b := by
  set w : ℕ := ArithmeticFunction.cardDistinctFactors b
  set c5 : ℝ := 138402 / 100000
  have ⟨hb3, hlog_gt, hll_gt⟩ := log_bounds_of_six_le_cardDistinctFactors hb
  have hlog_pos : 0 < Real.log b := by linarith
  have hll_pos : 0 < Real.log (Real.log b) := by linarith
  have hw_real : (6 : ℝ) ≤ w := by exact_mod_cast hb
  have hw_pos : (0 : ℝ) < w := by linarith
  have hlogw_gt1 : 1 < Real.log w := one_lt_log_of_three_le_robin (by linarith)
  have hllw_pos : 0 < Real.log (Real.log w) := Real.log_pos hlogw_gt1
  have hpw_le : (Nat.nth Nat.Prime (w - 1) : ℝ) ≤
      w * (Real.log w + Real.log (Real.log w)) := hRS w hb
  have hw_ub : (w : ℝ) ≤ c5 * Real.log b / Real.log (Real.log b) := hRob b hb3
  have hc5_pos : 0 < c5 := by dsimp [c5]; norm_num
  have hlogw_ub : Real.log w ≤
      Real.log c5 + Real.log (Real.log b) - Real.log (Real.log (Real.log b)) := by
    have hle := Real.log_le_log hw_pos hw_ub
    rwa [Real.log_div (mul_pos hc5_pos hlog_pos).ne' hll_pos.ne',
      Real.log_mul hc5_pos.ne' hlog_pos.ne'] at hle
  have hw_le_log : (w : ℝ) ≤ Real.log b := cardDistinctFactors_le_log_of_robin hRob hb
  have hllw_ub : Real.log (Real.log w) ≤ Real.log (Real.log (Real.log b)) :=
    Real.log_le_log (by linarith) (Real.log_le_log hw_pos hw_le_log)
  have hsum_ub : Real.log w + Real.log (Real.log w) ≤
      Real.log c5 + Real.log (Real.log b) := by linarith
  have hsum_pos : 0 ≤ Real.log w + Real.log (Real.log w) := by linarith
  have hrhs_nn : 0 ≤ c5 * Real.log b / Real.log (Real.log b) := by positivity
  calc (Nat.nth Nat.Prime (w - 1) : ℝ)
      ≤ w * (Real.log w + Real.log (Real.log w)) := hpw_le
    _ ≤ (c5 * Real.log b / Real.log (Real.log b)) *
          (Real.log c5 + Real.log (Real.log b)) :=
        mul_le_mul hw_ub hsum_ub hsum_pos hrhs_nn
    _ = (c5 + c5 * Real.log c5 / Real.log (Real.log b)) * Real.log b := by field_simp; ring

/-- Explicit rational-constant bound on $p_{\omega(b) - 1}$: assuming
`Nat.RosserSchoenfeldNthPrimeUpperBound` and `Nat.RobinPrimeFactorUpperBound`, every
$b \in \mathbb{N}$ with $6 \le \omega(b)$ satisfies
$p_{\omega(b) - 1} \le \frac{157681}{100000}\log b$. -/
theorem nth_prime_cardDistinctFactors_sub_one_le_mul_log_of_rosser_robin
    (hRS : RosserSchoenfeldNthPrimeUpperBound) (hRob : RobinPrimeFactorUpperBound)
    {b : ℕ} (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (Nat.nth Nat.Prime (ArithmeticFunction.cardDistinctFactors b - 1) : ℝ) ≤
      (157681 / 100000 : ℝ) * Real.log b := by
  have hmain := nth_prime_cardDistinctFactors_sub_one_le_of_rosser_robin hRS hRob hb
  have ⟨_, hlog_gt, hll_gt⟩ := log_bounds_of_six_le_cardDistinctFactors hb
  have hlog_pos : 0 < Real.log b := by linarith
  have hlog_c5_lt : Real.log (138402 / 100000 : ℝ) < 3249932 / 10000000 := by
    have hhi := Real.log_div_le_sum_range_add
      (x := 19201 / 119201) (by norm_num) (by norm_num) 4
    simp only [sum_range_succ, sum_range_zero] at hhi
    norm_num at hhi
    have hhi2 := mul_le_mul_of_nonneg_left hhi (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hdiv_le : (138402 / 100000 : ℝ) * Real.log (138402 / 100000) / Real.log (Real.log b) ≤
      (138402 / 100000) * (3249932 / 10000000) / (2333109 / 1000000) :=
    div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left hlog_c5_lt.le (by norm_num))
      (by norm_num) hll_gt.le
  have hcoef_le : (138402 / 100000 : ℝ) +
      (138402 / 100000) * Real.log (138402 / 100000) / Real.log (Real.log b) ≤ 157681 / 100000 := by
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_right hcoef_le hlog_pos.le)

end CombinedBounds

end Nat
