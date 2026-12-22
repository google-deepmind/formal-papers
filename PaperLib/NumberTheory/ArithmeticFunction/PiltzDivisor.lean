module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Piltz Divisor Functions

This module defines the $k$-fold Piltz divisor function $d_k = \zeta^k$ in `ArithmeticFunction ℕ`
and develops its evaluation, multiplicativity, prime-power, squarefree, pointwise, and
logarithmic moment API under standard Lean axioms.

## Main declarations

- `ArithmeticFunction.piltzDivisor`: the $k$-fold Piltz divisor function $d_k = \zeta^k$.
- `ArithmeticFunction.piltzDivisor_def`, `ArithmeticFunction.piltzDivisor_apply`: definitional
  unfoldings.
- `ArithmeticFunction.piltzDivisor_zero_right`, `ArithmeticFunction.piltzDivisor_zero_left`,
  `ArithmeticFunction.piltzDivisor_one_left`, `ArithmeticFunction.piltzDivisor_one`,
  `ArithmeticFunction.piltzDivisor_succ`, `ArithmeticFunction.piltzDivisor_two_eq_card_divisors`:
  boundary, recurrence, and $k = 2$ identifications.
- `ArithmeticFunction.isMultiplicative_piltzDivisor`,
  `ArithmeticFunction.piltzDivisor_mul_of_coprime`: multiplicativity on `ArithmeticFunction ℕ` and
  coprime arguments.
- `ArithmeticFunction.piltzDivisor_succ_prime_pow`, `ArithmeticFunction.piltzDivisor_prime`,
  `ArithmeticFunction.piltzDivisor_of_squarefree`: prime-power binomial formula, prime
  evaluation, and squarefree formula $d_k(n) = k^{\omega(n)}$.
- `ArithmeticFunction.card_divisors_pow_three_le_piltzDivisor_eight`,
  `ArithmeticFunction.piltzDivisor_three_pow_three_le_of_squarefree`: pointwise divisor-power
  bounds $d(n)^3 \le d_8(n)$ and $\mu(n)^2 d_3(n)^3 \le d_{27}(n)$.
- `ArithmeticFunction.sum_Icc_piltzDivisor_le`: logarithmic moment bound
  $\sum_{n=1}^{\lfloor x \rfloor_+} d_k(n) \le 3^{k-1} x (\log(2 x))^{k-1}$.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- The $k$-fold Piltz divisor function $d_k = \zeta^k$ in `ArithmeticFunction ℕ`, counting ordered
$k$-tuples $(d_1, \dots, d_k)$ of positive integers with $d_1 \cdots d_k = n$. -/
def piltzDivisor (k : ℕ) : ArithmeticFunction ℕ :=
  zeta ^ k

/-- Definitional unfolding of `ArithmeticFunction.piltzDivisor`. -/
theorem piltzDivisor_def (k : ℕ) : piltzDivisor k = zeta ^ k := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.piltzDivisor`. -/
theorem piltzDivisor_apply (k n : ℕ) : piltzDivisor k n = (zeta ^ k) n := by rfl

/-- Vanishing at zero: `piltzDivisor k 0 = 0` for all `k : ℕ`. -/
@[grind =]
theorem piltzDivisor_zero_right (k : ℕ) : piltzDivisor k 0 = 0 :=
  (piltzDivisor k).map_zero

/-- Zero-fold Piltz divisor function: `piltzDivisor 0 n = if n = 1 then 1 else 0`. -/
@[simp]
theorem piltzDivisor_zero_left (n : ℕ) : piltzDivisor 0 n = if n = 1 then 1 else 0 := by
  rw [piltzDivisor_apply, pow_zero, ArithmeticFunction.one_apply]

/-- One-fold Piltz divisor function: `piltzDivisor 1 n = if n = 0 then 0 else 1`. -/
@[simp]
theorem piltzDivisor_one_left (n : ℕ) : piltzDivisor 1 n = if n = 0 then 0 else 1 := by
  simp [piltzDivisor_apply]

/-- Value at one: `piltzDivisor k 1 = 1` for all `k : ℕ`. -/
@[simp]
theorem piltzDivisor_one (k : ℕ) : piltzDivisor k 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [piltzDivisor_apply, pow_succ', zeta_mul_apply, Nat.divisors_one, Finset.sum_singleton]
    exact ih

/-- Divisor-sum recurrence: `piltzDivisor (k + 1) n = ∑ d ∈ n.divisors, piltzDivisor k d`. -/
theorem piltzDivisor_succ (k n : ℕ) :
    piltzDivisor (k + 1) n = ∑ d ∈ n.divisors, piltzDivisor k d := by
  rw [piltzDivisor_apply, pow_succ', zeta_mul_apply]
  rfl

/-- Identification with the classical divisor count: `piltzDivisor 2 n = n.divisors.card`. -/
theorem piltzDivisor_two_eq_card_divisors (n : ℕ) :
    piltzDivisor 2 n = n.divisors.card := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, piltzDivisor_succ]
  have h1 : ∀ d ∈ n.divisors, piltzDivisor 1 d = 1 := fun d hd ↦ by
    rw [piltzDivisor_one_left,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.pos_of_mem_divisors hd).ne']
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Multiplicativity of `piltzDivisor k` as an arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_piltzDivisor (k : ℕ) : (piltzDivisor k).IsMultiplicative := by
  rw [piltzDivisor_def]
  exact isMultiplicative_zeta.pow

/-- Multiplicativity of `piltzDivisor k` on coprime natural numbers. -/
theorem piltzDivisor_mul_of_coprime (k : ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    piltzDivisor k (m * n) = piltzDivisor k m * piltzDivisor k n :=
  (isMultiplicative_piltzDivisor k).map_mul_of_coprime hmn

/-- Exact prime-power evaluation $d_{k+1}(p^\alpha) = \binom{\alpha + k}{k}$. -/
theorem piltzDivisor_succ_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (α : ℕ) :
    piltzDivisor (k + 1) (p ^ α) = Nat.choose (α + k) k := by
  induction k generalizing α with
  | zero =>
    rw [zero_add, piltzDivisor_one_left,
      ite_eq_right_iff.mpr fun h ↦ absurd h (pow_ne_zero α hp.ne_zero), Nat.choose_zero_right]
  | succ k ih =>
    induction α with
    | zero => simp
    | succ α ihα =>
      have hsum_α : ∑ x ∈ Finset.range (α + 1), piltzDivisor (k + 1) (p ^ x) =
          piltzDivisor (k + 1 + 1) (p ^ α) := by
        rw [piltzDivisor_succ, Nat.divisors_prime_pow hp, Finset.sum_map]
        rfl
      rw [piltzDivisor_succ, Nat.divisors_prime_pow hp, Finset.sum_map,
        Finset.sum_range_succ, Function.Embedding.coeFn_mk, hsum_α, ihα, ih (α + 1),
        show α + 1 + (k + 1) = (α + k + 1) + 1 by omega,
        show α + (k + 1) = α + k + 1 by omega,
        show α + 1 + k = α + k + 1 by omega,
        add_comm]
      exact (Nat.choose_succ_succ (α + k + 1) k).symm

/-- Evaluation at a prime: `piltzDivisor k p = k`. -/
@[simp]
theorem piltzDivisor_prime (k : ℕ) {p : ℕ} (hp : p.Prime) : piltzDivisor k p = k := by
  cases k with
  | zero => simp [hp.ne_one]
  | succ k => rw [← pow_one p, piltzDivisor_succ_prime_pow k hp 1, add_comm 1 k,
      Nat.choose_succ_self_right]

/-- Evaluation on squarefree integers: `piltzDivisor k n = k ^ n.primeFactors.card`. -/
theorem piltzDivisor_of_squarefree (k : ℕ) {n : ℕ} (hn : Squarefree n) :
    piltzDivisor k n = k ^ n.primeFactors.card := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      piltzDivisor k (∏ p ∈ s, p) = k ^ s.card := by
    intro s hs; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hp_p := hs p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq ↦
          (Nat.coprime_primes hp_p (hs q (Finset.mem_insert_of_mem hq))).mpr
            (fun h ↦ hp (h ▸ hq))
      rw [Finset.prod_insert hp, piltzDivisor_mul_of_coprime k hcop, piltzDivisor_prime k hp_p,
        ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)), Finset.card_insert_of_notMem hp,
        pow_succ']
  exact hprod n.primeFactors fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

/-- Pointwise bound $d(n)^3 \le d_8(n)$ for all positive integers $n \ge 1$. -/
theorem card_divisors_pow_three_le_piltzDivisor_eight {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card ^ 3 ≤ piltzDivisor 8 n := by
  rw [← piltzDivisor_two_eq_card_divisors]
  have hn0 : n ≠ 0 := by omega
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  have hmult : ∀ (r : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
      piltzDivisor r (∏ p ∈ s, p ^ n.factorization p) =
        ∏ p ∈ s, piltzDivisor r (p ^ n.factorization p) := by
    intro r s hs; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hp_p := hs p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime (p ^ n.factorization p) (∏ q ∈ s, q ^ n.factorization q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq ↦
          ((Nat.coprime_primes hp_p (hs q (Finset.mem_insert_of_mem hq))).mpr
            (fun h ↦ hp (h ▸ hq))).pow _ _
      rw [Finset.prod_insert hp, piltzDivisor_mul_of_coprime r hcop,
        ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)), Finset.prod_insert hp]
  have hmem_p : ∀ p ∈ n.factorization.support, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  rw [Finsupp.prod, hmult 2 _ hmem_p, hmult 8 _ hmem_p, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hp_p := hmem_p p hp
  rw [show (2 : ℕ) = 1 + 1 from rfl, show (8 : ℕ) = 7 + 1 from rfl,
    piltzDivisor_succ_prime_pow 1 hp_p, piltzDivisor_succ_prime_pow 7 hp_p, Nat.choose_one_right]
  cases hα : n.factorization p with
  | zero => norm_num
  | succ m =>
    have hfac : Nat.choose (m + 1 + 7) 7 * Nat.factorial 7 =
        (m + 8) * (m + 7) * (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) := by
      have hchoose := Nat.descFactorial_eq_factorial_mul_choose (m + 1 + 7) 7
      have h7 : (m + 1 + 7).descFactorial 7 =
          (m + 8) * (m + 7) * (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) := by
        simp [Nat.descFactorial_succ]; ring
      rw [h7] at hchoose
      linarith
    have hpoly : 5040 * (m + 2) ^ 2 ≤
        (m + 8) * (m + 7) * (m + 6) * (m + 5) * (m + 4) * (m + 3) := by
      zify
      have hid : ((m : ℤ) + 8) * (m + 7) * (m + 6) * (m + 5) * (m + 4) * (m + 3) -
          5040 * (m + 2) ^ 2 =
          (m + 1) * m * (m ^ 4 + 32 * m ^ 3 + 413 * m ^ 2 + 2722 * m + 4392) := by ring
      have hpos : (0 : ℤ) ≤
          ((m : ℤ) + 1) * m * (m ^ 4 + 32 * m ^ 3 + 413 * m ^ 2 + 2722 * m + 4392) := by
        positivity
      linarith
    have hmul_le : (m + 2) ^ 3 * 5040 ≤
        (m + 8) * (m + 7) * (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) := by
      calc (m + 2) ^ 3 * 5040 = (5040 * (m + 2) ^ 2) * (m + 2) := by ring
        _ ≤ ((m + 8) * (m + 7) * (m + 6) * (m + 5) * (m + 4) * (m + 3)) * (m + 2) :=
          Nat.mul_le_mul_right (m + 2) hpoly
        _ = _ := by ring
    have h5040 : Nat.factorial 7 = 5040 := by decide
    rw [h5040] at hfac
    nlinarith

/-- Pointwise bound $d_3(n)^3 \le d_{27}(n)$ for squarefree integers `n`. -/
theorem piltzDivisor_three_pow_three_le_of_squarefree {n : ℕ} (hn : Squarefree n) :
    piltzDivisor 3 n ^ 3 ≤ piltzDivisor 27 n := by
  rw [piltzDivisor_of_squarefree 3 hn, piltzDivisor_of_squarefree 27 hn, ← pow_mul, mul_comm _ 3,
    pow_mul]
  norm_num

/-- Logarithmic moment bound for Piltz divisor functions: for all $k \ge 1$ and $x \ge 1$,
$\sum_{n=1}^{\lfloor x \rfloor_+} d_k(n) \le 3^{k-1} x (\log(2 x))^{k-1}$. -/
theorem sum_Icc_piltzDivisor_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (piltzDivisor k n : ℝ)) ≤
      (3 : ℝ) ^ (k - 1) * x * (Real.log (2 * x)) ^ (k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction r generalizing x with
  | zero =>
    simp only [zero_add, pow_zero, one_mul, mul_one]
    have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (piltzDivisor 1 n : ℝ)) = (⌊x⌋₊ : ℝ) := by
      have : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (piltzDivisor 1 n : ℝ) =
          ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [piltzDivisor_one_left,
            ite_eq_right_iff.mpr fun h ↦ by have := (Finset.mem_Icc.mp hn).1; omega,
            Nat.cast_one]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hsum]
    exact Nat.floor_le (zero_le_one.trans hx)
  | succ r ih =>
    have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (piltzDivisor (r + 2) n : ℝ) =
        ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ Finset.Icc 1 (⌊x⌋₊ / m), (piltzDivisor (r + 1) d : ℝ) := by
      rw [← Nat.sum_Icc_sum_divisors ⌊x⌋₊ (fun _ d ↦ (piltzDivisor (r + 1) d : ℝ))]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [piltzDivisor_succ, Nat.cast_sum]
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      refine Finset.sum_bij (fun a _ ↦ n / a)
        (fun a ha ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), hn0⟩)
        (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
        (fun q hq ↦ ⟨n / q,
          Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hq), hn0⟩,
          Nat.div_div_self (Nat.dvd_of_mem_divisors hq) hn0⟩)
        (fun a ha ↦ by rw [Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hn0])
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₁) hn0
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₂) hn0
      rw [← h1, h, h2]
    rw [hsplit]
    have h2x_pos : 0 < 2 * x := by linarith
    have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
    have hinner : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
        (∑ d ∈ Finset.Icc 1 (⌊x⌋₊ / m), (piltzDivisor (r + 1) d : ℝ)) ≤
          (3 : ℝ) ^ r * (x / (m : ℝ)) * (Real.log (2 * x)) ^ r := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm_le_fx : m ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hm).2
      have hm_le_x : (m : ℝ) ≤ x := (Nat.cast_le.mpr hm_le_fx).trans (Nat.floor_le (by linarith))
      have hxm_ge1 : 1 ≤ x / (m : ℝ) := (one_le_div hm_pos).mpr hm_le_x
      have hfl_eq : ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := Nat.floor_div_natCast x m
      have hih := ih hxm_ge1
      rw [hfl_eq] at hih
      refine hih.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ (Real.log_pos (by linarith)).le
        (Real.log_le_log (by positivity) (by
          rw [mul_div_assoc']
          exact div_le_self h2x_pos.le (Nat.one_le_cast.mpr hm1))) r
    have hharm : ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (m : ℝ)) ≤ 3 * Real.log (2 * x) := by
      have hfl1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
      have h1 := Nat.sum_Icc_inv_le_log_add_one hfl1
      simp_rw [one_div]
      have hlog_fl : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log ((⌊x⌋₊ : ℝ) + 1) :=
        Real.log_le_log (by exact_mod_cast hfl1) (by linarith)
      have hlog_le : Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log (2 * x) :=
        Real.log_le_log (by positivity) (by linarith [Nat.floor_le (by linarith : 0 ≤ x)])
      have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
        have h4 : Real.exp 1 < 4 := (Real.exp_one_lt_d9).trans (by norm_num)
        have hlog4 : 1 < Real.log 4 := by
          rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h4
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog4
        linarith
      have hlog_ge : (1 : ℝ) ≤ 2 * Real.log (2 * x) :=
        hlog2.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log zero_lt_two (by linarith)) zero_le_two)
      linarith
    calc ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ Finset.Icc 1 (⌊x⌋₊ / m), (piltzDivisor (r + 1) d : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (3 : ℝ) ^ r * (x / (m : ℝ)) * (Real.log (2 * x)) ^ r :=
          Finset.sum_le_sum hinner
      _ = ((3 : ℝ) ^ r * x * (Real.log (2 * x)) ^ r) *
            ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (m : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
      _ ≤ ((3 : ℝ) ^ r * x * (Real.log (2 * x)) ^ r) * (3 * Real.log (2 * x)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (3 : ℝ) ^ (r + 1) * x * (Real.log (2 * x)) ^ (r + 1) := by
          rw [pow_succ, pow_succ]; ring

end ArithmeticFunction
