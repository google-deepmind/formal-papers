module

public import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalDivisorMoment
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Real-Exponent Divisor Power Sums and Riemann Zeta Comparison Bounds

This module defines the real-exponent divisor power sum $\sigma_s(n) = \sum_{d \mid n} d^s$
(`ArithmeticFunction.sigmaReal s`) as an element of `ArithmeticFunction ℝ` for arbitrary real
exponents $s \in \mathbb{R}$, develops its algebraic, multiplicative, submultiplicative, and
zeta-comparison API, establishes a finite prime-support abundancy upper bound, and records
elementary monotonicity, upper-bound, and large-$s$ asymptotic theorems for
$s \mapsto \mathrm{Re}\,\zeta(s)$ on $(1, \infty)$.

## Main declarations

* `ArithmeticFunction.sigmaReal`: the real-exponent divisor power sum
  $\sigma_s(n) = \sum_{d \mid n} d^s$ as an `ArithmeticFunction ℝ`.
* `ArithmeticFunction.sigmaReal_def`, `ArithmeticFunction.sigmaReal_zero_arg`,
  `ArithmeticFunction.sigmaReal_one`, `ArithmeticFunction.sigmaReal_nonneg`,
  `ArithmeticFunction.sigmaReal_pos`, `ArithmeticFunction.sigmaReal_pos_iff`,
  `ArithmeticFunction.one_le_sigmaReal`, `ArithmeticFunction.one_lt_sigmaReal`,
  `ArithmeticFunction.sigmaReal_natCast`, `ArithmeticFunction.sigmaReal_zero_right`,
  `ArithmeticFunction.sigmaReal_neg_one_eq_reciprocalDivisorSum`,
  `ArithmeticFunction.sigmaReal_neg`, `ArithmeticFunction.sigmaReal_div_rpow_eq_sigmaReal_neg`,
  `ArithmeticFunction.sigmaReal_prime_pow`, `ArithmeticFunction.sigmaReal_prime_pow_eq_geom_sum`,
  `ArithmeticFunction.sigmaReal_prime`, `ArithmeticFunction.isMultiplicative_sigmaReal`,
  `ArithmeticFunction.sigmaReal_mul_of_coprime`, `ArithmeticFunction.sigmaReal_mono_left`:
  basic evaluation, positivity, inversion, prime-power, multiplicativity, and monotonicity API.
* `ArithmeticFunction.sigmaReal_prime_pow_add_le`,
  `ArithmeticFunction.rpow_mul_sigmaReal_prime_pow_le`,
  `ArithmeticFunction.sigmaReal_mul_le_mul`,
  `ArithmeticFunction.rpow_mul_sigmaReal_le_sigmaReal_mul`:
  unconditional submultiplicativity and scaling inequalities for all $s \in \mathbb{R}$.
* `ArithmeticFunction.prod_primeFactors_one_add_rpow_neg_le_sigmaReal_neg`,
  `ArithmeticFunction.prod_primeFactors_one_add_rpow_neg_le_sigmaReal_div`,
  `ArithmeticFunction.sigmaReal_div_rpow_le_card_divisors`,
  `ArithmeticFunction.sigmaReal_neg_le_re_riemannZeta`,
  `ArithmeticFunction.sigmaReal_div_rpow_le_re_riemannZeta`,
  `ArithmeticFunction.one_le_sigmaReal_div_rpow`,
  `ArithmeticFunction.one_lt_sigmaReal_div_rpow`:
  Euler-product lower bounds and divisor-count / zeta upper bounds.
* `ArithmeticFunction.abundancyIndex_le_prod_of_small_primes`,
  `ArithmeticFunction.abundancyIndex_lt_prod_of_small_primes`,
  `ArithmeticFunction.sigma_one_div_le_prod_of_small_primes`,
  `ArithmeticFunction.sigma_one_div_lt_prod_of_small_primes`:
  finite prime-support abundancy upper bounds under $m < (\prod_{p \in T} p) P_0$.
* `Real.one_lt_re_riemannZeta`, `Real.strictAntiOn_re_riemannZeta`,
  `Real.re_riemannZeta_le_div_sub_one`, `Real.re_riemannZeta_le_one_add_two_rpow_add`,
  `Real.tendsto_re_riemannZeta_atTop`, `Real.re_riemannZeta_two_bounds`:
  strict lower bound, strict antitonicity, integral-test upper bounds, limit at $+\infty$, and
  witness at $s = 2$ for $\mathrm{Re}\,\zeta(s)$ on $(1, \infty)$.
* `ArithmeticFunction.sigmaReal_six_neg_one`,
  `ArithmeticFunction.sigmaReal_mul_le_mul_strict_witness`,
  `ArithmeticFunction.rpow_mul_sigmaReal_strict_witness`,
  `ArithmeticFunction.sigma_one_div_twelve_lt_prod_two_three`:
  concrete evaluation and strictness witnesses.

## References

* Prapanpong Pongsriiam, *Sums of divisors on arithmetic progressions*, arXiv:2110.00237 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace ArithmeticFunction

open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

/-! ### Real-Exponent Divisor Power Sums and Basic API -/

section Basic

/-- The real-exponent divisor power sum $\sigma_s(n) = \sum_{d \mid n} d^s$ for $s \in
\mathbb{R}$ and $n \in \mathbb{N}$ (taking the value $0$ at $n = 0$). -/
noncomputable def sigmaReal (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ∑ d ∈ n.divisors, (d : ℝ) ^ s, by simp⟩

/-- Definitional unfolding of `ArithmeticFunction.sigmaReal`. -/
lemma sigmaReal_def (s : ℝ) (n : ℕ) :
    sigmaReal s n = ∑ d ∈ n.divisors, (d : ℝ) ^ s := by rfl

/-- Evaluation of `sigmaReal s` at `0`. -/
lemma sigmaReal_zero_arg (s : ℝ) : sigmaReal s 0 = 0 := by simp

/-- Evaluation of `sigmaReal s` at `1`. -/
@[simp, grind =]
lemma sigmaReal_one (s : ℝ) : sigmaReal s 1 = 1 := by
  simp [sigmaReal_def]

/-- `sigmaReal s n` is always nonnegative. -/
lemma sigmaReal_nonneg (s : ℝ) (n : ℕ) : 0 ≤ sigmaReal s n := by
  rw [sigmaReal_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For every nonzero natural number `n`, `1 ≤ sigmaReal s n`. -/
lemma one_le_sigmaReal (s : ℝ) {n : ℕ} (hn : n ≠ 0) : 1 ≤ sigmaReal s n := by
  rw [sigmaReal_def]
  calc (1 : ℝ) = ((1 : ℕ) : ℝ) ^ s := by simp
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s :=
      Finset.single_le_sum (f := fun d : ℕ ↦ (d : ℝ) ^ s)
        (fun _ _ ↦ by positivity) (Nat.one_mem_divisors.mpr hn)

/-- For every nonzero natural number `n`, `0 < sigmaReal s n`. -/
lemma sigmaReal_pos (s : ℝ) {n : ℕ} (hn : n ≠ 0) : 0 < sigmaReal s n :=
  zero_lt_one.trans_le (one_le_sigmaReal s hn)

/-- `sigmaReal s n` is strictly positive if and only if `n ≠ 0`. -/
@[simp, grind =]
lemma sigmaReal_pos_iff (s : ℝ) (n : ℕ) : 0 < sigmaReal s n ↔ n ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    simp at h
  · exact sigmaReal_pos s

/-- For every integer `n > 1` and every `s : ℝ`, `1 < sigmaReal s n`. -/
lemma one_lt_sigmaReal (s : ℝ) {n : ℕ} (hn : 1 < n) : 1 < sigmaReal s n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr hn0
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
  have hsum : 1 + (n : ℝ) ^ s ≤ sigmaReal s n := by
    rw [sigmaReal_def]
    calc (1 : ℝ) + (n : ℝ) ^ s
        = ∑ d ∈ ({1, n} : Finset ℕ), (d : ℝ) ^ s := by
          rw [Finset.sum_pair hn.ne]
          simp
      _ ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hpos : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s
  linarith

/-- At a natural-number exponent `k : ℕ`, `sigmaReal (k : ℝ) n` equals `(σ k n : ℝ)`. -/
lemma sigmaReal_natCast (k n : ℕ) : sigmaReal (k : ℝ) n = (σ k n : ℝ) := by
  rw [sigmaReal_def, sigma_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Nat.cast_pow, Real.rpow_natCast]

/-- At exponent `0`, `sigmaReal 0 n` equals the divisor count `(n.divisors.card : ℝ)`. -/
lemma sigmaReal_zero_right (n : ℕ) : sigmaReal 0 n = (n.divisors.card : ℝ) := by
  rw [sigmaReal_def]
  simp

/-- At exponent `-1`, `sigmaReal (-1) n` agrees with `Nat.reciprocalDivisorSum n`. -/
lemma sigmaReal_neg_one_eq_reciprocalDivisorSum (n : ℕ) :
    sigmaReal (-1) n = n.reciprocalDivisorSum := by
  rw [sigmaReal_def, Nat.reciprocalDivisorSum_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Real.rpow_neg_one]

/-- Symmetry relating negative and positive exponents:
`sigmaReal (-s) n = sigmaReal s n / (n : ℝ) ^ s` for `n ≠ 0`. -/
lemma sigmaReal_neg (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    sigmaReal (-s) n = sigmaReal s n / (n : ℝ) ^ s := by
  rw [sigmaReal_def, sigmaReal_def, Finset.sum_div,
    ← Nat.sum_div_divisors n (fun d ↦ (d : ℝ) ^ (-s))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Nat.cast_div hd_dvd hd_pos.ne', Real.rpow_neg (div_nonneg hn_pos.le hd_pos.le),
    Real.div_rpow hn_pos.le hd_pos.le, inv_div]

/-- Normalization identity `sigmaReal s n / (n : ℝ) ^ s = sigmaReal (-s) n` for `n ≠ 0`. -/
lemma sigmaReal_div_rpow_eq_sigmaReal_neg (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    sigmaReal s n / (n : ℝ) ^ s = sigmaReal (-s) n :=
  (sigmaReal_neg s hn).symm

/-- Prime-power evaluation of `sigmaReal s`:
`sigmaReal s (p ^ k) = ∑ i ∈ Finset.range (k + 1), (p : ℝ) ^ ((i : ℝ) * s)`. -/
lemma sigmaReal_prime_pow (s : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigmaReal s (p ^ k) = ∑ i ∈ Finset.range (k + 1), (p : ℝ) ^ ((i : ℝ) * s) := by
  rw [sigmaReal_def, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg p)]

/-- Geometric-sum evaluation of `sigmaReal s` at a prime power `p ^ k`. -/
lemma sigmaReal_prime_pow_eq_geom_sum (s : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigmaReal s (p ^ k) = ∑ i ∈ Finset.range (k + 1), ((p : ℝ) ^ s) ^ i := by
  rw [sigmaReal_prime_pow s hp k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]

/-- Evaluation of `sigmaReal s` at a prime `p`: `sigmaReal s p = 1 + (p : ℝ) ^ s`. -/
lemma sigmaReal_prime (s : ℝ) {p : ℕ} (hp : p.Prime) :
    sigmaReal s p = 1 + (p : ℝ) ^ s := by
  rw [sigmaReal_def, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp

/-- Multiplicativity of `sigmaReal s` as an arithmetic function for every `s : ℝ`. -/
@[arith_mult]
theorem isMultiplicative_sigmaReal (s : ℝ) : IsMultiplicative (sigmaReal s) := by
  let g : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else (n : ℝ) ^ s, by simp⟩
  have hg_apply (k : ℕ) : g k = if k = 0 then 0 else (k : ℝ) ^ s := rfl
  have hg : IsMultiplicative g := by
    rw [IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [hg_apply], fun hm hn _ ↦ ?_⟩
    rw [hg_apply, hg_apply, hg_apply, ite_eq_right (mul_ne_zero hm hn),
      ite_eq_right hm, ite_eq_right hn, Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmul : ((↑ζ : ArithmeticFunction ℝ) * g) = sigmaReal s := by
    ext n
    rw [coe_zeta_mul_apply, sigmaReal_def]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hg_apply, ite_eq_right (Nat.pos_of_mem_divisors hd).ne']
  rw [← hmul]
  exact isMultiplicative_zeta.natCast.mul hg

/-- Coprime multiplicativity of `sigmaReal s`:
`sigmaReal s (m * n) = sigmaReal s m * sigmaReal s n` whenever `m.Coprime n`. -/
theorem sigmaReal_mul_of_coprime (s : ℝ) {m n : ℕ} (h : m.Coprime n) :
    sigmaReal s (m * n) = sigmaReal s m * sigmaReal s n :=
  (isMultiplicative_sigmaReal s).map_mul_of_coprime h

/-- Monotonicity of `sigmaReal s n` in the exponent `s : ℝ`. -/
theorem sigmaReal_mono_left {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (n : ℕ) :
    sigmaReal s₁ n ≤ sigmaReal s₂ n := by
  rw [sigmaReal_def, sigmaReal_def]
  exact Finset.sum_le_sum fun d hd ↦
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd)) hs

end Basic

/-! ### Submultiplicativity and Scaling for All Real Exponents -/

section Submultiplicativity

private lemma sigmaReal_eq_prod_of_primeFactors_subset (s : ℝ) {n : ℕ} (hn : n ≠ 0)
    {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    sigmaReal s n = ∏ p ∈ S, sigmaReal s (p ^ n.factorization p) := by
  rw [(isMultiplicative_sigmaReal s).multiplicative_factorization _ hn]
  exact Finsupp.prod_of_support_subset _ (by rw [Nat.support_factorization]; exact hS) _
    fun _ _ ↦ by rw [pow_zero, sigmaReal_one]

/-- Prime-power submultiplicativity for `sigmaReal s` for every `s : ℝ`:
`sigmaReal s (p ^ (α + β)) ≤ sigmaReal s (p ^ α) * sigmaReal s (p ^ β)`. -/
theorem sigmaReal_prime_pow_add_le (s : ℝ) {p : ℕ} (hp : p.Prime) (α β : ℕ) :
    sigmaReal s (p ^ (α + β)) ≤ sigmaReal s (p ^ α) * sigmaReal s (p ^ β) := by
  rw [sigmaReal_prime_pow_eq_geom_sum s hp, sigmaReal_prime_pow_eq_geom_sum s hp,
    sigmaReal_prime_pow_eq_geom_sum s hp]
  set x : ℝ := (p : ℝ) ^ s
  have hx_nonneg : 0 ≤ x := by positivity
  have hsplit_beta : ∑ j ∈ Finset.range (β + 1), x ^ j =
      1 + ∑ j ∈ Finset.range β, x ^ (j + 1) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  have hle_alpha : x ^ α ≤ ∑ i ∈ Finset.range (α + 1), x ^ i :=
    Finset.single_le_sum (f := fun i ↦ x ^ i)
      (fun _ _ ↦ pow_nonneg hx_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self α))
  have htail_nonneg : 0 ≤ ∑ j ∈ Finset.range β, x ^ (j + 1) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx_nonneg _
  have hsum_add : ∑ k ∈ Finset.range (α + β + 1), x ^ k =
      (∑ i ∈ Finset.range (α + 1), x ^ i) +
        x ^ α * ∑ j ∈ Finset.range β, x ^ (j + 1) := by
    rw [show α + β + 1 = (α + 1) + β by omega, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_add, show α + 1 + j = α + (j + 1) by omega]
  rw [hsum_add, hsplit_beta, mul_add, mul_one]
  gcongr

/-- Prime-power scaling lower bound for `sigmaReal s` for every `s : ℝ`:
`((p ^ α : ℕ) : ℝ) ^ s * sigmaReal s (p ^ β) ≤ sigmaReal s (p ^ (α + β))`. -/
theorem rpow_mul_sigmaReal_prime_pow_le (s : ℝ) {p : ℕ} (hp : p.Prime) (α β : ℕ) :
    ((p ^ α : ℕ) : ℝ) ^ s * sigmaReal s (p ^ β) ≤ sigmaReal s (p ^ (α + β)) := by
  rw [sigmaReal_prime_pow_eq_geom_sum s hp, sigmaReal_prime_pow_eq_geom_sum s hp]
  set x : ℝ := (p : ℝ) ^ s
  have hx_nonneg : 0 ≤ x := by positivity
  have hpow : ((p ^ α : ℕ) : ℝ) ^ s = x ^ α := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
      mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  rw [hpow, Finset.mul_sum]
  have heq : ∑ j ∈ Finset.range (β + 1), x ^ α * x ^ j =
      ∑ j ∈ Finset.range (β + 1), x ^ (α + j) :=
    Finset.sum_congr rfl fun j _ ↦ (pow_add x α j).symm
  rw [heq]
  conv_rhs => rw [show α + β + 1 = α + (β + 1) by omega, Finset.sum_range_add]
  have hpref_nonneg : 0 ≤ ∑ i ∈ Finset.range α, x ^ i :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx_nonneg _
  linarith

/-- Global submultiplicativity of `sigmaReal s` for all `s : ℝ` and `m, n : ℕ`:
`sigmaReal s (m * n) ≤ sigmaReal s m * sigmaReal s n`. -/
theorem sigmaReal_mul_le_mul (s : ℝ) (m n : ℕ) :
    sigmaReal s (m * n) ≤ sigmaReal s m * sigmaReal s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  set S : Finset ℕ := m.primeFactors ∪ n.primeFactors
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [sigmaReal_eq_prod_of_primeFactors_subset s hmn (by rw [Nat.primeFactors_mul hm hn]),
    sigmaReal_eq_prod_of_primeFactors_subset s hm Finset.subset_union_left,
    sigmaReal_eq_prod_of_primeFactors_subset s hn Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sigmaReal_nonneg s _) fun p hp ↦ ?_
  have hp_pr : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  rw [Nat.factorization_mul hm hn, add_apply]
  exact sigmaReal_prime_pow_add_le s hp_pr _ _

/-- Global scaling lower bound for `sigmaReal s` for all `s : ℝ` and nonzero `m, n : ℕ`:
`(m : ℝ) ^ s * sigmaReal s n ≤ sigmaReal s (m * n)`. -/
theorem rpow_mul_sigmaReal_le_sigmaReal_mul (s : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m : ℝ) ^ s * sigmaReal s n ≤ sigmaReal s (m * n) := by
  rw [sigmaReal_def, sigmaReal_def, Finset.mul_sum]
  have hinj : Function.Injective (fun d : ℕ ↦ m * d) := mul_right_injective₀ hm
  have hsub : n.divisors.map ⟨(m * ·), hinj⟩ ⊆ (m * n).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hd), mul_ne_zero hm hn⟩
  have hmap : ∑ x ∈ n.divisors.map ⟨(m * ·), hinj⟩, (x : ℝ) ^ s =
      ∑ d ∈ n.divisors, ((m * d : ℕ) : ℝ) ^ s := by
    rw [Finset.sum_map]
    rfl
  calc ∑ d ∈ n.divisors, (m : ℝ) ^ s * (d : ℝ) ^ s
      = ∑ d ∈ n.divisors, ((m * d : ℕ) : ℝ) ^ s := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg d)]
    _ = ∑ x ∈ n.divisors.map ⟨(m * ·), hinj⟩, (x : ℝ) ^ s := hmap.symm
    _ ≤ ∑ x ∈ (m * n).divisors, (x : ℝ) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

end Submultiplicativity

/-! ### Euler Product and Zeta Comparison Bounds -/

section EulerAndZeta

/-- Euler-product lower bound for `sigmaReal (-s) n` for all `s : ℝ` and `n ≠ 0`:
`∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (-s)) ≤ sigmaReal (-s) n`. -/
theorem prod_primeFactors_one_add_rpow_neg_le_sigmaReal_neg (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (-s)) ≤ sigmaReal (-s) n := by
  rw [sigmaReal_eq_prod_of_primeFactors_subset (-s) hn Finset.Subset.rfl]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have ha_pos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  rw [sigmaReal_prime_pow_eq_geom_sum (-s) hp_pr]
  have hsub : Finset.range 2 ⊆ Finset.range (n.factorization p + 1) :=
    Finset.range_mono (by omega)
  calc 1 + (p : ℝ) ^ (-s)
      = ∑ i ∈ Finset.range 2, ((p : ℝ) ^ (-s)) ^ i := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    _ ≤ ∑ i ∈ Finset.range (n.factorization p + 1), ((p : ℝ) ^ (-s)) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

/-- Euler-product lower bound for `sigmaReal s n / (n : ℝ) ^ s` for all `s : ℝ` and `n ≠ 0`. -/
theorem prod_primeFactors_one_add_rpow_neg_le_sigmaReal_div (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (-s)) ≤ sigmaReal s n / (n : ℝ) ^ s := by
  rw [sigmaReal_div_rpow_eq_sigmaReal_neg s hn]
  exact prod_primeFactors_one_add_rpow_neg_le_sigmaReal_neg s hn

/-- Divisor-count upper bound for `0 ≤ s` and `n ≠ 0`:
`sigmaReal s n / (n : ℝ) ^ s ≤ (n.divisors.card : ℝ)`. -/
theorem sigmaReal_div_rpow_le_card_divisors {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : n ≠ 0) :
    sigmaReal s n / (n : ℝ) ^ s ≤ (n.divisors.card : ℝ) := by
  rw [sigmaReal_div_rpow_eq_sigmaReal_neg s hn, ← sigmaReal_zero_right]
  exact sigmaReal_mono_left (neg_nonpos.mpr hs) n

/-- Zeta upper bound for `sigmaReal (-s) n` when `1 < s`:
`sigmaReal (-s) n ≤ (riemannZeta (s : ℂ)).re`. -/
theorem sigmaReal_neg_le_re_riemannZeta {s : ℝ} (hs : 1 < s) (n : ℕ) :
    sigmaReal (-s) n ≤ (riemannZeta (s : ℂ)).re := by
  have hsum := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs
  rw [sigmaReal_def, ← hsum.tsum_eq]
  exact hsum.summable.sum_le_tsum n.divisors fun _ _ ↦ by positivity

/-- Zeta upper bound for `sigmaReal s n / (n : ℝ) ^ s` when `1 < s` and `n ≠ 0`. -/
theorem sigmaReal_div_rpow_le_re_riemannZeta {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : n ≠ 0) :
    sigmaReal s n / (n : ℝ) ^ s ≤ (riemannZeta (s : ℂ)).re := by
  rw [sigmaReal_div_rpow_eq_sigmaReal_neg s hn]
  exact sigmaReal_neg_le_re_riemannZeta hs n

/-- For all `s : ℝ` and `n ≠ 0`, `1 ≤ sigmaReal s n / (n : ℝ) ^ s`. -/
theorem one_le_sigmaReal_div_rpow (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    1 ≤ sigmaReal s n / (n : ℝ) ^ s := by
  rw [sigmaReal_div_rpow_eq_sigmaReal_neg s hn]
  exact one_le_sigmaReal (-s) hn

/-- For all `s : ℝ` and `1 < n`, `1 < sigmaReal s n / (n : ℝ) ^ s`. -/
theorem one_lt_sigmaReal_div_rpow (s : ℝ) {n : ℕ} (hn : 1 < n) :
    1 < sigmaReal s n / (n : ℝ) ^ s := by
  rw [sigmaReal_div_rpow_eq_sigmaReal_neg s (by omega)]
  exact one_lt_sigmaReal (-s) hn

end EulerAndZeta

/-! ### Finite Prime-Support Abundancy Upper Bound -/

section FinitePrimeSupport

private lemma abundancyEulerProd_le_prod_of_small_primes {T : Finset ℕ} {P₀ m : ℕ}
    (hP₀ : 2 ≤ P₀) (hT : ∀ p ∈ T, p.Prime ∧ p < P₀) (hm0 : m ≠ 0)
    (hm_small : ∀ p ∈ m.primeFactors, p < P₀ → p ∈ T) (hm_lt : m < (∏ p ∈ T, p) * P₀) :
    m.abundancyEulerProd ≤ ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) := by
  let A : Finset ℕ := m.primeFactors ∩ T
  let U : Finset ℕ := T \ m.primeFactors
  let V : Finset ℕ := m.primeFactors \ T
  have hm_prod : m = (∏ p ∈ A, p ^ m.factorization p) * (∏ q ∈ V, q ^ m.factorization q) := by
    have hm_self : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
    exact hm_self.symm.trans
      (Finset.prod_inter_mul_prod_sdiff m.primeFactors T (fun p ↦ p ^ m.factorization p)).symm
  have hT_prod : ∏ p ∈ T, p = (∏ p ∈ A, p) * (∏ p ∈ U, p) := by
    rw [← Finset.prod_inter_mul_prod_sdiff T m.primeFactors (fun p ↦ p), Finset.inter_comm]
  have hA_le : ∏ p ∈ A, p ≤ ∏ p ∈ A, p ^ m.factorization p := by
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_inter.mp hp).1
    have ha_pos : 1 ≤ m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp_mem))
    exact Nat.le_self_pow (by omega) p
  have hV_lt_U : ∏ q ∈ V, q ^ m.factorization q < (∏ p ∈ U, p) * P₀ := by
    have h1 : (∏ p ∈ A, p) * (∏ q ∈ V, q ^ m.factorization q) ≤ m := by
      conv_rhs => rw [hm_prod]
      exact Nat.mul_le_mul_right _ hA_le
    have h2 : m < (∏ p ∈ A, p) * ((∏ p ∈ U, p) * P₀) := by
      rwa [hT_prod, mul_assoc] at hm_lt
    exact Nat.lt_of_mul_lt_mul_left (h1.trans_lt h2)
  have hP₀_pow_le_V : P₀ ^ V.card ≤ ∏ q ∈ V, q ^ m.factorization q := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun q hq ↦ ?_
    obtain ⟨hq_mem, hq_not⟩ := Finset.mem_sdiff.mp hq
    have hq_ge : P₀ ≤ q := by
      by_contra! hlt
      exact hq_not (hm_small q hq_mem hlt)
    have hq_exp : 1 ≤ m.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hq_mem))
    exact hq_ge.trans (Nat.le_self_pow (by omega) q)
  have hU_le_P₀_pow : ∏ p ∈ U, p ≤ P₀ ^ U.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun p hp ↦ (hT p (Finset.mem_sdiff.mp hp).1).2.le
  have hcard : V.card ≤ U.card := by
    have hpow_lt : P₀ ^ V.card < P₀ ^ (U.card + 1) := by
      calc P₀ ^ V.card
          ≤ ∏ q ∈ V, q ^ m.factorization q := hP₀_pow_le_V
        _ < (∏ p ∈ U, p) * P₀ := hV_lt_U
        _ ≤ P₀ ^ U.card * P₀ := Nat.mul_le_mul_right P₀ hU_le_P₀_pow
        _ = P₀ ^ (U.card + 1) := (pow_succ P₀ U.card).symm
    have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < P₀)).mp hpow_lt
    omega
  let f : ℕ → ℝ := fun p ↦ (p : ℝ) / ((p : ℝ) - 1)
  have hf_one_lt_P₀ : 1 < f P₀ := by
    have hP₀_r : (2 : ℝ) ≤ (P₀ : ℝ) := Nat.ofNat_le_cast.mpr hP₀
    rw [show f P₀ = (P₀ : ℝ) / ((P₀ : ℝ) - 1) from rfl, one_lt_div (by linarith)]
    linarith
  have hV_le_U_real : ∏ q ∈ V, f q ≤ ∏ p ∈ U, f p := by
    calc ∏ q ∈ V, f q
        ≤ ∏ _q ∈ V, f P₀ := by
          refine Finset.prod_le_prod₀ (fun q hq ↦ ?_) fun q hq ↦ ?_
          · have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
            exact zero_le_one.trans (Nat.one_lt_prime_div_pred hq_pr).le
          · obtain ⟨hq_mem, hq_not⟩ := Finset.mem_sdiff.mp hq
            have hq_ge : P₀ ≤ q := by
              by_contra! hlt
              exact hq_not (hm_small q hq_mem hlt)
            exact Nat.nat_div_pred_le hP₀ hq_ge
      _ = (f P₀) ^ V.card := Finset.prod_const _
      _ ≤ (f P₀) ^ U.card := pow_le_pow_right₀ hf_one_lt_P₀.le hcard
      _ = ∏ _p ∈ U, f P₀ := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ U, f p := by
          refine Finset.prod_le_prod₀
            (fun _ _ ↦ zero_le_one.trans hf_one_lt_P₀.le) fun p hp ↦ ?_
          have hp_spec := hT p (Finset.mem_sdiff.mp hp).1
          exact Nat.nat_div_pred_le hp_spec.1.two_le hp_spec.2.le
  have hA_nonneg_real : 0 ≤ ∏ p ∈ A, f p :=
    Finset.prod_nonneg fun p hp ↦
      zero_le_one.trans
        (Nat.one_lt_prime_div_pred (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)).le
  rw [Nat.abundancyEulerProd_def]
  calc ∏ p ∈ m.primeFactors, f p
      = (∏ p ∈ A, f p) * (∏ q ∈ V, f q) :=
        (Finset.prod_inter_mul_prod_sdiff m.primeFactors T f).symm
    _ ≤ (∏ p ∈ A, f p) * (∏ p ∈ U, f p) :=
        mul_le_mul_of_nonneg_left hV_le_U_real hA_nonneg_real
    _ = ∏ p ∈ T, f p := by
        rw [← Finset.prod_inter_mul_prod_sdiff T m.primeFactors f, Finset.inter_comm]

/-- Finite prime-support abundancy upper bound: if every prime factor of `m` below `P₀` lies in
a finite set `T` of primes below `P₀` and `m < (∏ p ∈ T, p) * P₀`, then
`(Nat.abundancyIndex m : ℝ) ≤ ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1)`. -/
theorem abundancyIndex_le_prod_of_small_primes {T : Finset ℕ} {P₀ m : ℕ}
    (hP₀ : 2 ≤ P₀) (hT : ∀ p ∈ T, p.Prime ∧ p < P₀) (hm0 : m ≠ 0)
    (hm_small : ∀ p ∈ m.primeFactors, p < P₀ → p ∈ T) (hm_lt : m < (∏ p ∈ T, p) * P₀) :
    (Nat.abundancyIndex m : ℝ) ≤ ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) :=
  (Nat.abundancyIndex_le_abundancyEulerProd m).trans
    (abundancyEulerProd_le_prod_of_small_primes hP₀ hT hm0 hm_small hm_lt)

/-- Strict finite prime-support abundancy upper bound when `2 ≤ m`. -/
theorem abundancyIndex_lt_prod_of_small_primes {T : Finset ℕ} {P₀ m : ℕ}
    (hP₀ : 2 ≤ P₀) (hT : ∀ p ∈ T, p.Prime ∧ p < P₀) (hm2 : 2 ≤ m)
    (hm_small : ∀ p ∈ m.primeFactors, p < P₀ → p ∈ T) (hm_lt : m < (∏ p ∈ T, p) * P₀) :
    (Nat.abundancyIndex m : ℝ) < ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) :=
  (Nat.abundancyIndex_lt_abundancyEulerProd_of_two_le hm2).trans_le
    (abundancyEulerProd_le_prod_of_small_primes hP₀ hT (by omega) hm_small hm_lt)

/-- Finite prime-support upper bound for `(σ 1 m : ℝ) / (m : ℝ)`. -/
theorem sigma_one_div_le_prod_of_small_primes {T : Finset ℕ} {P₀ m : ℕ}
    (hP₀ : 2 ≤ P₀) (hT : ∀ p ∈ T, p.Prime ∧ p < P₀) (hm0 : m ≠ 0)
    (hm_small : ∀ p ∈ m.primeFactors, p < P₀ → p ∈ T) (hm_lt : m < (∏ p ∈ T, p) * P₀) :
    (σ 1 m : ℝ) / (m : ℝ) ≤ ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) := by
  have heq : (σ 1 m : ℝ) / (m : ℝ) = (Nat.abundancyIndex m : ℝ) := by
    rw [Nat.abundancyIndex_eq_sigma_one_div]
    push_cast
    rfl
  rw [heq]
  exact abundancyIndex_le_prod_of_small_primes hP₀ hT hm0 hm_small hm_lt

/-- Strict finite prime-support upper bound for `(σ 1 m : ℝ) / (m : ℝ)` when `2 ≤ m`. -/
theorem sigma_one_div_lt_prod_of_small_primes {T : Finset ℕ} {P₀ m : ℕ}
    (hP₀ : 2 ≤ P₀) (hT : ∀ p ∈ T, p.Prime ∧ p < P₀) (hm2 : 2 ≤ m)
    (hm_small : ∀ p ∈ m.primeFactors, p < P₀ → p ∈ T) (hm_lt : m < (∏ p ∈ T, p) * P₀) :
    (σ 1 m : ℝ) / (m : ℝ) < ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) := by
  have heq : (σ 1 m : ℝ) / (m : ℝ) = (Nat.abundancyIndex m : ℝ) := by
    rw [Nat.abundancyIndex_eq_sigma_one_div]
    push_cast
    rfl
  rw [heq]
  exact abundancyIndex_lt_prod_of_small_primes hP₀ hT hm2 hm_small hm_lt

end FinitePrimeSupport

/-! ### Concrete Witnesses -/

section Witnesses

/-- Evaluation at the first perfect number `6`: `sigmaReal (-1) 6 = 2`. -/
theorem sigmaReal_six_neg_one : sigmaReal (-1) 6 = 2 := by
  rw [sigmaReal_neg_one_eq_reciprocalDivisorSum, Nat.reciprocalDivisorSum_six]

/-- Strictness witness for `sigmaReal_mul_le_mul` at `m = 2`, `n = 2` for every `s : ℝ`:
`sigmaReal s (2 * 2) < sigmaReal s 2 * sigmaReal s 2`. -/
theorem sigmaReal_mul_le_mul_strict_witness (s : ℝ) :
    sigmaReal s (2 * 2) < sigmaReal s 2 * sigmaReal s 2 := by
  rw [show (2 * 2 : ℕ) = 2 ^ 2 by decide,
    sigmaReal_prime_pow_eq_geom_sum s Nat.prime_two 2,
    sigmaReal_prime s Nat.prime_two]
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  nlinarith

/-- Strictness witness for `rpow_mul_sigmaReal_le_sigmaReal_mul` at `m = 2`, `n = 2` for every
`s : ℝ`: `(2 : ℝ) ^ s * sigmaReal s 2 < sigmaReal s (2 * 2)`. -/
theorem rpow_mul_sigmaReal_strict_witness (s : ℝ) :
    (2 : ℝ) ^ s * sigmaReal s 2 < sigmaReal s (2 * 2) := by
  rw [show (2 * 2 : ℕ) = 2 ^ 2 by decide,
    sigmaReal_prime_pow_eq_geom_sum s Nat.prime_two 2,
    sigmaReal_prime s Nat.prime_two]
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one]
  nlinarith

/-- Concrete witness for `sigma_one_div_lt_prod_of_small_primes` with `T = {2, 3}`, `P₀ = 5`,
and `m = 12`: `(σ 1 12 : ℝ) / 12 = 7 / 3 < 3 = ∏ p ∈ ({2, 3} : Finset ℕ), p / (p - 1)`. -/
theorem sigma_one_div_twelve_lt_prod_two_three :
    (σ 1 12 : ℝ) / (12 : ℝ) = 7 / 3 ∧
      (σ 1 12 : ℝ) / (12 : ℝ) < ∏ p ∈ ({2, 3} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1) := by
  have hsig : σ 1 12 = 28 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide
  have hval : (σ 1 12 : ℝ) / (12 : ℝ) = 7 / 3 := by
    rw [hsig]
    norm_num
  have hlt : (σ 1 12 : ℝ) / (12 : ℝ) < ∏ p ∈ ({2, 3} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1) := by
    refine sigma_one_div_lt_prod_of_small_primes (T := {2, 3}) (P₀ := 5) (m := 12)
      (by decide) ?_ (by decide) ?_ (by decide)
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> refine ⟨by decide, by decide⟩
    · intro p hp hp_lt
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_lt5 : p < 5 := hp_lt
      interval_cases p
      · exact absurd hp_pr (by decide)
      · exact absurd hp_pr (by decide)
      · decide
      · decide
      · exact absurd hp_pr (by decide)
  exact ⟨hval, hlt⟩

end Witnesses

end ArithmeticFunction

/-! ### Bounds and Asymptotics for Re(ζ(s)) on (1, ∞) -/

namespace Real

section ZetaBounds

/-- For every real `s > 1`, `1 < (riemannZeta (s : ℂ)).re`. -/
theorem one_lt_re_riemannZeta {s : ℝ} (hs : 1 < s) : 1 < (riemannZeta (s : ℂ)).re := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hle : ∑ n ∈ ({0, 1} : Finset ℕ), ((n : ℝ) + 1) ^ (-s) ≤ (riemannZeta (s : ℂ)).re := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum {0, 1} fun _ _ ↦ by positivity
  have hpair : ∑ n ∈ ({0, 1} : Finset ℕ), ((n : ℝ) + 1) ^ (-s) = 1 + (2 : ℝ) ^ (-s) := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-s) := by positivity
  linarith

/-- On `Set.Ioi 1`, the function `s ↦ (riemannZeta (s : ℂ)).re` is strictly antitone. -/
theorem strictAntiOn_re_riemannZeta :
    StrictAntiOn (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) (Set.Ioi 1) := by
  intro s₁ hs₁ s₂ hs₂ hs
  have hs₁' : 1 < s₁ := hs₁
  have hs₂' : 1 < s₂ := hs₂
  have hsum₁ := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs₁'
  have hsum₂ := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs₂'
  dsimp only
  rw [← hsum₁.tsum_eq, ← hsum₂.tsum_eq]
  refine hsum₂.summable.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hsum₁.summable
  · have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le hge (by linarith)
  · simp only [Nat.cast_one, one_add_one_eq_two]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)

private lemma sum_add_rpow_neg_le_div {x₀ s : ℝ} (hx₀ : 1 ≤ x₀) (hs : 1 < s) (N : ℕ) :
    ∑ i ∈ Finset.range N, (x₀ + ↑(i + 1)) ^ (-s) ≤ x₀ ^ (1 - s) / (s - 1) := by
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀
  have hs_sub_pos : 0 < s - 1 := sub_pos.mpr hs
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-s)) (Set.Icc x₀ (x₀ + N)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hx₀_pos.trans_le hx.1) hxy (by linarith)
  have hint_le : ∑ i ∈ Finset.range N, (x₀ + ↑(i + 1)) ^ (-s) ≤
      ∫ x in x₀..(x₀ + N), x ^ (-s) :=
    hanti.sum_le_integral
  have hzero_notMem : (0 : ℝ) ∉ Set.uIcc x₀ (x₀ + N) := by
    rw [Set.uIcc_of_le (by simp)]
    intro h0
    linarith [h0.1]
  have hint_eq : ∫ x in x₀..(x₀ + N), x ^ (-s) =
      (x₀ ^ (1 - s) - (x₀ + N) ^ (1 - s)) / (s - 1) := by
    rw [integral_rpow (Or.inr ⟨by linarith, hzero_notMem⟩)]
    have h1s_eq : -s + 1 = -(s - 1) := by ring
    have h1s_eq' : 1 - s = -(s - 1) := by ring
    rw [h1s_eq, h1s_eq', div_neg]
    ring
  have hterm_nonneg : 0 ≤ (x₀ + N) ^ (1 - s) := Real.rpow_nonneg (by positivity) _
  calc ∑ i ∈ Finset.range N, (x₀ + ↑(i + 1)) ^ (-s)
      ≤ ∫ x in x₀..(x₀ + N), x ^ (-s) := hint_le
    _ = (x₀ ^ (1 - s) - (x₀ + N) ^ (1 - s)) / (s - 1) := hint_eq
    _ ≤ x₀ ^ (1 - s) / (s - 1) := by
        gcongr
        linarith

/-- Integral-test upper bound for `s > 1`: `(riemannZeta (s : ℂ)).re ≤ s / (s - 1)`. -/
theorem re_riemannZeta_le_div_sub_one {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re ≤ s / (s - 1) := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have htend := hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  have hsplit : ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) ^ (-s) =
      1 + ∑ i ∈ Finset.range N, ((1 : ℝ) + ↑(i + 1)) ^ (-s) := by
    rw [show N + 1 = 1 + N by omega, Finset.sum_range_add, Finset.sum_range_one]
    have h0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
    rw [h0, one_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  have hbound := sum_add_rpow_neg_le_div le_rfl hs N
  rw [one_rpow] at hbound
  have hs_sub_ne : s - 1 ≠ 0 := (sub_pos.mpr hs).ne'
  calc ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) ^ (-s)
      = 1 + ∑ i ∈ Finset.range N, ((1 : ℝ) + ↑(i + 1)) ^ (-s) := hsplit
    _ ≤ 1 + 1 / (s - 1) := by linarith
    _ = s / (s - 1) := by field_simp; ring

/-- Sharper integral-test upper bound for `s > 1`:
`(riemannZeta (s : ℂ)).re ≤ 1 + (2 : ℝ) ^ (-s) + (2 : ℝ) ^ (1 - s) / (s - 1)`. -/
theorem re_riemannZeta_le_one_add_two_rpow_add {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re ≤ 1 + (2 : ℝ) ^ (-s) + (2 : ℝ) ^ (1 - s) / (s - 1) := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have htend := hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 2)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  have hsplit : ∑ i ∈ Finset.range (N + 2), ((i : ℝ) + 1) ^ (-s) =
      1 + (2 : ℝ) ^ (-s) + ∑ i ∈ Finset.range N, ((2 : ℝ) + ↑(i + 1)) ^ (-s) := by
    rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
    have hhead : ∑ i ∈ Finset.range 2, ((i : ℝ) + 1) ^ (-s) = 1 + (2 : ℝ) ^ (-s) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hhead]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  have hbound := sum_add_rpow_neg_le_div (x₀ := 2) (by norm_num) hs N
  linarith

/-- As `s → +∞`, `(riemannZeta (s : ℂ)).re` converges to `1`. -/
theorem tendsto_re_riemannZeta_atTop :
    Filter.Tendsto (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) Filter.atTop (nhds 1) := by
  have htwo_neg : Filter.Tendsto (fun s : ℝ ↦ (2 : ℝ) ^ (-s)) Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun s : ℝ ↦ (2 : ℝ) ^ s) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) one_lt_two
    have hinv := tendsto_inv_atTop_zero.comp hbase
    refine hinv.congr fun s ↦ ?_
    simp [Function.comp_apply, Real.rpow_neg zero_le_two]
  have hupper_tend :
      Filter.Tendsto (fun s : ℝ ↦ 1 + 3 * (2 : ℝ) ^ (-s)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (htwo_neg.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with s hs
    exact (one_lt_re_riemannZeta hs).le
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with s hs
    have hs1 : 1 < s := by linarith
    have hbound := re_riemannZeta_le_one_add_two_rpow_add hs1
    have hsub : 1 ≤ s - 1 := by linarith
    have h2_1s : (2 : ℝ) ^ (1 - s) = 2 * (2 : ℝ) ^ (-s) := by
      rw [show (1 - s : ℝ) = 1 + (-s) by ring, Real.rpow_add two_pos, Real.rpow_one]
    have hdiv_le : (2 : ℝ) ^ (1 - s) / (s - 1) ≤ 2 * (2 : ℝ) ^ (-s) := by
      rw [h2_1s]
      exact div_le_self (by positivity) hsub
    linarith

/-- Concrete witness at `s = 2`: `1 < (riemannZeta (2 : ℂ)).re ≤ 7 / 4`. -/
theorem re_riemannZeta_two_bounds :
    1 < (riemannZeta (2 : ℂ)).re ∧ (riemannZeta (2 : ℂ)).re ≤ 7 / 4 := by
  have hlt : 1 < (riemannZeta (2 : ℂ)).re := by
    simpa using one_lt_re_riemannZeta (s := 2) (by norm_num)
  have hle : (riemannZeta (2 : ℂ)).re ≤ 7 / 4 := by
    have h := re_riemannZeta_le_one_add_two_rpow_add (s := 2) (by norm_num)
    have hnum : (1 : ℝ) + (2 : ℝ) ^ (-(2 : ℝ)) + (2 : ℝ) ^ (1 - (2 : ℝ)) / (2 - 1) = 7 / 4 := by
      rw [show -(2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        show (1 - (2 : ℝ)) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    simp only [Complex.ofReal_ofNat] at h
    linarith
  exact ⟨hlt, hle⟩

end ZetaBounds

end Real
