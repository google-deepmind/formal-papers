module

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre

import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Binomial and Expanded Rodrigues Identities for Legendre Polynomials

This module establishes explicit binomial and expanded Rodrigues representations for the classical
Legendre polynomials `PaperLib.Polynomial.legendre n ∈ ℚ[X]`, building on
`PaperLib.Analysis.OrthogonalPolynomials.Legendre`:

- the hypergeometric binomial sum formula
  $P_n(X) = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k} \bigl(\frac{X - 1}{2}\bigr)^k$
  in `ℚ[X]` and its evaluations in `ℚ` and in arbitrary commutative `ℚ`-algebras and `ℚ`-algebra
  fields;
- the symmetric squared-binomial Rodrigues identity
  $2^n P_n(X) = \sum_{k=0}^n \binom{n}{k}^2 (X - 1)^k (X + 1)^{n-k}$
  and its `ℚ`- and `ℚ`-algebra evaluations;
- the expanded alternating Rodrigues sum
  $2^n P_n(X) = \sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n}{k}\binom{2n - 2k}{n} X^{n-2k}$
  together with explicit coefficient formulas for `C (2 ^ n : ℚ) * legendre n` split by parity.

## Main declarations

- Hypergeometric binomial expansion: `PaperLib.Polynomial.legendre_eq_sum_choose_mul`,
  `PaperLib.Polynomial.legendre_eval_eq_sum_choose_mul`,
  `PaperLib.Polynomial.aeval_legendre_eq_sum_choose_mul`,
  `PaperLib.Polynomial.aeval_legendre_eq_sum_choose_mul_div`.
- Squared-binomial Rodrigues identity: `PaperLib.Polynomial.two_pow_mul_legendre_eq_sum_choose_sq`,
  `PaperLib.Polynomial.legendre_eq_sum_choose_sq`,
  `PaperLib.Polynomial.two_pow_mul_legendre_eval_eq_sum_choose_sq`,
  `PaperLib.Polynomial.legendre_eval_eq_sum_choose_sq`,
  `PaperLib.Polynomial.aeval_legendre_eq_sum_choose_sq`,
  `PaperLib.Polynomial.aeval_legendre_eq_sum_choose_sq_div`.
- Expanded alternating Rodrigues sum and coefficients:
  `PaperLib.Polynomial.two_pow_mul_legendre_eq_sum_rodrigues`,
  `PaperLib.Polynomial.legendre_eq_sum_rodrigues`,
  `PaperLib.Polynomial.two_pow_mul_legendre_eval_eq_sum_rodrigues`,
  `PaperLib.Polynomial.legendre_eval_eq_sum_rodrigues`,
  `PaperLib.Polynomial.aeval_legendre_eq_sum_rodrigues`,
  `PaperLib.Polynomial.aeval_legendre_eq_sum_rodrigues_div`,
  `PaperLib.Polynomial.coeff_two_pow_mul_legendre`,
  `PaperLib.Polynomial.coeff_two_pow_mul_legendre_even_even`,
  `PaperLib.Polynomial.coeff_two_pow_mul_legendre_even_odd`,
  `PaperLib.Polynomial.coeff_two_pow_mul_legendre_odd_odd`,
  `PaperLib.Polynomial.coeff_two_pow_mul_legendre_odd_even`.

## References

* Max A. Alekseyev, Tewodros Amdeberhan, Jeffrey Shallit, Ingrid Vukusic, *On the $p$-adic
  valuations of values of Legendre polynomials*, arXiv:2505.08935 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Polynomial
namespace PaperLib.Polynomial

open scoped Nat

section HypergeometricBinomial

/-- Binomial hypergeometric expansion of `legendre n` in `ℚ[X]`:
`Pₙ(X) = ∑ k ∈ range (n + 1), C (n.choose k * (n + k).choose k) * ((1 / 2) * (X - 1)) ^ k`. -/
theorem legendre_eq_sum_choose_mul (n : ℕ) :
    legendre n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k * (n + k).choose k : ℚ)) * (C (1 / 2 : ℚ) * (X - 1)) ^ k := by
  rw [legendre_def, shiftedLegendre, Polynomial.map_sum, sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, mul_comp, C_comp, pow_comp,
    X_comp]
  have hch : (n + k).choose n = (n + k).choose k := by
    simpa [Nat.add_sub_cancel] using (Nat.choose_symm (Nat.le_add_left k n))
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, hch]
  rw [show (-1 : ℚ) ^ k * (n.choose k : ℚ) * ((n + k).choose k : ℚ) =
      ((n.choose k : ℚ) * ((n + k).choose k : ℚ)) * (-1 : ℚ) ^ k by ring,
    C_mul, C_pow, C_neg, C_1, mul_assoc, ← mul_pow,
    show (-1 : ℚ[X]) * (C (1 / 2 : ℚ) * (1 - X)) = C (1 / 2 : ℚ) * (X - 1) by ring]

/-- Binomial hypergeometric expansion of `legendre n` evaluated at `x : ℚ`:
`Pₙ(x) = ∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose k * ((x - 1) / 2) ^ k`. -/
theorem legendre_eval_eq_sum_choose_mul (n : ℕ) (x : ℚ) :
    (legendre n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k * (n + k).choose k : ℚ) * ((x - 1) / 2) ^ k := by
  have h := congrArg (eval x) (legendre_eq_sum_choose_mul n)
  rw [eval_finsetSum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  ring

/-- Binomial hypergeometric expansion of `legendre n` evaluated via `aeval` in any commutative
`ℚ`-algebra `R`. -/
theorem aeval_legendre_eq_sum_choose_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    aeval x (legendre n) =
      ∑ k ∈ Finset.range (n + 1),
        (((n.choose k * (n + k).choose k : ℕ) : R) *
          (algebraMap ℚ R (1 / 2 : ℚ) * (x - 1)) ^ k) := by
  have h := congrArg (aeval x) (legendre_eq_sum_choose_mul n)
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [map_mul, aeval_C, map_pow, map_sub, aeval_X, map_one, map_natCast, Nat.cast_mul]

/-- Binomial hypergeometric expansion of `legendre n` evaluated via `aeval` in any `ℚ`-algebra
field `K`. -/
theorem aeval_legendre_eq_sum_choose_mul_div {K : Type*} [Field K] [Algebra ℚ K]
    (n : ℕ) (x : K) :
    aeval x (legendre n) =
      ∑ k ∈ Finset.range (n + 1),
        (((n.choose k * (n + k).choose k : ℕ) : K) * ((x - 1) / 2) ^ k) := by
  rw [aeval_legendre_eq_sum_choose_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_div₀, map_one, map_ofNat, one_div, inv_mul_eq_div]

end HypergeometricBinomial

section SquaredBinomialRodrigues

private lemma choose_mul_descFactorial_mul_descFactorial {n k : ℕ} (hk : k ≤ n) :
    n.choose k * (n.descFactorial (n - k) * n.descFactorial k) = n ! * n.choose k ^ 2 := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_symm hk]
  have hchoose := Nat.choose_mul_factorial_mul_factorial hk
  calc
    n.choose k * ((n - k)! * n.choose k * (k ! * n.choose k))
      = (n.choose k * k ! * (n - k)!) * (n.choose k * n.choose k) := by ring
    _ = n ! * n.choose k ^ 2 := by rw [hchoose, sq]

/-- Symmetric squared-binomial Rodrigues identity for `2ⁿ Pₙ(X)` in `ℚ[X]`:
`2ⁿ Pₙ(X) = ∑ k ∈ range (n + 1), C ((n.choose k) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k)`. -/
theorem two_pow_mul_legendre_eq_sum_choose_sq (n : ℕ) :
    C (2 ^ n : ℚ) * legendre n =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k) := by
  have hrod := rodrigues_legendre n
  have hfac : (X ^ 2 - 1 : ℚ[X]) ^ n = (X - 1) ^ n * (X + 1) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [hfac, iterate_derivative_mul] at hrod
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          n.choose k • (derivative^[n - k] ((X - 1 : ℚ[X]) ^ n) *
            derivative^[k] ((X + 1 : ℚ[X]) ^ n)) =
        C (n ! : ℚ) *
          ∑ k ∈ Finset.range (n + 1),
            C ((n.choose k : ℚ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (1 : ℚ[X]) = C 1 from C_1.symm, iterate_derivative_X_sub_pow,
      iterate_derivative_X_add_pow, Nat.sub_sub_self hkn]
    simp only [C_1, nsmul_eq_mul]
    have hnat : (n.choose k : ℚ) * ((n.descFactorial (n - k) : ℚ) * (n.descFactorial k : ℚ)) =
        (n ! : ℚ) * (n.choose k : ℚ) ^ 2 := by
      exact_mod_cast choose_mul_descFactorial_mul_descFactorial hkn
    have hrew :
        (n.choose k : ℚ[X]) *
            ((n.descFactorial (n - k) : ℚ[X]) * (X - 1) ^ k *
              ((n.descFactorial k : ℚ[X]) * (X + 1) ^ (n - k))) =
          C ((n.choose k : ℚ) * ((n.descFactorial (n - k) : ℚ) * (n.descFactorial k : ℚ))) *
            ((X - 1) ^ k * (X + 1) ^ (n - k)) := by
      simp only [map_mul, map_natCast]; ring
    rw [hrew, hnat, C_mul, C_pow]
    ring
  rw [hsum, show C (2 ^ n * (n ! : ℚ)) * legendre n =
      C (n ! : ℚ) * (C (2 ^ n : ℚ) * legendre n) by rw [C_mul]; ring] at hrod
  exact mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hrod

/-- Divided symmetric squared-binomial Rodrigues identity for `Pₙ(X)` in `ℚ[X]`:
`Pₙ(X) = (2ⁿ)⁻¹ * ∑ k ∈ range (n + 1), C ((n.choose k) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k)`. -/
theorem legendre_eq_sum_choose_sq (n : ℕ) :
    legendre n =
      C ((2 ^ n : ℚ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k) := by
  have hne : (2 ^ n : ℚ) ≠ 0 := by positivity
  rw [← two_pow_mul_legendre_eq_sum_choose_sq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1,
    one_mul]

/-- Symmetric squared-binomial Rodrigues evaluation of `2ⁿ Pₙ(x)` at `x : ℚ`. -/
theorem two_pow_mul_legendre_eval_eq_sum_choose_sq (n : ℕ) (x : ℚ) :
    (2 : ℚ) ^ n * (legendre n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) ^ 2 * (x - 1) ^ k * (x + 1) ^ (n - k) := by
  have h := congrArg (eval x) (two_pow_mul_legendre_eq_sum_choose_sq n)
  simpa [eval_finsetSum] using h

/-- Symmetric squared-binomial Rodrigues evaluation of `Pₙ(x)` at `x : ℚ`. -/
theorem legendre_eval_eq_sum_choose_sq (n : ℕ) (x : ℚ) :
    (legendre n).eval x =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) ^ 2 * (x - 1) ^ k * (x + 1) ^ (n - k)) /
        2 ^ n := by
  have hne : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [eq_div_iff hne, mul_comm, two_pow_mul_legendre_eval_eq_sum_choose_sq]

/-- Symmetric squared-binomial Rodrigues identity evaluated via `aeval` in any commutative
`ℚ`-algebra `R`. -/
theorem aeval_legendre_eq_sum_choose_sq {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    (2 : R) ^ n * aeval x (legendre n) =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : R) ^ 2 * (x - 1) ^ k * (x + 1) ^ (n - k)) := by
  have h := congrArg (aeval x) (two_pow_mul_legendre_eq_sum_choose_sq n)
  rw [map_mul, aeval_C, map_pow, map_ofNat, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [map_mul, map_pow, map_sub, map_add, aeval_X, map_one, map_natCast]

/-- Symmetric squared-binomial Rodrigues identity evaluated via `aeval` in any `ℚ`-algebra
field `K`. -/
theorem aeval_legendre_eq_sum_choose_sq_div {K : Type*} [Field K] [Algebra ℚ K]
    (n : ℕ) (x : K) :
    aeval x (legendre n) =
      (∑ k ∈ Finset.range (n + 1), ((n.choose k : K) ^ 2 * (x - 1) ^ k * (x + 1) ^ (n - k))) /
        2 ^ n := by
  have h2 : (2 : K) ^ n ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_pow]
    exact ((RingHom.injective (algebraMap ℚ K)).ne_iff' (map_zero _)).mpr (by positivity)
  rw [eq_div_iff h2, mul_comm, aeval_legendre_eq_sum_choose_sq]

end SquaredBinomialRodrigues

section ExpandedRodriguesAndCoefficients

/-- Expanded alternating Rodrigues sum for `2ⁿ Pₙ(X)` in `ℚ[X]`:
`2ⁿ Pₙ(X) = ∑ k ≤ n / 2, C ((-1) ^ k * n.choose k * (2 * n - 2 * k).choose n) * X ^ (n - 2 * k)`. -/
theorem two_pow_mul_legendre_eq_sum_rodrigues (n : ℕ) :
    C (2 ^ n : ℚ) * legendre n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C ((-1 : ℚ) ^ k * n.choose k * (2 * n - 2 * k).choose n) * X ^ (n - 2 * k) := by
  have hrod := rodrigues_legendre n
  have hexp : (X ^ 2 - 1 : ℚ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), C ((-1 : ℚ) ^ k * n.choose k) * X ^ (2 * n - 2 * k) := by
    rw [show (X ^ 2 - 1 : ℚ[X]) = (-1 : ℚ[X]) + X ^ 2 by ring, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← pow_mul, show 2 * (n - k) = 2 * n - 2 * k by omega, C_mul, C_pow, C_neg, C_1,
      ← C_eq_natCast]
    ring
  rw [hexp, iterate_derivative_sum] at hrod
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.range (n / 2 + 1) →
      derivative^[n] (C ((-1 : ℚ) ^ k * n.choose k) * X ^ (2 * n - 2 * k)) = 0 := by
    intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
      Nat.descFactorial_of_lt (by omega), Nat.cast_zero, C_0, zero_mul, mul_zero]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          derivative^[n] (C ((-1 : ℚ) ^ k * n.choose k) * X ^ (2 * n - 2 * k)) =
        C (n ! : ℚ) *
          ∑ k ∈ Finset.range (n / 2 + 1),
            C ((-1 : ℚ) ^ k * n.choose k * (2 * n - 2 * k).choose n) * X ^ (n - 2 * k) := by
    rw [← Finset.sum_subset hsub hzero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
      Nat.descFactorial_eq_factorial_mul_choose,
      show 2 * n - 2 * k - n = n - 2 * k by omega]
    simp only [Nat.cast_mul, C_mul]
    ring
  rw [hsum, show C (2 ^ n * (n ! : ℚ)) * legendre n =
      C (n ! : ℚ) * (C (2 ^ n : ℚ) * legendre n) by rw [C_mul]; ring] at hrod
  exact mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hrod

/-- Divided expanded alternating Rodrigues sum for `Pₙ(X)` in `ℚ[X]`. -/
theorem legendre_eq_sum_rodrigues (n : ℕ) :
    legendre n =
      C ((2 ^ n : ℚ)⁻¹) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          C ((-1 : ℚ) ^ k * n.choose k * (2 * n - 2 * k).choose n) * X ^ (n - 2 * k) := by
  have hne : (2 ^ n : ℚ) ≠ 0 := by positivity
  rw [← two_pow_mul_legendre_eq_sum_rodrigues, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1,
    one_mul]

/-- Expanded alternating Rodrigues evaluation of `2ⁿ Pₙ(x)` at `x : ℚ`. -/
theorem two_pow_mul_legendre_eval_eq_sum_rodrigues (n : ℕ) (x : ℚ) :
    (2 : ℚ) ^ n * (legendre n).eval x =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℚ) ^ k * n.choose k * (2 * n - 2 * k).choose n * x ^ (n - 2 * k) := by
  have h := congrArg (eval x) (two_pow_mul_legendre_eq_sum_rodrigues n)
  simpa [eval_finsetSum] using h

/-- Expanded alternating Rodrigues evaluation of `Pₙ(x)` at `x : ℚ`. -/
theorem legendre_eval_eq_sum_rodrigues (n : ℕ) (x : ℚ) :
    (legendre n).eval x =
      (∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℚ) ^ k * n.choose k * (2 * n - 2 * k).choose n * x ^ (n - 2 * k)) /
        2 ^ n := by
  have hne : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [eq_div_iff hne, mul_comm, two_pow_mul_legendre_eval_eq_sum_rodrigues]

/-- Expanded alternating Rodrigues sum evaluated via `aeval` in any commutative `ℚ`-algebra
`R`. -/
theorem aeval_legendre_eq_sum_rodrigues {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    (2 : R) ^ n * aeval x (legendre n) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ k * n.choose k * (2 * n - 2 * k).choose n * x ^ (n - 2 * k) := by
  have h := congrArg (aeval x) (two_pow_mul_legendre_eq_sum_rodrigues n)
  rw [map_mul, aeval_C, map_pow, map_ofNat, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X]

/-- Expanded alternating Rodrigues sum evaluated via `aeval` in any `ℚ`-algebra field `K`. -/
theorem aeval_legendre_eq_sum_rodrigues_div {K : Type*} [Field K] [Algebra ℚ K]
    (n : ℕ) (x : K) :
    aeval x (legendre n) =
      (∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : K) ^ k * n.choose k * (2 * n - 2 * k).choose n * x ^ (n - 2 * k)) /
        2 ^ n := by
  have h2 : (2 : K) ^ n ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_pow]
    exact ((RingHom.injective (algebraMap ℚ K)).ne_iff' (map_zero _)).mpr (by positivity)
  rw [eq_div_iff h2, mul_comm, aeval_legendre_eq_sum_rodrigues]

/-- Explicit `i`-th coefficient of `C (2 ^ n : ℚ) * legendre n`:
`(-1) ^ ((n - i) / 2) * n.choose ((n - i) / 2) * (n + i).choose n` when `i ≤ n` and
`(n + i) % 2 = 0`, and `0` otherwise. -/
theorem coeff_two_pow_mul_legendre (n i : ℕ) :
    (C (2 ^ n : ℚ) * legendre n).coeff i =
      if i ≤ n ∧ (n + i) % 2 = 0 then
        (-1 : ℚ) ^ ((n - i) / 2) * n.choose ((n - i) / 2) * (n + i).choose n
      else 0 := by
  rw [two_pow_mul_legendre_eq_sum_rodrigues, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with h
  · have hk : (n - i) / 2 ∈ Finset.range (n / 2 + 1) := by rw [Finset.mem_range]; omega
    have huniq : ∀ k ∈ Finset.range (n / 2 + 1), k ≠ (n - i) / 2 →
        (if i = n - 2 * k then
          (-1 : ℚ) ^ k * n.choose k * (2 * n - 2 * k).choose n else 0) = 0 := by
      intro k hkmem hne
      rw [Finset.mem_range] at hkmem
      exact ite_eq_right (fun hi ↦ hne (by omega))
    rw [Finset.sum_eq_single ((n - i) / 2) huniq (fun hmem ↦ absurd hk hmem),
      ite_eq_left (by omega), show 2 * n - 2 * ((n - i) / 2) = n + i by omega]
  · rw [Finset.sum_eq_zero]
    intro k hkmem
    rw [Finset.mem_range] at hkmem
    exact ite_eq_right (fun hi ↦ h ⟨by omega, by omega⟩)

/-- Explicit `(2 * j)`-th coefficient of `C (2 ^ (2 * m) : ℚ) * legendre (2 * m)` for `j ≤ m`. -/
theorem coeff_two_pow_mul_legendre_even_even {m j : ℕ} (hj : j ≤ m) :
    (C (2 ^ (2 * m) : ℚ) * legendre (2 * m)).coeff (2 * j) =
      (-1 : ℚ) ^ (m - j) * (2 * m).choose (m - j) * (2 * m + 2 * j).choose (2 * m) := by
  rw [coeff_two_pow_mul_legendre, ite_eq_left ⟨by omega, by omega⟩,
    show (2 * m - 2 * j) / 2 = m - j by omega]

/-- Odd-index coefficients of `C (2 ^ (2 * m) : ℚ) * legendre (2 * m)` vanish. -/
theorem coeff_two_pow_mul_legendre_even_odd (m j : ℕ) :
    (C (2 ^ (2 * m) : ℚ) * legendre (2 * m)).coeff (2 * j + 1) = 0 := by
  rw [coeff_two_pow_mul_legendre, ite_eq_right (fun h ↦ by omega)]

/-- Explicit `(2 * j + 1)`-th coefficient of `C (2 ^ (2 * m + 1) : ℚ) * legendre (2 * m + 1)`
for `j ≤ m`. -/
theorem coeff_two_pow_mul_legendre_odd_odd {m j : ℕ} (hj : j ≤ m) :
    (C (2 ^ (2 * m + 1) : ℚ) * legendre (2 * m + 1)).coeff (2 * j + 1) =
      (-1 : ℚ) ^ (m - j) * (2 * m + 1).choose (m - j) * (2 * m + 2 * j + 2).choose (2 * m + 1) := by
  rw [coeff_two_pow_mul_legendre, ite_eq_left ⟨by omega, by omega⟩,
    show (2 * m + 1 - (2 * j + 1)) / 2 = m - j by omega,
    show 2 * m + 1 + (2 * j + 1) = 2 * m + 2 * j + 2 by omega]

/-- Even-index coefficients of `C (2 ^ (2 * m + 1) : ℚ) * legendre (2 * m + 1)` vanish. -/
theorem coeff_two_pow_mul_legendre_odd_even (m j : ℕ) :
    (C (2 ^ (2 * m + 1) : ℚ) * legendre (2 * m + 1)).coeff (2 * j) = 0 := by
  rw [coeff_two_pow_mul_legendre, ite_eq_right (fun h ↦ by omega)]

end ExpandedRodriguesAndCoefficients

end PaperLib.Polynomial
