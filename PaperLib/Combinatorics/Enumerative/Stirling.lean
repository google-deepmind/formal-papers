module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Signed Stirling Numbers, Lah Numbers, Pochhammer Bases, and Stirling Inversion

This module develops signed Stirling numbers of the first kind, unsigned Lah numbers, polynomial
basis expansions between monomials and rising/falling Pochhammer polynomials over arbitrary
semirings and rings, two-sided Stirling orthogonality, the unsigned Stirling matrix factorization
of Lah numbers, and bidirectional Stirling linear inversion over arbitrary additive commutative
groups.

## Main declarations

- `Nat.signedStirlingFirst`, `Nat.signedStirlingFirst_succ_succ`: signed Stirling numbers of the
  first kind $s(n, k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}$ and their signed triangular
  recurrence.
- `Nat.lahNumber`, `Nat.factorial_succ_mul_lahNumber_succ`, `Nat.factorial_mul_lahNumber`:
  unsigned Lah numbers $L(n, k)$ and their closed factorial-binomial formulas.
- `ascPochhammer_eq_sum_stirlingFirst`, `coeff_ascPochhammer`, `Nat.sum_stirlingFirst`,
  `descPochhammer_eq_sum_signedStirlingFirst`, `coeff_descPochhammer`,
  `X_pow_eq_sum_stirlingSecond_descPochhammer`,
  `ascPochhammer_eq_sum_lahNumber_descPochhammer`,
  `descPochhammer_eq_sum_signed_lahNumber_ascPochhammer`: Pochhammer--Stirling--Lah polynomial
  basis expansions over general semirings and rings.
- `Nat.sum_stirlingSecond_mul_signedStirlingFirst`,
  `Nat.sum_signedStirlingFirst_mul_stirlingSecond`,
  `Nat.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond`, `Nat.stirling_inversion_iff`: two-sided
  Stirling orthogonality, Lah factorization, and bidirectional Stirling inversion over any
  `AddCommGroup`.

## References

* Dae San Kim, Taekyun Kim, Jong Jin Seo, *A note on q-analogue of Boole polynomials*,
  arXiv:1403.4447 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset Polynomial

/-! ### Signed Stirling numbers of the first kind and unsigned Lah numbers -/

namespace Nat

/-- The signed Stirling number of the first kind
$s(n, k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k} \in \mathbb{Z}$, which gives the coefficient of
$X^k$ in the falling Pochhammer polynomial $X^{\underline{n}}$. -/
def signedStirlingFirst (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ)

/-- Unfolding identity for `Nat.signedStirlingFirst`. -/
theorem signedStirlingFirst_def (n k : ℕ) :
    signedStirlingFirst n k = (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ) :=
  rfl

/-- Base value $s(0, 0) = 1$ (specializing `signedStirlingFirst_self`). -/
theorem signedStirlingFirst_zero_zero : signedStirlingFirst 0 0 = 1 := by
  simp [signedStirlingFirst_def]

/-- Boundary vanishing $s(0, k + 1) = 0$. -/
@[simp, grind =]
theorem signedStirlingFirst_zero_succ (k : ℕ) : signedStirlingFirst 0 (k + 1) = 0 := by
  simp [signedStirlingFirst_def]

/-- Boundary vanishing $s(n + 1, 0) = 0$. -/
@[simp, grind =]
theorem signedStirlingFirst_succ_zero (n : ℕ) : signedStirlingFirst (n + 1) 0 = 0 := by
  simp [signedStirlingFirst_def]

/-- Signed Stirling numbers of the first kind vanish above the main diagonal ($n < k$). -/
theorem signedStirlingFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    signedStirlingFirst n k = 0 := by
  simp [signedStirlingFirst_def, stirlingFirst_eq_zero_of_lt h]

/-- Main-diagonal evaluation $s(n, n) = 1$. -/
@[simp, grind =]
theorem signedStirlingFirst_self (n : ℕ) : signedStirlingFirst n n = 1 := by
  simp [signedStirlingFirst_def, stirlingFirst_self]

/-- Triangular recurrence $s(n + 1, k + 1) = s(n, k) - n\, s(n, k + 1)$ for signed Stirling numbers
of the first kind across all $n, k \in \mathbb{N}$. -/
theorem signedStirlingFirst_succ_succ (n k : ℕ) :
    signedStirlingFirst (n + 1) (k + 1) =
      signedStirlingFirst n k - (n : ℤ) * signedStirlingFirst n (k + 1) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [signedStirlingFirst_eq_zero_of_lt (Nat.succ_lt_succ hlt),
      signedStirlingFirst_eq_zero_of_lt hlt,
      signedStirlingFirst_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
    ring
  · rw [signedStirlingFirst_self, signedStirlingFirst_self,
      signedStirlingFirst_eq_zero_of_lt n.lt_succ_self]
    ring
  · simp only [signedStirlingFirst_def, Nat.succ_sub_succ_eq_sub, stirlingFirst_succ_succ,
      Nat.cast_add, Nat.cast_mul]
    have hpow : (-1 : ℤ) ^ (n - k) = -((-1 : ℤ) ^ (n - (k + 1))) := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hpow]
    ring

/-- Evaluation $s(n + 1, 1) = (-1)^n n!$ at $k = 1$. -/
theorem signedStirlingFirst_one_right (n : ℕ) :
    signedStirlingFirst (n + 1) 1 = (-1 : ℤ) ^ n * (n.factorial : ℤ) := by
  simp [signedStirlingFirst_def, stirlingFirst_one_right]

/-- The unsigned Lah number $L(n, k) \in \mathbb{N}$, defined recursively by $L(0, 0) = 1$,
$L(0, k + 1) = 0$, $L(n + 1, 0) = 0$, and
$L(n + 1, k + 1) = (n + k + 1) L(n, k + 1) + L(n, k)$. -/
def lahNumber : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (n + k + 1) * lahNumber n (k + 1) + lahNumber n k

/-- Pattern-matching characterization of `Nat.lahNumber`. -/
theorem lahNumber_def (n k : ℕ) :
    lahNumber n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 => (n + k + 1) * lahNumber n (k + 1) + lahNumber n k := by
  cases n <;> cases k <;> rfl

/-- Base value $L(0, 0) = 1$ (specializing `lahNumber_self`). -/
theorem lahNumber_zero_zero : lahNumber 0 0 = 1 :=
  rfl

/-- Boundary vanishing $L(0, k + 1) = 0$. -/
@[simp, grind =]
theorem lahNumber_zero_succ (k : ℕ) : lahNumber 0 (k + 1) = 0 :=
  rfl

/-- Boundary vanishing $L(n + 1, 0) = 0$. -/
@[simp, grind =]
theorem lahNumber_succ_zero (n : ℕ) : lahNumber (n + 1) 0 = 0 :=
  rfl

/-- Triangular recurrence $L(n + 1, k + 1) = (n + k + 1) L(n, k + 1) + L(n, k)$. -/
@[simp, grind =]
theorem lahNumber_succ_succ (n k : ℕ) :
    lahNumber (n + 1) (k + 1) = (n + k + 1) * lahNumber n (k + 1) + lahNumber n k :=
  rfl

/-- Unsigned Lah numbers vanish above the main diagonal ($n < k$). -/
theorem lahNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) : lahNumber n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [lahNumber_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
      simp

/-- Main-diagonal evaluation $L(n, n) = 1$. -/
@[simp, grind =]
theorem lahNumber_self (n : ℕ) : lahNumber n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lahNumber_succ_succ, lahNumber_eq_zero_of_lt n.lt_succ_self, ih]
    simp

/-- First-column evaluation $L(n + 1, 1) = (n + 1)!$ for unsigned Lah numbers. -/
theorem lahNumber_succ_one (n : ℕ) : lahNumber (n + 1) 1 = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lahNumber_succ_succ, lahNumber_succ_zero, add_zero, ih, Nat.factorial_succ (n + 1)]

/-- Successor-indexed factorial-binomial formula
$(k + 1)!\, L(n + 1, k + 1) = (n + 1)! \binom{n}{k}$ for all $n, k \in \mathbb{N}$. -/
theorem factorial_succ_mul_lahNumber_succ (n k : ℕ) :
    (k + 1).factorial * lahNumber (n + 1) (k + 1) = (n + 1).factorial * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [lahNumber_eq_zero_of_lt (by omega : 1 < k + 2), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.factorial_one, one_mul, lahNumber_succ_one, Nat.choose_zero_right, mul_one]
    | succ j =>
      calc
        (j + 2).factorial * lahNumber (n + 2) (j + 2)
            = (n + j + 3) * ((j + 2).factorial * lahNumber (n + 1) (j + 2)) +
                (j + 2) * ((j + 1).factorial * lahNumber (n + 1) (j + 1)) := by
          rw [lahNumber_succ_succ, mul_add, Nat.factorial_succ (j + 1)]
          ring
        _ = (n + 1).factorial *
              ((n + j + 3) * n.choose (j + 1) + (j + 2) * n.choose j) := by
          rw [ih (j + 1), ih j]
          ring
        _ = (n + 2).factorial * (n + 1).choose (j + 1) := by
          by_cases hjn : j ≤ n
          · have habs : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
              have h := Nat.choose_succ_right_eq n j
              linarith
            have hsplit : (n + j + 3) * n.choose (j + 1) =
                (n + 2) * n.choose (j + 1) + (j + 1) * n.choose (j + 1) := by ring
            have hsum : (n - j) + (j + 2) = n + 2 := by omega
            rw [hsplit, habs, add_assoc, ← add_mul, hsum, ← mul_add, add_comm (n.choose (j + 1)),
              ← Nat.choose_succ_succ n j, Nat.factorial_succ (n + 1)]
            ring
          · have hlt : n < j := by omega
            rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
              Nat.choose_eq_zero_of_lt hlt,
              Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1)]
            simp

/-- Closed factorial-binomial formula $k!\, L(n, k) = n! \binom{n - 1}{k - 1}$ for all $n \ge 1$
and $k \ge 1$. -/
theorem factorial_mul_lahNumber {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k.factorial * lahNumber n k = n.factorial * (n - 1).choose (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using factorial_succ_mul_lahNumber_succ n k

end Nat

/-! ### Pochhammer--Stirling--Lah polynomial basis expansions -/

section PochhammerBasis

private lemma ascPochhammer_nat_eq_sum_C_stirlingFirst (n : ℕ) :
    ascPochhammer ℕ n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingFirst n k) * (X : ℕ[X]) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ k ∈ Finset.range (n + 1), C (n * Nat.stirlingFirst n k) * (X : ℕ[X]) ^ k =
          ∑ k ∈ Finset.range (n + 1),
            C (n * Nat.stirlingFirst n (k + 1)) * (X : ℕ[X]) ^ (k + 1) := by
      have htop : C (n * Nat.stirlingFirst n (n + 1)) * (X : ℕ[X]) ^ (n + 1) = 0 := by
        simp [Nat.stirlingFirst_eq_zero_of_lt n.lt_succ_self]
      have hbot : n * Nat.stirlingFirst n 0 = 0 := by
        cases n <;> simp
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      simp only [hbot, map_zero, pow_zero, mul_one, add_zero]
    rw [ascPochhammer_succ_right, ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← pow_succ]
    have hmul :
        ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingFirst n k) * ((X : ℕ[X]) ^ k * (n : ℕ[X])) =
          ∑ k ∈ Finset.range (n + 1), C (n * Nat.stirlingFirst n k) * (X : ℕ[X]) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← C_eq_natCast, Nat.cast_id, C_mul]
      ring
    rw [hmul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingFirst_succ_zero, map_zero, pow_zero, mul_one, add_zero,
      Nat.stirlingFirst_succ_succ, map_add, add_mul, Finset.sum_add_distrib]
    exact add_comm _ _

/-- Monomial expansion $X^{\overline{n}} = \sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n}{k} X^k$ of the
rising Pochhammer polynomial in $S[X]$ over any semiring $S$, written with `C`-multiplication. -/
theorem ascPochhammer_eq_sum_C_stirlingFirst (S : Type*) [Semiring S] (n : ℕ) :
    ascPochhammer S n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingFirst n k : S) * (X : S[X]) ^ k := by
  rw [← ascPochhammer_map (Nat.castRingHom S), ascPochhammer_nat_eq_sum_C_stirlingFirst,
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Monomial expansion $X^{\overline{n}} = \sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n}{k} X^k$ of the
rising Pochhammer polynomial in $S[X]$ over any semiring $S$. -/
theorem ascPochhammer_eq_sum_stirlingFirst (S : Type*) [Semiring S] (n : ℕ) :
    ascPochhammer S n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : S) • (X : S[X]) ^ k := by
  simp_rw [smul_eq_C_mul]
  exact ascPochhammer_eq_sum_C_stirlingFirst S n

/-- Over any semiring $S$, the $k$-th coefficient of $X^{\overline{n}}$ is
$\genfrac{[}{]}{0pt}{}{n}{k}$. -/
@[simp, grind =]
theorem coeff_ascPochhammer (S : Type*) [Semiring S] (n k : ℕ) :
    (ascPochhammer S n).coeff k = (Nat.stirlingFirst n k : S) := by
  rw [ascPochhammer_eq_sum_C_stirlingFirst, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : n < k)]

/-- Row-sum identity $\sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n}{k} = n!$ for unsigned Stirling numbers
of the first kind. -/
theorem Nat.sum_stirlingFirst (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k = n.factorial := by
  have heval : (ascPochhammer ℕ n).eval 1 = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, Nat.cast_id,
        ih, Nat.factorial_succ]
      ring
  have h := congrArg (Polynomial.eval 1) (ascPochhammer_eq_sum_C_stirlingFirst ℕ n)
  rw [heval, eval_finsetSum] at h
  simpa using h.symm

private lemma descPochhammer_int_eq_sum_zsmul_signedStirlingFirst (n : ℕ) :
    descPochhammer ℤ n =
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • (X : ℤ[X]) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ k ∈ Finset.range (n + 1), ((n : ℤ) * Nat.signedStirlingFirst n k) • (X : ℤ[X]) ^ k =
          ∑ k ∈ Finset.range (n + 1),
            ((n : ℤ) * Nat.signedStirlingFirst n (k + 1)) • (X : ℤ[X]) ^ (k + 1) := by
      have htop : ((n : ℤ) * Nat.signedStirlingFirst n (n + 1)) • (X : ℤ[X]) ^ (n + 1) = 0 := by
        simp [Nat.signedStirlingFirst_eq_zero_of_lt n.lt_succ_self]
      have hbot : (n : ℤ) * Nat.signedStirlingFirst n 0 = 0 := by
        cases n <;> simp
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      simp [hbot]
    rw [descPochhammer_succ_right, ih, Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, smul_mul_assoc, ← pow_succ]
    have hcomm :
        ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • ((X : ℤ[X]) ^ k * (n : ℤ[X])) =
          ∑ k ∈ Finset.range (n + 1), ((n : ℤ) * Nat.signedStirlingFirst n k) • (X : ℤ[X]) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hcomm, hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.signedStirlingFirst_succ_zero, zero_smul, add_zero,
      Nat.signedStirlingFirst_succ_succ, sub_smul, Finset.sum_sub_distrib]

/-- Monomial expansion $X^{\underline{n}} = \sum_{k=0}^{n} s(n, k) X^k$ of the falling Pochhammer
polynomial in $R[X]$ over any ring $R$. -/
theorem descPochhammer_eq_sum_signedStirlingFirst (R : Type*) [Ring R] (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • (X : R[X]) ^ k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (descPochhammer_int_eq_sum_zsmul_signedStirlingFirst n)
  simpa [Polynomial.coe_mapRingHom, map_sum, map_zsmul] using h

/-- Monomial expansion $X^{\underline{n}} = \sum_{k=0}^{n} s(n, k) X^k$ of the falling Pochhammer
polynomial in $R[X]$ over any ring $R$, written with `C`-multiplication. -/
theorem descPochhammer_eq_sum_C_signedStirlingFirst (R : Type*) [Ring R] (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.signedStirlingFirst n k : R) * (X : R[X]) ^ k := by
  rw [descPochhammer_eq_sum_signedStirlingFirst]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R, smul_eq_C_mul]

/-- Over any ring $R$, the $k$-th coefficient of $X^{\underline{n}}$ is $s(n, k)$. -/
@[simp, grind =]
theorem coeff_descPochhammer (R : Type*) [Ring R] (n k : ℕ) :
    (descPochhammer R n).coeff k = (Nat.signedStirlingFirst n k : R) := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : n < k)]

private lemma X_pow_int_eq_sum_stirlingSecond_descPochhammer (n : ℕ) :
    (X : ℤ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℤ) • descPochhammer ℤ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        descPochhammer ℤ k * X = descPochhammer ℤ (k + 1) + (k : ℤ) • descPochhammer ℤ k := by
      intro k
      rw [descPochhammer_succ_right, zsmul_eq_mul, Int.cast_natCast]
      ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            ((Nat.stirlingSecond n k : ℤ) * (k : ℤ)) • descPochhammer ℤ k =
          ∑ k ∈ Finset.range (n + 1),
            (((k + 1 : ℕ) * Nat.stirlingSecond n (k + 1) : ℕ) : ℤ) • descPochhammer ℤ (k + 1) := by
      have htop :
          ((Nat.stirlingSecond n (n + 1) : ℤ) * ((n + 1 : ℕ) : ℤ)) •
            descPochhammer ℤ (n + 1) = 0 := by
        simp [Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      simp [mul_comm]
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [smul_mul_assoc, hstep, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_smul, add_zero,
      Nat.stirlingSecond_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    exact add_comm _ _

/-- Falling Pochhammer basis expansion
$X^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} X^{\underline{k}}$ of monomials in $R[X]$ over
any ring $R$. -/
theorem X_pow_eq_sum_stirlingSecond_descPochhammer (R : Type*) [Ring R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) • descPochhammer R k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (X_pow_int_eq_sum_stirlingSecond_descPochhammer n)
  simp only [Polynomial.coe_mapRingHom, map_pow, map_X, map_sum, map_zsmul, descPochhammer_map] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_natCast]

private lemma ascPochhammer_int_eq_sum_lahNumber_descPochhammer (n : ℕ) :
    ascPochhammer ℤ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : ℤ) • descPochhammer ℤ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        descPochhammer ℤ k * (X + (n : ℤ[X])) =
          descPochhammer ℤ (k + 1) + ((n + k : ℕ) : ℤ) • descPochhammer ℤ k := by
      intro k
      rw [descPochhammer_succ_right, zsmul_eq_mul]
      push_cast
      ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            ((Nat.lahNumber n k : ℤ) * ((n + k : ℕ) : ℤ)) • descPochhammer ℤ k =
          ∑ k ∈ Finset.range (n + 1),
            (((n + k + 1) * Nat.lahNumber n (k + 1) : ℕ) : ℤ) • descPochhammer ℤ (k + 1) := by
      have htop :
          ((Nat.lahNumber n (n + 1) : ℤ) * ((n + (n + 1) : ℕ) : ℤ)) •
            descPochhammer ℤ (n + 1) = 0 := by
        simp [Nat.lahNumber_eq_zero_of_lt n.lt_succ_self]
      have hbot : ((Nat.lahNumber n 0 : ℤ) * ((n + 0 : ℕ) : ℤ)) • descPochhammer ℤ 0 = 0 := by
        cases n <;> simp
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ', hbot, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      rw [mul_comm, add_assoc]
    rw [ascPochhammer_succ_right, ih, Finset.sum_mul]
    simp_rw [smul_mul_assoc, hstep, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.lahNumber_succ_zero, Nat.cast_zero, zero_smul, add_zero,
      Nat.lahNumber_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    exact add_comm _ _

/-- Lah polynomial transition $X^{\overline{n}} = \sum_{k=0}^{n} L(n, k)\, X^{\underline{k}}$ in
$R[X]$ over any ring $R$. -/
theorem ascPochhammer_eq_sum_lahNumber_descPochhammer (R : Type*) [Ring R] (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) • descPochhammer R k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (ascPochhammer_int_eq_sum_lahNumber_descPochhammer n)
  simp only [Polynomial.coe_mapRingHom, ascPochhammer_map, map_sum, map_zsmul,
    descPochhammer_map] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_natCast]

private lemma ascPochhammer_int_comp_neg_X (n : ℕ) :
    (ascPochhammer ℤ n).comp (-X) = (-1 : ℤ) ^ n • descPochhammer ℤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, ih,
      descPochhammer_succ_right, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    push_cast
    ring

private lemma descPochhammer_int_comp_neg_X (n : ℕ) :
    (descPochhammer ℤ n).comp (-X) = (-1 : ℤ) ^ n • ascPochhammer ℤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp, ih,
      ascPochhammer_succ_right, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    push_cast
    ring

private lemma descPochhammer_int_eq_sum_signed_lahNumber_ascPochhammer (n : ℕ) :
    descPochhammer ℤ n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (Nat.lahNumber n k : ℤ)) • ascPochhammer ℤ k := by
  have h := congrArg (fun p : ℤ[X] ↦ (-1 : ℤ) ^ n • p.comp (-X))
    (ascPochhammer_int_eq_sum_lahNumber_descPochhammer n)
  have hzcomp : ∀ (c : ℤ) (p : ℤ[X]), (c • p).comp (-X) = c • p.comp (-X) := by
    intro c p
    simp [zsmul_eq_mul, mul_comp, intCast_comp]
  simp only [ascPochhammer_int_comp_neg_X, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul, Polynomial.sum_comp, hzcomp, descPochhammer_int_comp_neg_X, Finset.smul_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (-1 : ℤ) ^ n * ((Nat.lahNumber n k : ℤ) * (-1 : ℤ) ^ k) =
      (-1 : ℤ) ^ (n - k) * (Nat.lahNumber n k : ℤ) := by
    have h1 : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [h1]
    calc
      ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) * ((Nat.lahNumber n k : ℤ) * (-1 : ℤ) ^ k)
          = (-1 : ℤ) ^ (n - k) * (Nat.lahNumber n k : ℤ) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by ring
      _ = (-1 : ℤ) ^ (n - k) * (Nat.lahNumber n k : ℤ) := by
        rw [← mul_pow]
        simp
  rw [hpow]

/-- Signed Lah polynomial transition
$X^{\underline{n}} = \sum_{k=0}^{n} (-1)^{n - k} L(n, k)\, X^{\overline{k}}$ in $R[X]$ over any ring
$R$. -/
theorem descPochhammer_eq_sum_signed_lahNumber_ascPochhammer (R : Type*) [Ring R] (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (Nat.lahNumber n k : ℤ)) • ascPochhammer R k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (descPochhammer_int_eq_sum_signed_lahNumber_ascPochhammer n)
  simpa [Polynomial.coe_mapRingHom, descPochhammer_map, map_sum, map_zsmul,
    ascPochhammer_map] using h

end PochhammerBasis

/-! ### Stirling orthogonality, Lah factorization, and bidirectional inversion -/

namespace Nat

private lemma eq_of_sum_zsmul_descPochhammer_eq :
    ∀ (N : ℕ) (a b : ℕ → ℤ),
      ∑ j ∈ Finset.range N, a j • descPochhammer ℤ j =
        ∑ j ∈ Finset.range N, b j • descPochhammer ℤ j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, coeff_descPochhammer, signedStirlingFirst_self,
      smul_eq_mul, Int.cast_id, mul_one] at hcoeff
    have hlow : ∀ c : ℕ → ℤ,
        ∑ j ∈ Finset.range N, c j * signedStirlingFirst j N = 0 := by
      intro c
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_zsmul_descPochhammer_eq N a b (add_right_cancel h) m hlt
    · exact hcoeff

/-- First Stirling orthogonality identity
$\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} s(k, m) = \delta_{n, m}$ for all
$n, m \in \mathbb{N}$. -/
theorem sum_stirlingSecond_mul_signedStirlingFirst (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℤ) * Nat.signedStirlingFirst k m =
      if n = m then 1 else 0 := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff m) (X_pow_eq_sum_stirlingSecond_descPochhammer ℤ n)
  simpa [finsetSum_coeff, coeff_X_pow, eq_comm] using h.symm

/-- Second Stirling orthogonality identity
$\sum_{k=0}^{n} s(n, k) \genfrac{\{}{\}}{0pt}{}{k}{m} = \delta_{n, m}$ for all
$n, m \in \mathbb{N}$. -/
theorem sum_signedStirlingFirst_mul_stirlingSecond (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k * (Nat.stirlingSecond k m : ℤ) =
      if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · have hexp :
        ∑ r ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              signedStirlingFirst n k * (stirlingSecond k r : ℤ)) • descPochhammer ℤ r =
          ∑ r ∈ Finset.range (n + 1),
            (if n = r then (1 : ℤ) else 0) • descPochhammer ℤ r := by
      calc
        ∑ r ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              signedStirlingFirst n k * (stirlingSecond k r : ℤ)) • descPochhammer ℤ r
            = ∑ k ∈ Finset.range (n + 1),
                signedStirlingFirst n k •
                  ∑ r ∈ Finset.range (n + 1), (stirlingSecond k r : ℤ) • descPochhammer ℤ r := by
          simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1), signedStirlingFirst n k • (X : ℤ[X]) ^ k := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg (signedStirlingFirst n k • ·) ?_
          rw [X_pow_eq_sum_stirlingSecond_descPochhammer ℤ k]
          refine (Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
            fun r _ hr ↦ ?_).symm
          have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
          simp [stirlingSecond_eq_zero_of_lt hkr]
        _ = descPochhammer ℤ n := (descPochhammer_eq_sum_signedStirlingFirst ℤ n).symm
        _ = ∑ r ∈ Finset.range (n + 1),
              (if n = r then (1 : ℤ) else 0) • descPochhammer ℤ r := by
          simp [Finset.sum_ite_eq]
    exact eq_of_sum_zsmul_descPochhammer_eq (n + 1) _ _ hexp m (Nat.lt_succ_of_le hmn)
  · have hnm : n < m := by omega
    rw [ite_eq_right hnm.ne]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    simp [stirlingSecond_eq_zero_of_lt hkm]

/-- Unsigned Stirling matrix factorization
$L(n, m) = \sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{m}$ of the Lah
numbers for all $n, m \in \mathbb{N}$. -/
theorem lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond (n m : ℕ) :
    Nat.lahNumber n m =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k * Nat.stirlingSecond k m := by
  by_cases hmn : m ≤ n
  · suffices (lahNumber n m : ℤ) =
        ∑ k ∈ Finset.range (n + 1), (stirlingFirst n k : ℤ) * (stirlingSecond k m : ℤ) by
      exact_mod_cast this
    have hexp :
        ∑ r ∈ Finset.range (n + 1), (lahNumber n r : ℤ) • descPochhammer ℤ r =
          ∑ r ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              (stirlingFirst n k : ℤ) * (stirlingSecond k r : ℤ)) • descPochhammer ℤ r := by
      calc
        ∑ r ∈ Finset.range (n + 1), (lahNumber n r : ℤ) • descPochhammer ℤ r
            = ascPochhammer ℤ n := (ascPochhammer_eq_sum_lahNumber_descPochhammer ℤ n).symm
        _ = ∑ k ∈ Finset.range (n + 1), (stirlingFirst n k : ℤ) • (X : ℤ[X]) ^ k :=
          ascPochhammer_eq_sum_stirlingFirst ℤ n
        _ = ∑ k ∈ Finset.range (n + 1),
              (stirlingFirst n k : ℤ) •
                ∑ r ∈ Finset.range (n + 1), (stirlingSecond k r : ℤ) • descPochhammer ℤ r := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg ((stirlingFirst n k : ℤ) • ·) ?_
          rw [X_pow_eq_sum_stirlingSecond_descPochhammer ℤ k]
          refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
            fun r _ hr ↦ ?_
          have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
          simp [stirlingSecond_eq_zero_of_lt hkr]
        _ = ∑ r ∈ Finset.range (n + 1),
              (∑ k ∈ Finset.range (n + 1),
                (stirlingFirst n k : ℤ) * (stirlingSecond k r : ℤ)) • descPochhammer ℤ r := by
          simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
    exact eq_of_sum_zsmul_descPochhammer_eq (n + 1) _ _ hexp m (Nat.lt_succ_of_le hmn)
  · have hnm : n < m := by omega
    rw [lahNumber_eq_zero_of_lt hnm]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    simp [stirlingSecond_eq_zero_of_lt hkm]

/-- Bidirectional Stirling linear inversion over any additive commutative group $M$:
$g(n) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} \cdot f(k)$ for all $n \in \mathbb{N}$ if and
only if $f(n) = \sum_{k=0}^{n} s(n, k) \cdot g(k)$ for all $n \in \mathbb{N}$. -/
theorem stirling_inversion_iff {M : Type*} [AddCommGroup M] (f g : ℕ → M) :
    (∀ n, g n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • f k) ↔
      (∀ n, f n = ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • g k) := by
  constructor
  · intro hg n
    symm
    calc
      ∑ k ∈ Finset.range (n + 1), signedStirlingFirst n k • g k
          = ∑ k ∈ Finset.range (n + 1),
              signedStirlingFirst n k •
                ∑ j ∈ Finset.range (n + 1), (stirlingSecond k j : ℤ) • f j := by
        refine Finset.sum_congr rfl fun k hk ↦ congrArg (signedStirlingFirst n k • ·) ?_
        rw [hg k]
        simp_rw [← natCast_zsmul]
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
          fun j _ hj ↦ ?_
        have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        rw [stirlingSecond_eq_zero_of_lt hkj, Nat.cast_zero, zero_smul]
      _ = ∑ j ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              signedStirlingFirst n k * (stirlingSecond k j : ℤ)) • f j := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      _ = ∑ j ∈ Finset.range (n + 1), (if n = j then (1 : ℤ) else 0) • f j := by
        simp_rw [sum_signedStirlingFirst_mul_stirlingSecond]
      _ = f n := by
        simp [ite_smul, Finset.sum_ite_eq]
  · intro hf n
    symm
    calc
      ∑ k ∈ Finset.range (n + 1), stirlingSecond n k • f k
          = ∑ k ∈ Finset.range (n + 1),
              (stirlingSecond n k : ℤ) •
                ∑ j ∈ Finset.range (n + 1), signedStirlingFirst k j • g j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← natCast_zsmul, hf k]
        refine congrArg ((stirlingSecond n k : ℤ) • ·) ?_
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
          fun j _ hj ↦ ?_
        have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        rw [signedStirlingFirst_eq_zero_of_lt hkj, zero_smul]
      _ = ∑ j ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              (stirlingSecond n k : ℤ) * signedStirlingFirst k j) • g j := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      _ = ∑ j ∈ Finset.range (n + 1), (if n = j then (1 : ℤ) else 0) • g j := by
        simp_rw [sum_stirlingSecond_mul_signedStirlingFirst]
      _ = g n := by
        simp [ite_smul, Finset.sum_ite_eq]


/-- Non-vacuity witness on `ℤ`: exhibits negative off-diagonal signed Stirling numbers
(`s(3, 2) = -3`), nontrivial Lah numbers (`L(3, 2) = 6`), and distinct sequences `f, g : ℕ → ℤ`
related by Stirling inversion. -/
theorem exists_stirling_inversion_witness_int :
    Nontrivial ℤ ∧
      signedStirlingFirst 3 2 = -3 ∧
      lahNumber 3 2 = 6 ∧
      ∃ f g : ℕ → ℤ, f 2 ≠ g 2 ∧
        (∀ n, g n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • f k) ∧
        (∀ n, f n = ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • g k) := by
  refine ⟨inferInstance, ?_, by decide, ?_⟩
  · simp [signedStirlingFirst_def, stirlingFirst]
  · let f : ℕ → ℤ := fun k ↦ (k : ℤ)
    let g : ℕ → ℤ := fun n ↦ ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • f k
    have hfg : ∀ n, g n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • f k :=
      fun _ ↦ rfl
    have hne : f 2 ≠ g 2 := by
      simp [f, g, Finset.sum_range_succ, stirlingSecond]
    exact ⟨f, g, hne, hfg, (stirling_inversion_iff f g).mp hfg⟩

end Nat
