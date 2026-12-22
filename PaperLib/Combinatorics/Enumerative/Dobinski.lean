/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

import Mathlib.Analysis.SpecialFunctions.Exponential
import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Touchard Polynomials, Differential Recurrences, and Dobiński's Formula

This module develops the universal and evaluated Touchard (exponential) polynomials
$T_n(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} X^k \in R[X]$ and $T_n(x) \in R$ over
arbitrary semirings, establishes their Bell-number specialization $T_n(1) = B_n$, origin evaluation
$T_n(0) = \delta_{n,0}$, formal differential recurrence $T_{n+1}(X) = X(T_n(X) + T_n'(X))$, and
binomial convolution recurrences, and proves Dobiński's infinite-series formula for Touchard
polynomials on $\mathbb{C}$ and $\mathbb{R}$ together with the classical specialization
$B_n = e^{-1} \sum_{k=0}^{\infty} \frac{k^n}{k!}$, all unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Combinatorics.touchardBellPolynomial`: universal Touchard polynomial
  $T_n(X) \in R[X]$ over any semiring $R$.

## Main results

- `PaperLib.Combinatorics.touchardBellPoly_one_right`,
  `PaperLib.Combinatorics.touchardBellPoly_succ_zero_right`,
  `PaperLib.Combinatorics.touchardBellPoly_zero_eq_ite`: Bell-number specialization $T_n(1) = B_n$
  and origin evaluation for `Combinatorics.touchardBellPoly`.
- `PaperLib.Combinatorics.touchardBellPolynomial_def`,
  `PaperLib.Combinatorics.touchardBellPolynomial_zero`,
  `PaperLib.Combinatorics.eval_touchardBellPolynomial`,
  `PaperLib.Combinatorics.map_touchardBellPolynomial`,
  `PaperLib.Combinatorics.coeff_touchardBellPolynomial`: unfolding, base identity, evaluation,
  functoriality, and Stirling coefficients for `PaperLib.Combinatorics.touchardBellPolynomial`.
- `PaperLib.Combinatorics.touchardBellPolynomial_succ_eq_X_mul_add_derivative`,
  `PaperLib.Combinatorics.touchardBellPolynomial_succ_eq_X_mul_sum_choose`,
  `PaperLib.Combinatorics.touchardBellPoly_succ_eq_sum_choose_semiring`: formal differential
  recurrence and binomial convolution recurrences over arbitrary semirings.
- `PaperLib.Complex.hasSum_touchardBellPoly`,
  `PaperLib.Complex.summable_pow_div_factorial_mul_pow`,
  `PaperLib.Complex.touchardBellPoly_eq_exp_neg_mul_tsum`,
  `PaperLib.Real.hasSum_touchardBellPoly`,
  `PaperLib.Real.summable_pow_div_factorial_mul_pow`,
  `PaperLib.Real.touchardBellPoly_eq_exp_neg_mul_tsum`,
  `PaperLib.Real.bell_eq_exp_neg_one_mul_tsum`: complex and real Dobiński formulas for $T_n$ and
  $B_n$.

## References

- G.-C. Rota, *The Number of Partitions of a Set*, Amer. Math. Monthly **71** (1964), no. 5,
  498–504, doi:10.1080/00029890.1964.11992270.
- E. T. Bell, *Exponential Polynomials*, Ann. of Math. **35** (1934), no. 2, 258–277,
  doi:10.2307/1968431.
- O. Chrysaphinou, *On Touchard polynomials*, Discrete Math. **54** (1985), no. 2, 143–152,
  doi:10.1016/0012-365x(85)90075-5.
- L. Comtet, *Advanced Combinatorics*, Springer, 1974, doi:10.1007/978-94-010-2196-8.
- J. Quaintance and H. W. Gould, *Combinatorial Identities for Stirling Numbers*, World Scientific,
  2015, doi:10.1142/9821.

## Tags

Touchard polynomials, exponential polynomials, Dobinski formula, Bell numbers, Stirling numbers
-/

public section

open Finset
open _root_.Combinatorics (touchardBellPoly touchardBellPoly_def map_touchardBellPoly)

namespace PaperLib

/-! ### Specializations, universal Touchard polynomials, and recurrences -/

namespace Combinatorics

section TouchardSemiring

variable {R : Type*} [Semiring R]

/-- Specialization at $x = 1$: $T_n(1) = B_n$ over any semiring $R$. -/
@[simp, grind =, nolint simpNF]
theorem touchardBellPoly_one_right (n : ℕ) :
    touchardBellPoly n (1 : R) = (Nat.bell n : R) := by
  rw [touchardBellPoly_def, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  simp

/-- Vanishing at $x = 0$ in positive degree: $T_{n + 1}(0) = 0$ over any semiring $R$. -/
theorem touchardBellPoly_succ_zero_right (n : ℕ) :
    touchardBellPoly (n + 1) (0 : R) = 0 := by
  rw [touchardBellPoly_def, Finset.sum_range_succ']
  simp

/-- Origin evaluation of Touchard polynomials over any semiring $R$: $T_n(0) = 1$ when $n = 0$
and $T_n(0) = 0$ when $n \ge 1$. -/
theorem touchardBellPoly_zero_eq_ite (n : ℕ) :
    touchardBellPoly n (0 : R) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [touchardBellPoly_succ_zero_right]

end TouchardSemiring

section UniversalPolynomial

/-- The universal $n$-th Touchard polynomial
$T_n(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} X^k \in R[X]$ over any semiring $R$. -/
@[expose]
noncomputable def touchardBellPolynomial (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  _root_.Combinatorics.touchardBellPoly n Polynomial.X

/-- Definitional unfolding of `PaperLib.Combinatorics.touchardBellPolynomial`. -/
theorem touchardBellPolynomial_def {R : Type*} [Semiring R] (n : ℕ) :
    touchardBellPolynomial R n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : Polynomial R) * Polynomial.X ^ k :=
  rfl

/-- Base identity $T_0(X) = 1$ in $R[X]$ over any semiring $R$. -/
@[simp, grind =]
theorem touchardBellPolynomial_zero {R : Type*} [Semiring R] :
    touchardBellPolynomial R 0 = 1 := by
  simp [touchardBellPolynomial_def]

/-- Evaluating the universal Touchard polynomial $T_n(X) \in R[X]$ at $x \in R$ recovers
`Combinatorics.touchardBellPoly n x`. -/
@[simp, grind =]
theorem eval_touchardBellPolynomial {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    (touchardBellPolynomial R n).eval x = touchardBellPoly n x := by
  rw [touchardBellPolynomial_def, touchardBellPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.C_eq_natCast, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_monomial]

/-- Semiring homomorphisms preserve universal Touchard polynomials coefficientwise. -/
@[simp]
theorem map_touchardBellPolynomial {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (touchardBellPolynomial R n).map f = touchardBellPolynomial S n := by
  simp [touchardBellPolynomial_def, Polynomial.map_sum]

/-- For every semiring $R$ and all $n, k \in \mathbb{N}$, the degree-$k$ coefficient of $T_n(X)$
equals the Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem coeff_touchardBellPolynomial {R : Type*} [Semiring R] (n k : ℕ) :
    (touchardBellPolynomial R n).coeff k = (Nat.stirlingSecond n k : R) := by
  rw [touchardBellPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]

/-- Formal differential recurrence $T_{n+1}(X) = X\bigl(T_n(X) + T_n'(X)\bigr)$ in $R[X]$ over any
semiring $R$. -/
theorem touchardBellPolynomial_succ_eq_X_mul_add_derivative {R : Type*} [Semiring R] (n : ℕ) :
    touchardBellPolynomial R (n + 1) =
      Polynomial.X * (touchardBellPolynomial R n + (touchardBellPolynomial R n).derivative) := by
  ext m
  cases m with
  | zero => simp [coeff_touchardBellPolynomial]
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_derivative,
      coeff_touchardBellPolynomial, coeff_touchardBellPolynomial, coeff_touchardBellPolynomial,
      Nat.stirlingSecond_succ_succ]
    have hmul : (Nat.stirlingSecond n (k + 1) : R) * ((k : R) + 1) =
        ((k + 1 : ℕ) : R) * (Nat.stirlingSecond n (k + 1) : R) := by
      rw [← Nat.cast_add_one, ← Nat.cast_mul, mul_comm, Nat.cast_mul]
    rw [hmul, Nat.cast_add, Nat.cast_mul, add_comm]

private lemma touchardBellPolynomial_nat_succ_eq_X_mul_sum_choose (n : ℕ) :
    touchardBellPolynomial ℕ (n + 1) =
      Polynomial.X *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : Polynomial ℕ) * touchardBellPolynomial ℕ k := by
  induction n with
  | zero =>
    ext m
    cases m with
    | zero => simp [coeff_touchardBellPolynomial]
    | succ m =>
      cases m with
      | zero => simp [coeff_touchardBellPolynomial, Nat.stirlingSecond_self]
      | succ m =>
        simp [coeff_touchardBellPolynomial, Polynomial.coeff_X,
          Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < m + 2)]
  | succ n ih =>
    -- Step 1: Differentiate `X * S_n` and rewrite `X * (S_n + S_n')` via the recurrence.
    set S : Polynomial ℕ :=
      ∑ k ∈ Finset.range (n + 1), (n.choose k : Polynomial ℕ) * touchardBellPolynomial ℕ k
    have hderiv_X_S : (Polynomial.X * S).derivative = S + Polynomial.X * S.derivative := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    have hderiv_S : S.derivative =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : Polynomial ℕ) * (touchardBellPolynomial ℕ k).derivative := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.C_eq_natCast, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
        Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
    have hX_step : Polynomial.X * (S + S.derivative) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : Polynomial ℕ) * touchardBellPolynomial ℕ (k + 1) := by
      rw [hderiv_S, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_add, mul_left_comm, ← touchardBellPolynomial_succ_eq_X_mul_add_derivative]
    -- Step 2: Shift `S_n` and combine terms via Pascal's identity.
    have hS_shift : S =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : Polynomial ℕ) * touchardBellPolynomial ℕ (k + 1) +
            touchardBellPolynomial ℕ 0 := by
      have htop : (n.choose (n + 1) : Polynomial ℕ) * touchardBellPolynomial ℕ (n + 1) = 0 := by
        simp
      rw [Finset.sum_range_succ _ n, htop, add_zero]
      simpa [S] using Finset.sum_range_succ'
        (fun k ↦ (n.choose k : Polynomial ℕ) * touchardBellPolynomial ℕ k) n
    rw [touchardBellPolynomial_succ_eq_X_mul_add_derivative (R := ℕ) (n + 1), ih, hderiv_X_S]
    congr 1
    have hcomb : Polynomial.X * S + (S + Polynomial.X * S.derivative) =
        Polynomial.X * (S + S.derivative) + S := by ring
    rw [hcomb, hX_step, hS_shift, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ, Nat.cast_add,
      add_mul, Finset.sum_add_distrib, add_assoc]

/-- Binomial convolution recurrence
$T_{n+1}(X) = X \sum_{k=0}^{n} \binom{n}{k} T_k(X)$ in $R[X]$ over any semiring $R$. -/
theorem touchardBellPolynomial_succ_eq_X_mul_sum_choose {R : Type*} [Semiring R] (n : ℕ) :
    touchardBellPolynomial R (n + 1) =
      Polynomial.X *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : Polynomial R) * touchardBellPolynomial R k := by
  have h := congrArg (Polynomial.map (Nat.castRingHom R))
    (touchardBellPolynomial_nat_succ_eq_X_mul_sum_choose n)
  simpa [Polynomial.map_sum] using h

/-- Binomial convolution recurrence
$T_{n+1}(x) = x \sum_{k=0}^{n} \binom{n}{k} T_k(x)$ for Touchard polynomial evaluations over any
semiring $R$. -/
theorem touchardBellPoly_succ_eq_sum_choose_semiring {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    touchardBellPoly (n + 1) x =
      x * ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * touchardBellPoly k x := by
  have heval := congrArg (Polynomial.eval x)
    (touchardBellPolynomial_succ_eq_X_mul_sum_choose (R := R) n)
  rw [eval_touchardBellPolynomial, Polynomial.X_mul, Polynomial.eval_mul_X,
    Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.eval_natCast_mul, eval_touchardBellPolynomial] at heval
  have hcomm : Commute (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * touchardBellPoly k x) x :=
    Commute.sum_left _ _ _ fun k _ ↦
      (Nat.cast_commute (n.choose k) x).mul_left <| by
        rw [touchardBellPoly_def]
        exact Commute.sum_left _ _ _ fun j _ ↦
          (Nat.cast_commute (Nat.stirlingSecond k j) x).mul_left (Commute.pow_left rfl j)
  exact heval.trans hcomm.eq

end UniversalPolynomial

end Combinatorics

/-! ### Complex and real Dobiński formulas -/

namespace Complex

open _root_.Complex (exp exp_add exp_eq_exp_ℂ exp_zero hasSum_re)

private lemma hasSum_pow_div_factorial_mul_descFactorial (j : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ) * (k.descFactorial j : ℂ))
      (exp z * z ^ j) := by
  rw [← hasSum_nat_add_iff' j]
  have hprefix :
      ∑ k ∈ Finset.range j, z ^ k / (k.factorial : ℂ) * (k.descFactorial j : ℂ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hk), Nat.cast_zero, mul_zero]
  rw [hprefix, sub_zero]
  have hexp : HasSum (fun m : ℕ ↦ z ^ m / (m.factorial : ℂ)) (exp z) := by
    simpa only [exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z
  refine (hexp.mul_right (z ^ j)).congr_fun fun m ↦ ?_
  have hfac : ((m.factorial : ℂ) * ((m + j).descFactorial j : ℂ)) =
      (((m + j).factorial : ℕ) : ℂ) := by
    exact_mod_cast (by
      simpa [Nat.add_sub_cancel] using Nat.factorial_mul_descFactorial (Nat.le_add_left j m))
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hmj_ne : (((m + j).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (m + j))
  rw [pow_add, ← hfac]
  field_simp [hm_ne, hmj_ne]

/-- Complex Dobiński `HasSum` identity: for all $n \in \mathbb{N}$ and $z \in \mathbb{C}$,
$\sum_{k=0}^{\infty} \frac{z^k}{k!} k^n = e^z T_n(z)$. -/
theorem hasSum_touchardBellPoly (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ) * (k : ℂ) ^ n)
      (exp z * touchardBellPoly n z) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦
          ∑ j ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n j : ℂ) *
              (z ^ k / (k.factorial : ℂ) * (k.descFactorial j : ℂ)))
        (∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℂ) * (exp z * z ^ j)) :=
    hasSum_sum fun j _ ↦
      (hasSum_pow_div_factorial_mul_descFactorial j z).mul_left (Nat.stirlingSecond n j : ℂ)
  have hrhs :
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℂ) * (exp z * z ^ j) =
        exp z * touchardBellPoly n z := by
    rw [touchardBellPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hpow : (k : ℂ) ^ n =
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℂ) * (k.descFactorial j : ℂ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n
  rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Absolute summability of the complex Dobiński moment series
$\sum_{k=0}^{\infty} \frac{z^k}{k!} k^n$ for all $n \in \mathbb{N}$ and $z \in \mathbb{C}$. -/
theorem summable_pow_div_factorial_mul_pow (n : ℕ) (z : ℂ) :
    Summable fun k : ℕ ↦ z ^ k / (k.factorial : ℂ) * (k : ℂ) ^ n :=
  (hasSum_touchardBellPoly n z).summable

/-- Complex Dobiński formula for Touchard polynomials:
$T_n(z) = e^{-z} \sum_{k=0}^{\infty} \frac{z^k}{k!} k^n$ for all $n \in \mathbb{N}$ and
$z \in \mathbb{C}$. -/
theorem touchardBellPoly_eq_exp_neg_mul_tsum (n : ℕ) (z : ℂ) :
    touchardBellPoly n z =
      exp (-z) * ∑' k : ℕ, z ^ k / (k.factorial : ℂ) * (k : ℂ) ^ n := by
  rw [(hasSum_touchardBellPoly n z).tsum_eq, ← mul_assoc, ← exp_add, neg_add_cancel,
    exp_zero, one_mul]

end Complex

namespace Real

open _root_.Real (exp exp_add exp_zero)

/-- Real Dobiński `HasSum` identity: for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$,
$\sum_{k=0}^{\infty} \frac{x^k}{k!} k^n = e^x T_n(x)$. -/
theorem hasSum_touchardBellPoly (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ) * (k : ℝ) ^ n)
      (exp x * touchardBellPoly n x) := by
  have hC := _root_.Complex.hasSum_re (Complex.hasSum_touchardBellPoly n (x : ℂ))
  have hpoly : ((touchardBellPoly n x : ℝ) : ℂ) = touchardBellPoly n (x : ℂ) :=
    map_touchardBellPoly _root_.Complex.ofRealHom n x
  have hlim : (_root_.Complex.exp (x : ℂ) * touchardBellPoly n (x : ℂ)).re =
      exp x * touchardBellPoly n x := by
    rw [← _root_.Complex.ofReal_exp, ← hpoly, ← _root_.Complex.ofReal_mul, _root_.Complex.ofReal_re]
  rw [hlim] at hC
  refine hC.congr_fun fun k ↦ ?_
  have hterm : (x : ℂ) ^ k / (k.factorial : ℂ) * (k : ℂ) ^ n =
      ((x ^ k / (k.factorial : ℝ) * (k : ℝ) ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hterm, _root_.Complex.ofReal_re]

/-- Summability of the real Dobiński moment series $\sum_{k=0}^{\infty} \frac{x^k}{k!} k^n$ for
all $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem summable_pow_div_factorial_mul_pow (n : ℕ) (x : ℝ) :
    Summable fun k : ℕ ↦ x ^ k / (k.factorial : ℝ) * (k : ℝ) ^ n :=
  (hasSum_touchardBellPoly n x).summable

/-- Real Dobiński formula for Touchard polynomials:
$T_n(x) = e^{-x} \sum_{k=0}^{\infty} \frac{x^k}{k!} k^n$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem touchardBellPoly_eq_exp_neg_mul_tsum (n : ℕ) (x : ℝ) :
    touchardBellPoly n x =
      exp (-x) * ∑' k : ℕ, x ^ k / (k.factorial : ℝ) * (k : ℝ) ^ n := by
  rw [(hasSum_touchardBellPoly n x).tsum_eq, ← mul_assoc, ← exp_add, neg_add_cancel,
    exp_zero, one_mul]

/-- Dobiński's formula for Bell numbers:
$B_n = e^{-1} \sum_{k=0}^{\infty} \frac{k^n}{k!}$ for every $n \in \mathbb{N}$. -/
theorem bell_eq_exp_neg_one_mul_tsum (n : ℕ) :
    (Nat.bell n : ℝ) = exp (-1) * ∑' k : ℕ, (k : ℝ) ^ n / (k.factorial : ℝ) := by
  rw [← Combinatorics.touchardBellPoly_one_right (R := ℝ) n,
    touchardBellPoly_eq_exp_neg_mul_tsum n 1]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [one_pow, one_div_mul_eq_div]

end Real

/-! ### Non-vacuity and separation check -/

namespace Combinatorics

private lemma touchardBellPoly_three_eq {R : Type*} [Semiring R] (x : R) :
    touchardBellPoly 3 x = x + 3 * x ^ 2 + x ^ 3 := by
  have h30 : Nat.stirlingSecond 3 0 = 0 := by decide
  have h31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have h32 : Nat.stirlingSecond 3 2 = 3 := by decide
  have h33 : Nat.stirlingSecond 3 3 = 1 := by decide
  rw [touchardBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, h30, h31, h32, h33]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat]

/- Non-vacuity and separation check for Touchard polynomials and Dobiński's formula at degree
$n = 3$ on $\mathbb{R}$ and $\mathbb{C}$: verifies $B_3 = T_3(1) = 5 \ne 22 = T_3(2)$ and the
non-real evaluation $T_3(i) = -3$ together with their convergent real and complex Dobiński series
evaluations. -/
example :
    (Nat.bell 3 : ℝ) = 5 ∧
      (touchardBellPolynomial ℝ 3).eval 2 = 22 ∧
      touchardBellPoly 3 (2 : ℝ) ≠ (Nat.bell 3 : ℝ) ∧
      _root_.Real.exp (-1) * (∑' k : ℕ, (k : ℝ) ^ 3 / (k.factorial : ℝ)) = 5 ∧
      _root_.Real.exp (-2) * (∑' k : ℕ, (2 : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ) ^ 3) = 22 ∧
      (touchardBellPolynomial ℂ 3).eval _root_.Complex.I = -3 ∧
      _root_.Complex.exp (-_root_.Complex.I) *
          (∑' k : ℕ, _root_.Complex.I ^ k / (k.factorial : ℂ) * (k : ℂ) ^ 3) = -3 := by
  have hb3 : (Nat.bell 3 : ℝ) = 5 := by
    rw [← touchardBellPoly_one_right (R := ℝ) 3, touchardBellPoly_three_eq]
    norm_num
  have ht2 : touchardBellPoly 3 (2 : ℝ) = 22 := by
    rw [touchardBellPoly_three_eq]
    norm_num
  have hti : touchardBellPoly 3 _root_.Complex.I = -3 := by
    rw [touchardBellPoly_three_eq]
    have hi3 : _root_.Complex.I ^ 3 = -_root_.Complex.I := by
      rw [pow_succ, _root_.Complex.I_sq, neg_one_mul]
    rw [_root_.Complex.I_sq, hi3]
    ring
  refine ⟨hb3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_touchardBellPolynomial, ht2]
  · rw [ht2, hb3]
    norm_num
  · rw [← Real.bell_eq_exp_neg_one_mul_tsum, hb3]
  · rw [← Real.touchardBellPoly_eq_exp_neg_mul_tsum, ht2]
  · rw [eval_touchardBellPolynomial, hti]
  · rw [← Complex.touchardBellPoly_eq_exp_neg_mul_tsum, hti]

end Combinatorics

end PaperLib
