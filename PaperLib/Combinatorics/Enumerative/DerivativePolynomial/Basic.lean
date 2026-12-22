module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Hoffman's Derivative Polynomials and Trigonometric Generating Series

This module defines Hoffman's derivative polynomials $P_n(X), Q_n(X) \in \mathbb{Z}[X]$ for the
circular tangent and secant functions, develops their algebraic properties (low-order values,
coefficient nonnegativity, exact degrees and factorial leading coefficients, parity, and algebra
evaluation recurrences), proves the $n$-th iterated derivative formulas for $\tan$ and
$(\cos \cdot)^{-1}$ over $\mathbb{C}$ and $\mathbb{R}$, and establishes Hoffman's convergent real
exponential generating functions on the sharp open interval
$\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$ under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.hoffmanP`, `PaperLib.Polynomial.hoffmanQ`,
  `PaperLib.Polynomial.hoffmanP_def`, `PaperLib.Polynomial.hoffmanQ_def`,
  `PaperLib.Polynomial.hoffmanP_zero`, `PaperLib.Polynomial.hoffmanP_succ`,
  `PaperLib.Polynomial.hoffmanQ_zero`, `PaperLib.Polynomial.hoffmanQ_succ`: Hoffman's derivative
  polynomials $P_n(X), Q_n(X) \in \mathbb{Z}[X]$ and their defining recurrences.

## Main results

* `PaperLib.Polynomial.hoffmanP_one`, `PaperLib.Polynomial.hoffmanP_two`,
  `PaperLib.Polynomial.hoffmanP_three`, `PaperLib.Polynomial.hoffmanQ_one`,
  `PaperLib.Polynomial.hoffmanQ_two`, `PaperLib.Polynomial.hoffmanQ_three`,
  `PaperLib.Polynomial.coeff_hoffmanP_nonneg`, `PaperLib.Polynomial.coeff_hoffmanQ_nonneg`,
  `PaperLib.Polynomial.natDegree_hoffmanP`, `PaperLib.Polynomial.leadingCoeff_hoffmanP`,
  `PaperLib.Polynomial.natDegree_hoffmanQ`, `PaperLib.Polynomial.leadingCoeff_hoffmanQ`,
  `PaperLib.Polynomial.hoffmanP_comp_neg_X`, `PaperLib.Polynomial.hoffmanQ_comp_neg_X`,
  `PaperLib.Polynomial.aeval_neg_hoffmanP`, `PaperLib.Polynomial.aeval_neg_hoffmanQ`,
  `PaperLib.Polynomial.aeval_hoffmanP_succ`, `PaperLib.Polynomial.aeval_hoffmanQ_succ`: low-order
  polynomials, nonnegativity, exact degrees and leading coefficients, parity, and algebra
  evaluation recurrences.
* `PaperLib.Complex.iteratedDeriv_tan_eq_hoffmanP`,
  `PaperLib.Complex.iteratedDeriv_inv_cos_eq_hoffmanQ`,
  `PaperLib.Real.iteratedDeriv_tan_eq_hoffmanP`, `PaperLib.Real.iteratedDeriv_inv_cos_eq_hoffmanQ`:
  iterated derivative formulas $\frac{\mathrm{d}^n}{\mathrm{d}x^n}\tan x = P_n(\tan x)$ and
  $\frac{\mathrm{d}^n}{\mathrm{d}x^n}(\cos x)^{-1} = Q_n(\tan x)(\cos x)^{-1}$ wherever
  $\cos x \neq 0$.
* `PaperLib.Real.cos_sub_mul_sin_pos`, `PaperLib.Real.hasSum_hoffmanP_egf`,
  `PaperLib.Real.tsum_hoffmanP_egf`, `PaperLib.Real.hasSum_hoffmanQ_egf`,
  `PaperLib.Real.tsum_hoffmanQ_egf`: positivity of $\cos z - x \sin z$ and Hoffman's exponential
  generating functions for $\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$.
* `PaperLib.Real.cos_sub_mul_sin_eq_zero_at_boundary`,
  `PaperLib.Real.cos_sub_mul_sin_eq_zero_at_neg_boundary`: boundary pole sharpness at
  $\lvert z \rvert = \pi / 2 - \lvert \arctan x \rvert$.

## References

* Michael E. Hoffman, *Derivative Polynomials for Tangent and Secant*,
  The American Mathematical Monthly (1995), doi:10.1080/00029890.1995.11990528.
* Dominique Foata and Volker Strehl, *Rearrangements of the symmetric group and enumerative
  properties of the tangent and secant numbers*, Mathematische Zeitschrift (1974),
  doi:10.1007/bf01237393.
* Richard P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  doi:10.1017/cbo9780511609589.
* Qiongqiong Pan, *A new combinatorial formula for alternating descent polynomials*,
  arXiv:2207.06212 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Topology

/-! ### Hoffman's derivative polynomials in `ℤ[X]` -/

section
open _root_.Polynomial

namespace PaperLib.Polynomial

/-- Hoffman's tangent derivative polynomials $P_n(X) \in \mathbb{Z}[X]$, defined recursively by
$P_0(X) = X$ and $P_{n+1}(X) = (1 + X^2) P_n'(X)$. -/
@[expose] noncomputable def hoffmanP : ℕ → ℤ[X]
  | 0 => X
  | n + 1 => (1 + X ^ 2) * derivative (hoffmanP n)

/-- Hoffman's secant derivative polynomials $Q_n(X) \in \mathbb{Z}[X]$, defined recursively by
$Q_0(X) = 1$ and $Q_{n+1}(X) = X Q_n(X) + (1 + X^2) Q_n'(X)$. -/
@[expose] noncomputable def hoffmanQ : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => X * hoffmanQ n + (1 + X ^ 2) * derivative (hoffmanQ n)

/-- Definitional unfolding of `PaperLib.Polynomial.hoffmanP`. -/
theorem hoffmanP_def (n : ℕ) :
    hoffmanP n = match n with
      | 0 => X
      | m + 1 => (1 + X ^ 2) * derivative (hoffmanP m) := by
  cases n <;> rfl

/-- Definitional unfolding of `PaperLib.Polynomial.hoffmanQ`. -/
theorem hoffmanQ_def (n : ℕ) :
    hoffmanQ n = match n with
      | 0 => 1
      | m + 1 => X * hoffmanQ m + (1 + X ^ 2) * derivative (hoffmanQ m) := by
  cases n <;> rfl

/-- Base value $P_0(X) = X$. -/
@[simp, grind =]
theorem hoffmanP_zero : hoffmanP 0 = X := rfl

/-- Step recurrence $P_{n+1}(X) = (1 + X^2) P_n'(X)$. -/
@[simp, grind =]
theorem hoffmanP_succ (n : ℕ) : hoffmanP (n + 1) = (1 + X ^ 2) * derivative (hoffmanP n) := rfl

/-- Base value $Q_0(X) = 1$. -/
@[simp, grind =]
theorem hoffmanQ_zero : hoffmanQ 0 = 1 := rfl

/-- Step recurrence $Q_{n+1}(X) = X Q_n(X) + (1 + X^2) Q_n'(X)$. -/
@[simp, grind =]
theorem hoffmanQ_succ (n : ℕ) :
    hoffmanQ (n + 1) = X * hoffmanQ n + (1 + X ^ 2) * derivative (hoffmanQ n) :=
  rfl

/-- Explicit formula $P_1(X) = 1 + X^2$. -/
theorem hoffmanP_one : hoffmanP 1 = 1 + X ^ 2 := by
  simp

/-- Explicit formula $P_2(X) = 2 X + 2 X^3$. -/
theorem hoffmanP_two : hoffmanP 2 = 2 * X + 2 * X ^ 3 := by
  rw [hoffmanP_succ, hoffmanP_one]
  simp only [derivative_add, derivative_one, derivative_X_pow, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, zero_add, map_ofNat]
  ring

/-- Explicit formula $P_3(X) = 2 + 8 X^2 + 6 X^4$. -/
theorem hoffmanP_three : hoffmanP 3 = 2 + 8 * X ^ 2 + 6 * X ^ 4 := by
  rw [hoffmanP_succ, hoffmanP_two]
  have hd : derivative (2 * X + 2 * X ^ 3 : ℤ[X]) = 2 + 6 * X ^ 2 := by
    ext k
    simp only [coeff_derivative, coeff_add, coeff_ofNat_mul, coeff_X, coeff_X_pow]
    rcases k with _ | _ | _ | k <;> simp
  rw [hd]
  ring

/-- Explicit formula $Q_1(X) = X$. -/
theorem hoffmanQ_one : hoffmanQ 1 = X := by
  simp

/-- Explicit formula $Q_2(X) = 1 + 2 X^2$. -/
theorem hoffmanQ_two : hoffmanQ 2 = 1 + 2 * X ^ 2 := by
  rw [hoffmanQ_succ, hoffmanQ_one, derivative_X]
  ring

/-- Explicit formula $Q_3(X) = 5 X + 6 X^3$. -/
theorem hoffmanQ_three : hoffmanQ 3 = 5 * X + 6 * X ^ 3 := by
  rw [hoffmanQ_succ, hoffmanQ_two]
  have hd : derivative (1 + 2 * X ^ 2 : ℤ[X]) = 4 * X := by
    ext k
    simp only [coeff_derivative, coeff_add, coeff_one, coeff_ofNat_mul, coeff_X, coeff_X_pow]
    rcases k with _ | _ | k <;> simp
  rw [hd]
  ring

private lemma coeff_mul_nonneg {p q : ℤ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k)
    (k : ℕ) : 0 ≤ (p * q).coeff k := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hp ij.1) (hq ij.2)

private lemma coeff_one_add_X_sq_nonneg (k : ℕ) : 0 ≤ (1 + X ^ 2 : ℤ[X]).coeff k := by
  simp only [coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> omega

private lemma coeff_X_nonneg (k : ℕ) : 0 ≤ (X : ℤ[X]).coeff k := by
  simp only [coeff_X]
  split_ifs <;> omega

/-- Every coefficient of $P_n(X)$ is nonnegative. -/
theorem coeff_hoffmanP_nonneg (n : ℕ) : ∀ k : ℕ, 0 ≤ (hoffmanP n).coeff k := by
  induction n with
  | zero => exact coeff_X_nonneg
  | succ n ih =>
    intro k
    rw [hoffmanP_succ]
    refine coeff_mul_nonneg coeff_one_add_X_sq_nonneg (fun m ↦ ?_) k
    rw [coeff_derivative]
    exact mul_nonneg (ih (m + 1)) (by positivity)

/-- Every coefficient of $Q_n(X)$ is nonnegative. -/
theorem coeff_hoffmanQ_nonneg (n : ℕ) : ∀ k : ℕ, 0 ≤ (hoffmanQ n).coeff k := by
  induction n with
  | zero =>
    intro k
    rw [hoffmanQ_zero, coeff_one]
    split_ifs <;> omega
  | succ n ih =>
    intro k
    rw [hoffmanQ_succ, coeff_add]
    refine add_nonneg (coeff_mul_nonneg coeff_X_nonneg ih k) ?_
    refine coeff_mul_nonneg coeff_one_add_X_sq_nonneg (fun m ↦ ?_) k
    rw [coeff_derivative]
    exact mul_nonneg (ih (m + 1)) (by positivity)

/-- Every coefficient of $P_n(X)$ strictly above degree $n + 1$ vanishes. -/
theorem coeff_hoffmanP_eq_zero_of_lt {n : ℕ} :
    ∀ {k : ℕ}, n + 1 < k → (hoffmanP n).coeff k = 0 := by
  induction n with
  | zero =>
    intro k hk
    rw [hoffmanP_zero, coeff_X_of_ne_one (by omega)]
  | succ n ih =>
    intro k hk
    have hmul : hoffmanP (n + 1) = derivative (hoffmanP n) + X ^ 2 * derivative (hoffmanP n) := by
      rw [hoffmanP_succ, add_mul, one_mul]
    rw [hmul, coeff_add, coeff_derivative, ih (by omega), zero_mul, zero_add]
    rcases k with _ | _ | m
    · omega
    · omega
    · simp only [pow_two, mul_assoc, coeff_X_mul, coeff_derivative]
      rw [ih (by omega), zero_mul]

/-- The coefficient of $X^{n+1}$ in $P_n(X)$ equals $n!$. -/
theorem coeff_hoffmanP_succ_self (n : ℕ) : (hoffmanP n).coeff (n + 1) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : hoffmanP (n + 1) = derivative (hoffmanP n) + X ^ 2 * derivative (hoffmanP n) := by
      rw [hoffmanP_succ, add_mul, one_mul]
    rw [hmul, coeff_add, coeff_derivative, coeff_hoffmanP_eq_zero_of_lt (by omega), zero_mul,
      zero_add]
    simp only [pow_two, mul_assoc, coeff_X_mul, coeff_derivative]
    rw [ih, Nat.factorial_succ]
    push_cast
    ring

/-- $P_n(X)$ is nonzero for every $n \in \mathbb{N}$. -/
theorem hoffmanP_ne_zero (n : ℕ) : hoffmanP n ≠ 0 := by
  intro h
  have hc := coeff_hoffmanP_succ_self n
  rw [h, coeff_zero] at hc
  exact Nat.factorial_ne_zero n (Int.ofNat_eq_zero.mp hc.symm)

/-- Exact degree $\deg P_n = n + 1$. -/
@[simp]
theorem natDegree_hoffmanP (n : ℕ) : (hoffmanP n).natDegree = n + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
    coeff_hoffmanP_eq_zero_of_lt hk) ?_
  rw [coeff_hoffmanP_succ_self]
  exact_mod_cast Nat.factorial_ne_zero n

/-- Exact leading coefficient $\mathrm{lc}(P_n) = n!$. -/
@[simp]
theorem leadingCoeff_hoffmanP (n : ℕ) : (hoffmanP n).leadingCoeff = n.factorial := by
  rw [leadingCoeff, natDegree_hoffmanP, coeff_hoffmanP_succ_self]

/-- Every coefficient of $Q_n(X)$ strictly above degree $n$ vanishes. -/
theorem coeff_hoffmanQ_eq_zero_of_lt {n : ℕ} :
    ∀ {k : ℕ}, n < k → (hoffmanQ n).coeff k = 0 := by
  induction n with
  | zero =>
    intro k hk
    rw [hoffmanQ_zero, coeff_one]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  | succ n ih =>
    intro k hk
    have hexp : hoffmanQ (n + 1) =
        X * hoffmanQ n + derivative (hoffmanQ n) + X ^ 2 * derivative (hoffmanQ n) := by
      rw [hoffmanQ_succ, add_mul, one_mul, add_assoc]
    rw [hexp, coeff_add, coeff_add]
    rcases k with _ | _ | m
    · omega
    · omega
    · simp only [coeff_X_mul, pow_two, mul_assoc, coeff_derivative]
      rw [ih (by omega), ih (by omega)]
      simp

/-- The coefficient of $X^n$ in $Q_n(X)$ equals $n!$. -/
theorem coeff_hoffmanQ_self (n : ℕ) : (hoffmanQ n).coeff n = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : hoffmanQ (n + 1) =
        X * hoffmanQ n + derivative (hoffmanQ n) + X ^ 2 * derivative (hoffmanQ n) := by
      rw [hoffmanQ_succ, add_mul, one_mul, add_assoc]
    rw [hexp, coeff_add, coeff_add, coeff_X_mul, ih, coeff_derivative,
      coeff_hoffmanQ_eq_zero_of_lt (by omega), zero_mul, add_zero]
    rcases n with _ | m
    · simp
    · simp only [pow_two, mul_assoc, coeff_X_mul, coeff_derivative]
      rw [ih]
      simp only [Nat.factorial_succ]
      push_cast
      ring

/-- $Q_n(X)$ is nonzero for every $n \in \mathbb{N}$. -/
theorem hoffmanQ_ne_zero (n : ℕ) : hoffmanQ n ≠ 0 := by
  intro h
  have hc := coeff_hoffmanQ_self n
  rw [h, coeff_zero] at hc
  exact Nat.factorial_ne_zero n (Int.ofNat_eq_zero.mp hc.symm)

/-- Exact degree $\deg Q_n = n$. -/
@[simp]
theorem natDegree_hoffmanQ (n : ℕ) : (hoffmanQ n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
    coeff_hoffmanQ_eq_zero_of_lt hk) ?_
  rw [coeff_hoffmanQ_self]
  exact_mod_cast Nat.factorial_ne_zero n

/-- Exact leading coefficient $\mathrm{lc}(Q_n) = n!$. -/
@[simp]
theorem leadingCoeff_hoffmanQ (n : ℕ) : (hoffmanQ n).leadingCoeff = n.factorial := by
  rw [leadingCoeff, natDegree_hoffmanQ, coeff_hoffmanQ_self]

private lemma comp_neg_X_derivative (p : ℤ[X]) :
    (derivative p).comp (-X) = -derivative (p.comp (-X)) := by
  have hd : derivative (p.comp (-X)) = -(derivative p).comp (-X) := by
    rw [derivative_comp, derivative_neg, derivative_X, neg_one_mul]
  rw [hd, neg_neg]

private lemma derivative_neg_one_pow_mul (k : ℕ) (p : ℤ[X]) :
    derivative ((-1) ^ k * p) = (-1) ^ k * derivative p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', neg_one_mul, neg_mul, derivative_neg, ih]
    ring

/-- Definite parity $P_n(-X) = (-1)^{n+1} P_n(X)$ in $\mathbb{Z}[X]$. -/
theorem hoffmanP_comp_neg_X (n : ℕ) :
    (hoffmanP n).comp (-X) = (-1) ^ (n + 1) * hoffmanP n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hoffmanP_succ, mul_comp, add_comp, one_comp, pow_comp, X_comp, neg_sq,
      comp_neg_X_derivative, ih, derivative_neg_one_pow_mul, pow_succ]
    ring

/-- Definite parity $Q_n(-X) = (-1)^n Q_n(X)$ in $\mathbb{Z}[X]$. -/
theorem hoffmanQ_comp_neg_X (n : ℕ) :
    (hoffmanQ n).comp (-X) = (-1) ^ n * hoffmanQ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hoffmanQ_succ, add_comp, mul_comp, mul_comp, add_comp, one_comp, pow_comp, X_comp,
      neg_sq, comp_neg_X_derivative, ih, derivative_neg_one_pow_mul, pow_succ]
    ring

section AlgebraEval

variable {A : Type*} [CommRing A]

/-- Algebra evaluation parity $P_n(-a) = (-1)^{n+1} P_n(a)$ in any commutative ring $A$. -/
theorem aeval_neg_hoffmanP (n : ℕ) (a : A) :
    aeval (-a) (hoffmanP n) = (-1) ^ (n + 1) * aeval a (hoffmanP n) := by
  have h := congrArg (aeval a) (hoffmanP_comp_neg_X n)
  simpa [aeval_comp] using h

/-- Algebra evaluation parity $Q_n(-a) = (-1)^n Q_n(a)$ in any commutative ring $A$. -/
theorem aeval_neg_hoffmanQ (n : ℕ) (a : A) :
    aeval (-a) (hoffmanQ n) = (-1) ^ n * aeval a (hoffmanQ n) := by
  have h := congrArg (aeval a) (hoffmanQ_comp_neg_X n)
  simpa [aeval_comp] using h

/-- Base algebra evaluation $P_0(a) = a$. -/
theorem aeval_hoffmanP_zero (a : A) : aeval a (hoffmanP 0) = a := by
  simp

/-- Step algebra evaluation recurrence $P_{n+1}(a) = (1 + a^2) P_n'(a)$. -/
theorem aeval_hoffmanP_succ (n : ℕ) (a : A) :
    aeval a (hoffmanP (n + 1)) = (1 + a ^ 2) * aeval a (derivative (hoffmanP n)) := by
  simp

/-- Base algebra evaluation $Q_0(a) = 1$. -/
theorem aeval_hoffmanQ_zero (a : A) : aeval a (hoffmanQ 0) = 1 := by
  simp

/-- Step algebra evaluation recurrence $Q_{n+1}(a) = a Q_n(a) + (1 + a^2) Q_n'(a)$. -/
theorem aeval_hoffmanQ_succ (n : ℕ) (a : A) :
    aeval a (hoffmanQ (n + 1)) =
      a * aeval a (hoffmanQ n) + (1 + a ^ 2) * aeval a (derivative (hoffmanQ n)) := by
  simp

end AlgebraEval

/-- Integer evaluation parity $P_n(-x) = (-1)^{n+1} P_n(x)$. -/
theorem eval_neg_hoffmanP (n : ℕ) (x : ℤ) :
    (hoffmanP n).eval (-x) = (-1) ^ (n + 1) * (hoffmanP n).eval x := by
  simpa using aeval_neg_hoffmanP n x

/-- Integer evaluation parity $Q_n(-x) = (-1)^n Q_n(x)$. -/
theorem eval_neg_hoffmanQ (n : ℕ) (x : ℤ) :
    (hoffmanQ n).eval (-x) = (-1) ^ n * (hoffmanQ n).eval x := by
  simpa using aeval_neg_hoffmanQ n x

end PaperLib.Polynomial

end

/-! ### Iterated derivatives of tangent and secant on `ℂ` and `ℝ` -/

section
open _root_.Complex
open _root_.Polynomial (aeval)

namespace PaperLib.Complex

private lemma one_div_cos_sq_eq_one_add_tan_sq {x : ℂ} (hx : cos x ≠ 0) :
    1 / cos x ^ 2 = 1 + tan x ^ 2 := by
  rw [tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hx), add_comm, sin_sq_add_cos_sq]

private lemma hasDerivAt_tan_one_add_sq {x : ℂ} (hx : cos x ≠ 0) :
    HasDerivAt tan (1 + tan x ^ 2) x :=
  one_div_cos_sq_eq_one_add_tan_sq hx ▸ hasDerivAt_tan hx

private lemma hasDerivAt_inv_cos {x : ℂ} (hx : cos x ≠ 0) :
    HasDerivAt (fun t ↦ (cos t)⁻¹) (tan x * (cos x)⁻¹) x := by
  convert (hasDerivAt_cos x).inv hx using 1
  rw [tan_eq_sin_div_cos]
  ring

/-- On $\mathbb{C}$, for every $n \in \mathbb{N}$ and every $x \in \mathbb{C}$ with
$\cos x \neq 0$, the $n$-th iterated derivative of $\tan$ at $x$ equals $P_n(\tan x)$. -/
theorem iteratedDeriv_tan_eq_hoffmanP (n : ℕ) {x : ℂ} (hx : cos x ≠ 0) :
    iteratedDeriv n tan x = aeval (tan x) (PaperLib.Polynomial.hoffmanP n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n tan =ᶠ[𝓝 x]
        fun t ↦ aeval (tan t) (PaperLib.Polynomial.hoffmanP n) :=
      (continuous_cos.continuousAt.eventually_ne hx).mono fun _ ht ↦ ih ht
    rw [congrFun iteratedDeriv_succ x, hev.deriv_eq]
    have hd := ((PaperLib.Polynomial.hoffmanP n).hasDerivAt_aeval (tan x)).comp x
      (hasDerivAt_tan_one_add_sq hx)
    exact hd.deriv.trans (by rw [PaperLib.Polynomial.aeval_hoffmanP_succ, mul_comm])

/-- On $\mathbb{C}$, for every $n \in \mathbb{N}$ and every $x \in \mathbb{C}$ with
$\cos x \neq 0$, the $n$-th iterated derivative of $t \mapsto (\cos t)^{-1}$ at $x$ equals
$Q_n(\tan x)(\cos x)^{-1}$. -/
theorem iteratedDeriv_inv_cos_eq_hoffmanQ (n : ℕ) {x : ℂ} (hx : cos x ≠ 0) :
    iteratedDeriv n (fun t ↦ (cos t)⁻¹) x =
      aeval (tan x) (PaperLib.Polynomial.hoffmanQ n) * (cos x)⁻¹ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun t ↦ (cos t)⁻¹) =ᶠ[𝓝 x]
        fun t ↦ aeval (tan t) (PaperLib.Polynomial.hoffmanQ n) * (cos t)⁻¹ :=
      (continuous_cos.continuousAt.eventually_ne hx).mono fun _ ht ↦ ih ht
    rw [congrFun iteratedDeriv_succ x, hev.deriv_eq]
    have hdQ := ((PaperLib.Polynomial.hoffmanQ n).hasDerivAt_aeval (tan x)).comp x
      (hasDerivAt_tan_one_add_sq hx)
    have hd := hdQ.mul (hasDerivAt_inv_cos hx)
    refine hd.deriv.trans ?_
    dsimp only [Function.comp_apply]
    rw [PaperLib.Polynomial.aeval_hoffmanQ_succ]
    ring

end PaperLib.Complex

end

section
open _root_.Real
open _root_.Polynomial (aeval induction_on')

namespace PaperLib.Real

private lemma hasDerivAt_tan_one_add_sq {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt tan (1 + tan x ^ 2) x := by
  have hdiv := (hasDerivAt_sin x).div (hasDerivAt_cos x) hx
  have hfun : sin / cos = tan := funext fun t ↦ (tan_eq_sin_div_cos t).symm
  rw [hfun] at hdiv
  convert hdiv using 1
  rw [tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hx)]
  congr 1
  ring

private lemma hasDerivAt_inv_cos {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (fun t ↦ (cos t)⁻¹) (tan x * (cos x)⁻¹) x := by
  convert (hasDerivAt_cos x).inv hx using 1
  rw [tan_eq_sin_div_cos]
  ring

/-- On $\mathbb{R}$, for every $n \in \mathbb{N}$ and every $x \in \mathbb{R}$ with
$\cos x \neq 0$, the $n$-th iterated derivative of $\tan$ at $x$ equals $P_n(\tan x)$. -/
theorem iteratedDeriv_tan_eq_hoffmanP (n : ℕ) {x : ℝ} (hx : cos x ≠ 0) :
    iteratedDeriv n tan x = aeval (tan x) (PaperLib.Polynomial.hoffmanP n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n tan =ᶠ[𝓝 x]
        fun t ↦ aeval (tan t) (PaperLib.Polynomial.hoffmanP n) :=
      (continuous_cos.continuousAt.eventually_ne hx).mono fun _ ht ↦ ih ht
    rw [congrFun iteratedDeriv_succ x, hev.deriv_eq]
    have hd := ((PaperLib.Polynomial.hoffmanP n).hasDerivAt_aeval (tan x)).comp x
      (hasDerivAt_tan_one_add_sq hx)
    exact hd.deriv.trans (by rw [PaperLib.Polynomial.aeval_hoffmanP_succ, mul_comm])

/-- On $\mathbb{R}$, for every $n \in \mathbb{N}$ and every $x \in \mathbb{R}$ with
$\cos x \neq 0$, the $n$-th iterated derivative of $t \mapsto (\cos t)^{-1}$ at $x$ equals
$Q_n(\tan x)(\cos x)^{-1}$. -/
theorem iteratedDeriv_inv_cos_eq_hoffmanQ (n : ℕ) {x : ℝ} (hx : cos x ≠ 0) :
    iteratedDeriv n (fun t ↦ (cos t)⁻¹) x =
      aeval (tan x) (PaperLib.Polynomial.hoffmanQ n) * (cos x)⁻¹ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun t ↦ (cos t)⁻¹) =ᶠ[𝓝 x]
        fun t ↦ aeval (tan t) (PaperLib.Polynomial.hoffmanQ n) * (cos t)⁻¹ :=
      (continuous_cos.continuousAt.eventually_ne hx).mono fun _ ht ↦ ih ht
    rw [congrFun iteratedDeriv_succ x, hev.deriv_eq]
    have hdQ := ((PaperLib.Polynomial.hoffmanQ n).hasDerivAt_aeval (tan x)).comp x
      (hasDerivAt_tan_one_add_sq hx)
    have hd := hdQ.mul (hasDerivAt_inv_cos hx)
    refine hd.deriv.trans ?_
    dsimp only [Function.comp_apply]
    rw [PaperLib.Polynomial.aeval_hoffmanQ_succ]
    ring

/-! ### Hoffman's exponential generating functions -/

private lemma cos_sub_tan_mul_sin {θ : ℝ} (hθ : cos θ ≠ 0) (z : ℝ) :
    cos z - tan θ * sin z = cos (θ + z) / cos θ := by
  rw [tan_eq_sin_div_cos, cos_add]
  field_simp [hθ]

private lemma cos_sub_mul_sin_eq_div_cos_arctan (x z : ℝ) :
    cos z - x * sin z = cos (arctan x + z) / cos (arctan x) := by
  simpa [tan_arctan] using cos_sub_tan_mul_sin (cos_arctan_pos x).ne' z

private lemma tan_add_eq_sin_cos_div {θ : ℝ} (hθ : cos θ ≠ 0) (z : ℝ) :
    tan (θ + z) = (sin z + tan θ * cos z) / (cos z - tan θ * sin z) := by
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_add, cos_add]
  field_simp [hθ]
  ring

private lemma tan_arctan_add_eq (x z : ℝ) :
    tan (arctan x + z) = (sin z + x * cos z) / (cos z - x * sin z) := by
  simpa [tan_arctan] using tan_add_eq_sin_cos_div (cos_arctan_pos x).ne' z

/-- For any $x, z \in \mathbb{R}$ with $\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$, the
denominator $\cos z - x \sin z$ is strictly positive. -/
theorem cos_sub_mul_sin_pos {x z : ℝ} (hz : |z| < _root_.Real.pi / 2 - |arctan x|) :
    0 < cos z - x * sin z := by
  rw [cos_sub_mul_sin_eq_div_cos_arctan]
  refine div_pos (cos_pos_of_mem_Ioo ?_) (cos_arctan_pos x)
  have habs : |arctan x + z| < _root_.Real.pi / 2 := by
    have htri : |arctan x + z| ≤ |arctan x| + |z| := abs_add_le (arctan x) z
    linarith
  exact abs_lt.mp habs

private lemma complex_cos_ne_zero_on_arctan_ball (x : ℝ) {w : ℂ}
    (hw : w ∈ Metric.ball (arctan x : ℂ) (_root_.Real.pi / 2 - |arctan x|)) :
    _root_.Complex.cos w ≠ 0 := by
  rw [Metric.mem_ball, _root_.Complex.dist_eq] at hw
  have hre_diff : |w.re - arctan x| ≤ ‖w - (arctan x : ℂ)‖ := by
    simpa [_root_.Complex.sub_re] using _root_.Complex.abs_re_le_norm (w - (arctan x : ℂ))
  have hw_re : |w.re| < _root_.Real.pi / 2 := by
    have htri : |w.re| ≤ |arctan x| + |w.re - arctan x| := by
      simpa using abs_add_le (arctan x) (w.re - arctan x)
    linarith
  intro hzero
  rcases _root_.Complex.cos_eq_zero_iff.mp hzero with ⟨k, rfl⟩
  have hcast : (((2 * (k : ℝ) + 1) * _root_.Real.pi / 2 : ℝ) : ℂ) =
      (2 * k + 1) * _root_.Real.pi / 2 := by
    push_cast
    rfl
  rw [← hcast, _root_.Complex.ofReal_re] at hw_re
  have hk_ne : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hk_abs : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by
    have h1 : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs hk_ne
    exact_mod_cast h1
  have hpi2 : 0 < _root_.Real.pi / 2 := pi_div_two_pos
  have hge : _root_.Real.pi / 2 ≤ |(2 * (k : ℝ) + 1) * _root_.Real.pi / 2| := by
    rw [mul_div_assoc, abs_mul, abs_of_pos hpi2]
    nlinarith
  linarith

private lemma aeval_ofReal_int_poly (x : ℝ) (p : ℤ[X]) :
    aeval (x : ℂ) p = ((aeval x p : ℝ) : ℂ) := by
  induction p using induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

/-- Hoffman's exponential generating function (`HasSum` form) for $P_n(x)$: for all
$x, z \in \mathbb{R}$ with $\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$,
\[
  \sum_{n=0}^{\infty} P_n(x) \frac{z^n}{n!} = \frac{\sin z + x \cos z}{\cos z - x \sin z}.
\] -/
theorem hasSum_hoffmanP_egf {x z : ℝ} (hz : |z| < _root_.Real.pi / 2 - |arctan x|) :
    HasSum (fun n : ℕ ↦ aeval x (PaperLib.Polynomial.hoffmanP n) * z ^ n / n.factorial)
      ((sin z + x * cos z) / (cos z - x * sin z)) := by
  set θ : ℝ := arctan x
  set r : ℝ := _root_.Real.pi / 2 - |θ|
  have hdiff : DifferentiableOn ℂ _root_.Complex.tan (Metric.ball (θ : ℂ) r) := fun w hw ↦
    (_root_.Complex.hasDerivAt_tan
      (complex_cos_ne_zero_on_arctan_ball x hw)).differentiableAt.differentiableWithinAt
  have hmem : ((θ + z : ℝ) : ℂ) ∈ Metric.ball (θ : ℂ) r := by
    rw [Metric.mem_ball, _root_.Complex.dist_eq]
    have hsub : ((θ + z : ℝ) : ℂ) - (θ : ℂ) = (z : ℂ) := by push_cast; ring
    simpa [hsub, _root_.Complex.norm_real] using hz
  have hsumC := _root_.Complex.hasSum_taylorSeries_on_ball hdiff hmem
  have hcosθ_ne : _root_.Complex.cos (θ : ℂ) ≠ 0 := by
    rw [← _root_.Complex.ofReal_cos]
    exact _root_.Complex.ofReal_ne_zero.mpr (cos_arctan_pos x).ne'
  have hre := _root_.Complex.reCLM.hasSum hsumC
  rw [← tan_arctan_add_eq x z]
  convert hre using 1
  · ext n
    have hsub : ((θ + z : ℝ) : ℂ) - (θ : ℂ) = (z : ℂ) := by push_cast; ring
    rw [PaperLib.Complex.iteratedDeriv_tan_eq_hoffmanP n hcosθ_ne, ← _root_.Complex.ofReal_tan,
      tan_arctan x, aeval_ofReal_int_poly, hsub, smul_eq_mul, smul_eq_mul]
    have hcast : ((n.factorial : ℂ)⁻¹ * ((z : ℂ) ^ n *
        ((aeval x (PaperLib.Polynomial.hoffmanP n) : ℝ) : ℂ))) =
        ((aeval x (PaperLib.Polynomial.hoffmanP n) * z ^ n / n.factorial : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, _root_.Complex.reCLM_apply, _root_.Complex.ofReal_re]
  · rw [← _root_.Complex.ofReal_tan, _root_.Complex.reCLM_apply, _root_.Complex.ofReal_re]

/-- Summability of Hoffman's exponential generating series for $P_n(x)$ whenever
$\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$. -/
theorem summable_hoffmanP_egf {x z : ℝ} (hz : |z| < _root_.Real.pi / 2 - |arctan x|) :
    Summable (fun n : ℕ ↦ aeval x (PaperLib.Polynomial.hoffmanP n) * z ^ n / n.factorial) :=
  (hasSum_hoffmanP_egf hz).summable

/-- Hoffman's exponential generating function (`tsum` form) for $P_n(x)$ whenever
$\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$. -/
theorem tsum_hoffmanP_egf {x z : ℝ} (hz : |z| < _root_.Real.pi / 2 - |arctan x|) :
    (∑' n : ℕ, aeval x (PaperLib.Polynomial.hoffmanP n) * z ^ n / n.factorial) =
      (sin z + x * cos z) / (cos z - x * sin z) :=
  (hasSum_hoffmanP_egf hz).tsum_eq

/-- Hoffman's exponential generating function (`HasSum` form) for $Q_n(x)$: for all
$x, z \in \mathbb{R}$ with $\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$,
\[
  \sum_{n=0}^{\infty} Q_n(x) \frac{z^n}{n!} = \frac{1}{\cos z - x \sin z}.
\] -/
theorem hasSum_hoffmanQ_egf {x z : ℝ} (hz : |z| < _root_.Real.pi / 2 - |arctan x|) :
    HasSum (fun n : ℕ ↦ aeval x (PaperLib.Polynomial.hoffmanQ n) * z ^ n / n.factorial)
      (1 / (cos z - x * sin z)) := by
  set θ : ℝ := arctan x
  set r : ℝ := _root_.Real.pi / 2 - |θ|
  have hdiff : DifferentiableOn ℂ (fun w ↦ (_root_.Complex.cos w)⁻¹) (Metric.ball (θ : ℂ) r) :=
    fun w hw ↦ ((_root_.Complex.hasDerivAt_cos w).inv
      (complex_cos_ne_zero_on_arctan_ball x hw)).differentiableAt.differentiableWithinAt
  have hmem : ((θ + z : ℝ) : ℂ) ∈ Metric.ball (θ : ℂ) r := by
    rw [Metric.mem_ball, _root_.Complex.dist_eq]
    have hsub : ((θ + z : ℝ) : ℂ) - (θ : ℂ) = (z : ℂ) := by push_cast; ring
    simpa [hsub, _root_.Complex.norm_real] using hz
  have hsumC := _root_.Complex.hasSum_taylorSeries_on_ball hdiff hmem
  have hcosθ_pos : 0 < cos θ := cos_arctan_pos x
  have hcosθ_ne : _root_.Complex.cos (θ : ℂ) ≠ 0 := by
    rw [← _root_.Complex.ofReal_cos]
    exact _root_.Complex.ofReal_ne_zero.mpr hcosθ_pos.ne'
  have hre := (_root_.Complex.reCLM.hasSum hsumC).mul_left (cos θ)
  convert hre using 1
  · ext n
    have hsub : ((θ + z : ℝ) : ℂ) - (θ : ℂ) = (z : ℂ) := by push_cast; ring
    rw [PaperLib.Complex.iteratedDeriv_inv_cos_eq_hoffmanQ n hcosθ_ne,
      ← _root_.Complex.ofReal_tan, tan_arctan x, ← _root_.Complex.ofReal_cos,
      ← _root_.Complex.ofReal_inv, aeval_ofReal_int_poly, hsub, smul_eq_mul, smul_eq_mul]
    have hcast : ((n.factorial : ℂ)⁻¹ * ((z : ℂ) ^ n *
        (((aeval x (PaperLib.Polynomial.hoffmanQ n) : ℝ) : ℂ) *
          (((cos θ)⁻¹ : ℝ) : ℂ)))) =
        ((aeval x (PaperLib.Polynomial.hoffmanQ n) * (cos θ)⁻¹ * z ^ n /
          n.factorial : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, _root_.Complex.reCLM_apply, _root_.Complex.ofReal_re]
    field_simp [hcosθ_pos.ne']
  · rw [← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_inv, _root_.Complex.reCLM_apply,
      _root_.Complex.ofReal_re, cos_sub_mul_sin_eq_div_cos_arctan]
    change 1 / (cos (θ + z) / cos θ) = cos θ * (cos (θ + z))⁻¹
    rw [one_div_div, div_eq_mul_inv]

/-- Summability of Hoffman's exponential generating series for $Q_n(x)$ whenever
$\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$. -/
theorem summable_hoffmanQ_egf {x z : ℝ} (hz : |z| < _root_.Real.pi / 2 - |arctan x|) :
    Summable (fun n : ℕ ↦ aeval x (PaperLib.Polynomial.hoffmanQ n) * z ^ n / n.factorial) :=
  (hasSum_hoffmanQ_egf hz).summable

/-- Hoffman's exponential generating function (`tsum` form) for $Q_n(x)$ whenever
$\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$. -/
theorem tsum_hoffmanQ_egf {x z : ℝ} (hz : |z| < _root_.Real.pi / 2 - |arctan x|) :
    (∑' n : ℕ, aeval x (PaperLib.Polynomial.hoffmanQ n) * z ^ n / n.factorial) =
      1 / (cos z - x * sin z) :=
  (hasSum_hoffmanQ_egf hz).tsum_eq

/-! ### Boundary sharpness and non-vacuity witnesses -/

/-- Boundary sharpness at $z = \pi / 2 - \arctan x$: the denominator $\cos z - x \sin z$ of
Hoffman's exponential generating functions vanishes identically, witnessing a real pole at
$\lvert z \rvert = \pi / 2 - \lvert \arctan x \rvert$ whenever $x \ge 0$. -/
theorem cos_sub_mul_sin_eq_zero_at_boundary (x : ℝ) :
    cos (_root_.Real.pi / 2 - arctan x) - x * sin (_root_.Real.pi / 2 - arctan x) = 0 := by
  rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
  have hx : x * cos (arctan x) = sin (arctan x) := by
    have h := tan_eq_sin_div_cos (arctan x)
    rw [tan_arctan] at h
    exact (eq_div_iff (cos_arctan_pos x).ne').mp h
  linarith

/-- Boundary sharpness at $z = -\pi / 2 - \arctan x$: the denominator $\cos z - x \sin z$ vanishes
identically, witnessing a real pole at $\lvert z \rvert = \pi / 2 - \lvert \arctan x \rvert$
whenever $x \le 0$. -/
theorem cos_sub_mul_sin_eq_zero_at_neg_boundary (x : ℝ) :
    cos (-(_root_.Real.pi / 2) - arctan x) - x * sin (-(_root_.Real.pi / 2) - arctan x) = 0 := by
  have hc : cos (-(_root_.Real.pi / 2) - arctan x) = -sin (arctan x) := by
    rw [show -(_root_.Real.pi / 2) - arctan x = -(_root_.Real.pi / 2 + arctan x) by ring, cos_neg,
      add_comm, cos_add_pi_div_two]
  have hs : sin (-(_root_.Real.pi / 2) - arctan x) = -cos (arctan x) := by
    rw [show -(_root_.Real.pi / 2) - arctan x = -(_root_.Real.pi / 2 + arctan x) by ring, sin_neg,
      add_comm, sin_add_pi_div_two]
  rw [hc, hs]
  have hx : x * cos (arctan x) = sin (arctan x) := by
    have h := tan_eq_sin_div_cos (arctan x)
    rw [tan_arctan] at h
    exact (eq_div_iff (cos_arctan_pos x).ne').mp h
  linarith

/-- Intended-domain non-vacuity: for every $x \in \mathbb{R}$, there exists a nonzero real shift
$z \neq 0$ inside the open convergence disk $\lvert z \rvert < \pi / 2 - \lvert \arctan x \rvert$
where $\cos z - x \sin z > 0$. -/
private theorem exists_hoffman_egf_domain_witness (x : ℝ) :
    ∃ z : ℝ, z ≠ 0 ∧ |z| < _root_.Real.pi / 2 - |arctan x| ∧ 0 < cos z - x * sin z := by
  have hr : 0 < _root_.Real.pi / 2 - |arctan x| := by
    have hmem := arctan_mem_Ioo x
    rw [sub_pos, abs_lt]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  refine ⟨(_root_.Real.pi / 2 - |arctan x|) / 2, by positivity, ?_, ?_⟩
  · rw [abs_of_pos (half_pos hr)]
    linarith
  · refine cos_sub_mul_sin_pos ?_
    rw [abs_of_pos (half_pos hr)]
    linarith

end PaperLib.Real

end
