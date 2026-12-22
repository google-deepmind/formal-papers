module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Tactic.Ring
import PaperLib.RingTheory.HabiroRing.QMultinomial

/-!
# Combinatorial $q$-Numbers, $q$-Factorials, Finite $q$-Pochhammer Symbols, and Gaussian Binomials

This module exposes the combinatorial $q$-analogue suite in `Combinatorics.QAnalogue` as direct
wrappers around the canonical characteristic-free definitions in
`PaperLib.RingTheory.HabiroRing.QAnalogue` (`QAnalogue.qInt`, `QAnalogue.qFactorial`,
`QAnalogue.qPochhammer`, `QAnalogue.polyQBinom`, and `QAnalogue.qBinom`), together with bridges to
`PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial`.

## Main declarations

- `Combinatorics.QAnalogue.qNat`: alias for `QAnalogue.qInt`, the $q$-integer
  $[n]_q = \sum_{i = 0}^{n - 1} q^i$ over any semiring $R$.
- `Combinatorics.QAnalogue.qFact`: alias for `QAnalogue.qFactorial`, the $q$-factorial
  $[n]_q! = \prod_{k = 1}^{n} [k]_q$ over any commutative semiring $R$.
- `Combinatorics.QAnalogue.qPochhammerFin`: alias for `QAnalogue.qPochhammer`, the finite
  $q$-Pochhammer symbol $(a; q)_n = \prod_{k = 0}^{n - 1} (1 - a q^k)$ over any
  commutative ring $R$.
- `Combinatorics.QAnalogue.qChoosePoly`, `Combinatorics.QAnalogue.qChoose`: aliases for
  `QAnalogue.polyQBinom ℕ` and `QAnalogue.qBinom`, the universal Gaussian $q$-binomial polynomial
  $\binom{n}{k}_X \in \mathbb{N}[X]$ and its canonical evaluation $\binom{n}{k}_q$ in any
  semiring $R$.
- `Combinatorics.QAnalogue.qChoose_succ_succ`, `Combinatorics.QAnalogue.qChoose_succ_succ_dual`,
  `Combinatorics.QAnalogue.map_qChoose`, `Combinatorics.QAnalogue.qChoose_eval_one`,
  `Combinatorics.QAnalogue.qChoose_symm`, `Combinatorics.QAnalogue.qChoose_mul_qFact_mul_qFact`:
  both $q$-Pascal recurrences, ring-homomorphism naturality, $q = 1$ specialization, reflection
  symmetry, and the denominator-cleared $q$-factorial product formula.
- `Combinatorics.QAnalogue.monic_qChoosePoly`, `Combinatorics.QAnalogue.natDegree_qChoosePoly`,
  `Combinatorics.QAnalogue.monic_qChoose_X`, `Combinatorics.QAnalogue.natDegree_qChoose_X`,
  `Combinatorics.QAnalogue.coeff_qChoose_X_nonneg`: monicity, exact degree $k (n - k)$, and
  coefficient nonnegativity of the Gaussian $q$-binomial polynomials.

## References

* Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, *Achieving the Exactly Optimal Privacy-Utility
  Trade-Off With Low Communication Cost via Shared Randomness*, arXiv:2307.03962 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.QAnalogue

section QNat

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The $q$-analogue of a natural number $n \in \mathbb{N}$ in a semiring `R`, defined as
`QAnalogue.qInt q n` ($[n]_q = \sum_{i = 0}^{n - 1} q^i$). -/
@[expose] def qNat (q : R) (n : ℕ) : R := _root_.QAnalogue.qInt q n

/-- Explicit unfolding of `Combinatorics.QAnalogue.qNat` as a finite geometric sum. -/
theorem qNat_def (q : R) (n : ℕ) : qNat q n = ∑ i ∈ Finset.range n, q ^ i := rfl

/-- Bridge identifying `Combinatorics.QAnalogue.qNat` with `QAnalogue.qInt`. -/
theorem qNat_eq_habiro_qInt (q : R) (n : ℕ) : qNat q n = _root_.QAnalogue.qInt q n := rfl

/-- Base case $[0]_q = 0$ in a semiring `R`. -/
@[simp, grind =]
theorem qNat_zero (q : R) : qNat q 0 = 0 := _root_.QAnalogue.qInt_zero q

/-- Evaluation $[1]_q = 1$ in a semiring `R`. -/
@[simp, grind =]
theorem qNat_one_right (q : R) : qNat q 1 = 1 := _root_.QAnalogue.qInt_one_right q

/-- Specialization $[n]_1 = n$ at $q = 1$ in a semiring `R`. -/
@[simp, grind =]
theorem qNat_one_left (n : ℕ) : qNat (1 : R) n = (n : R) := _root_.QAnalogue.qInt_one_left n

/-- Specialization $[n + 1]_0 = 1$ at $q = 0$ in a semiring `R`. -/
@[simp, grind =]
theorem qNat_zero_left_succ (n : ℕ) : qNat (0 : R) (n + 1) = 1 :=
  _root_.QAnalogue.qInt_zero_succ n

/-- Right-step recurrence $[n + 1]_q = [n]_q + q^n$ in a semiring `R`. -/
theorem qNat_succ (q : R) (n : ℕ) : qNat q (n + 1) = qNat q n + q ^ n :=
  _root_.QAnalogue.qInt_succ q n

/-- Left-step recurrence $[n + 1]_q = 1 + q [n]_q$ in a semiring `R`. -/
theorem qNat_succ' (q : R) (n : ℕ) : qNat q (n + 1) = 1 + q * qNat q n :=
  _root_.QAnalogue.qInt_succ' q n

/-- Addition law $[m + n]_q = [m]_q + q^m [n]_q$ in a semiring `R`. -/
theorem qNat_add (q : R) (m n : ℕ) : qNat q (m + n) = qNat q m + q ^ m * qNat q n :=
  _root_.QAnalogue.qInt_add q m n

/-- Multiplicative composition law $[m n]_q = [m]_q [n]_{q^m}$ in a semiring `R`. -/
theorem qNat_mul (q : R) (m n : ℕ) : qNat q (m * n) = qNat q m * qNat (q ^ m) n :=
  _root_.QAnalogue.qInt_mul q m n

/-- Every semiring homomorphism preserves `Combinatorics.QAnalogue.qNat`. -/
theorem map_qNat (f : R →+* S) (q : R) (n : ℕ) : f (qNat q n) = qNat (f q) n :=
  _root_.QAnalogue.map_qInt f q n

/-- In any semiring `R`, $q$ commutes multiplicatively with $[n]_q$. -/
theorem commute_qNat (q : R) (n : ℕ) : Commute q (qNat q n) :=
  _root_.QAnalogue.commute_qInt q n

/-- Left telescoping identity $(1 - q) [n]_q = 1 - q^n$ in any ring `A`. -/
theorem one_sub_mul_qNat {A : Type*} [Ring A] (q : A) (n : ℕ) :
    (1 - q) * qNat q n = 1 - q ^ n :=
  _root_.QAnalogue.one_sub_mul_qInt q n

/-- Right telescoping identity $[n]_q (q - 1) = q^n - 1$ in any ring `A`. -/
theorem qNat_mul_sub_one {A : Type*} [Ring A] (q : A) (n : ℕ) :
    qNat q n * (q - 1) = q ^ n - 1 :=
  _root_.QAnalogue.qInt_mul_sub_one q n

/-- For natural numbers $q, n \in \mathbb{N}$ with $n > 0$, $[n]_q > 0$. -/
theorem qNat_pos (q : ℕ) {n : ℕ} (hn : 0 < n) : 0 < qNat q n :=
  _root_.QAnalogue.qInt_pos q hn

end QNat

section QFact

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The $q$-factorial $[n]_q! = \prod_{k = 1}^{n} [k]_q$ over a commutative semiring `R`,
defined as `QAnalogue.qFactorial q n`. -/
@[expose] def qFact (q : R) (n : ℕ) : R := _root_.QAnalogue.qFactorial q n

/-- Explicit unfolding of `Combinatorics.QAnalogue.qFact` as a product over `Finset.Icc 1 n`. -/
theorem qFact_def (q : R) (n : ℕ) : qFact q n = ∏ k ∈ Finset.Icc 1 n, qNat q k :=
  _root_.QAnalogue.qFactorial_eq_prod_Icc q n

/-- Bridge identifying `Combinatorics.QAnalogue.qFact` with `QAnalogue.qFactorial`. -/
theorem qFact_eq_habiro_qFactorial (q : R) (n : ℕ) :
    qFact q n = _root_.QAnalogue.qFactorial q n := rfl

/-- Base case $[0]_q! = 1$ in a commutative semiring `R`. -/
@[simp, grind =]
theorem qFact_zero (q : R) : qFact q 0 = 1 := _root_.QAnalogue.qFactorial_zero q

/-- Evaluation $[1]_q! = 1$ in a commutative semiring `R`. -/
@[simp, grind =]
theorem qFact_one_right (q : R) : qFact q 1 = 1 := _root_.QAnalogue.qFactorial_one_right q

/-- Step recurrence $[n + 1]_q! = [n]_q! [n + 1]_q$ in a commutative semiring `R`. -/
theorem qFact_succ (q : R) (n : ℕ) : qFact q (n + 1) = qFact q n * qNat q (n + 1) :=
  _root_.QAnalogue.qFactorial_succ q n

/-- Product representation $[n]_q! = \prod_{k = 0}^{n - 1} [k + 1]_q$ over `Finset.range n`. -/
theorem qFact_eq_prod_range (q : R) (n : ℕ) :
    qFact q n = ∏ k ∈ Finset.range n, qNat q (k + 1) :=
  _root_.QAnalogue.qFactorial_def q n

/-- Specialization $[n]_1! = n!$ at $q = 1$ in a commutative semiring `R`. -/
@[simp, grind =]
theorem qFact_one_left (n : ℕ) : qFact (1 : R) n = (n.factorial : R) :=
  _root_.QAnalogue.qFactorial_one_left n

/-- Every semiring homomorphism between commutative semirings preserves `qFact`. -/
theorem map_qFact (f : R →+* S) (q : R) (n : ℕ) : f (qFact q n) = qFact (f q) n :=
  _root_.QAnalogue.map_qFactorial f q n

/-- For all natural numbers $q, n \in \mathbb{N}$, $[n]_q! > 0$. -/
theorem qFact_pos (q n : ℕ) : 0 < qFact q n :=
  _root_.QAnalogue.qFactorial_pos q n

end QFact

section QPochhammerFin

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The finite $q$-Pochhammer symbol $(a; q)_n = \prod_{k = 0}^{n - 1} (1 - a q^k)$ over a
commutative ring `R`, defined as `QAnalogue.qPochhammer a q n`. -/
@[expose] def qPochhammerFin (a q : R) (n : ℕ) : R := _root_.QAnalogue.qPochhammer a q n

/-- Explicit unfolding of `Combinatorics.QAnalogue.qPochhammerFin`. -/
theorem qPochhammerFin_def (a q : R) (n : ℕ) :
    qPochhammerFin a q n = ∏ k ∈ Finset.range n, (1 - a * q ^ k) := rfl

/-- Bridge identifying `Combinatorics.QAnalogue.qPochhammerFin` with `QAnalogue.qPochhammer`. -/
theorem qPochhammerFin_eq_habiro (a q : R) (n : ℕ) :
    qPochhammerFin a q n = _root_.QAnalogue.qPochhammer a q n := rfl

/-- Empty product base case $(a; q)_0 = 1$ in a commutative ring `R`. -/
@[simp, grind =]
theorem qPochhammerFin_zero (a q : R) : qPochhammerFin a q 0 = 1 :=
  _root_.QAnalogue.qPochhammer_zero a q

/-- Length-one evaluation $(a; q)_1 = 1 - a$ in a commutative ring `R`. -/
@[simp, grind =]
theorem qPochhammerFin_one (a q : R) : qPochhammerFin a q 1 = 1 - a :=
  _root_.QAnalogue.qPochhammer_one a q

/-- Right-step recurrence $(a; q)_{n + 1} = (a; q)_n (1 - a q^n)$ in a commutative ring `R`. -/
theorem qPochhammerFin_succ (a q : R) (n : ℕ) :
    qPochhammerFin a q (n + 1) = qPochhammerFin a q n * (1 - a * q ^ n) :=
  _root_.QAnalogue.qPochhammer_succ_right a q n

/-- Left-step recurrence $(a; q)_{n + 1} = (1 - a) (a q; q)_n$ in a commutative ring `R`. -/
theorem qPochhammerFin_succ_left (a q : R) (n : ℕ) :
    qPochhammerFin a q (n + 1) = (1 - a) * qPochhammerFin (a * q) q n :=
  _root_.QAnalogue.qPochhammer_succ_left a q n

/-- Shift-product identity $(a; q)_{m + n} = (a; q)_m (a q^m; q)_n$ in a commutative ring `R`. -/
theorem qPochhammerFin_add (a q : R) (m n : ℕ) :
    qPochhammerFin a q (m + n) = qPochhammerFin a q m * qPochhammerFin (a * q ^ m) q n :=
  _root_.QAnalogue.qPochhammer_add a q m n

/-- Specialization $(0; q)_n = 1$ in a commutative ring `R`. -/
@[simp, grind =]
theorem qPochhammerFin_zero_left (q : R) (n : ℕ) : qPochhammerFin 0 q n = 1 :=
  _root_.QAnalogue.qPochhammer_zero_left q n

/-- Specialization $(a; 1)_n = (1 - a)^n$ in a commutative ring `R`. -/
@[simp, grind =]
theorem qPochhammerFin_one_right (a : R) (n : ℕ) : qPochhammerFin a 1 n = (1 - a) ^ n :=
  _root_.QAnalogue.qPochhammer_one_right a n

/-- Every ring homomorphism between commutative rings preserves `qPochhammerFin`. -/
theorem map_qPochhammerFin (f : R →+* S) (a q : R) (n : ℕ) :
    f (qPochhammerFin a q n) = qPochhammerFin (f a) (f q) n :=
  _root_.QAnalogue.map_qPochhammer f a q n

/-- Factorization $(q; q)_n = (1 - q)^n [n]_q!$ relating the finite $q$-Pochhammer symbol and the
$q$-factorial in a commutative ring `R`. -/
theorem qPochhammerFin_self_eq_one_sub_pow_mul_qFact (q : R) (n : ℕ) :
    qPochhammerFin q q n = (1 - q) ^ n * qFact q n :=
  _root_.QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q n

end QPochhammerFin

section QChoosePolyAndEval

open scoped Polynomial

/-- The universal Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in \mathbb{N}[X]$, defined as
`QAnalogue.polyQBinom ℕ n k`. -/
@[expose] noncomputable def qChoosePoly (n k : ℕ) : ℕ[X] :=
  _root_.QAnalogue.polyQBinom ℕ n k

/-- Explicit structural unfolding of `Combinatorics.QAnalogue.qChoosePoly`. -/
theorem qChoosePoly_def (n k : ℕ) :
    qChoosePoly n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 => Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1) + qChoosePoly n k := by
  cases n <;> cases k <;> rfl

/-- Right-zero boundary value $\binom{n}{0}_X = 1$ in $\mathbb{N}[X]$. -/
@[simp, grind =]
theorem qChoosePoly_zero_right (n : ℕ) : qChoosePoly n 0 = 1 :=
  _root_.QAnalogue.polyQBinom_zero_right ℕ n

/-- Left-zero boundary value $\binom{0}{k + 1}_X = 0$ in $\mathbb{N}[X]$. -/
@[grind =]
theorem qChoosePoly_zero_left_succ (k : ℕ) : qChoosePoly 0 (k + 1) = 0 :=
  _root_.QAnalogue.polyQBinom_zero_left_succ ℕ k

/-- Primary $q$-Pascal recurrence for `Combinatorics.QAnalogue.qChoosePoly` in $\mathbb{N}[X]$. -/
theorem qChoosePoly_succ_succ (n k : ℕ) :
    qChoosePoly (n + 1) (k + 1) =
      Polynomial.X ^ (k + 1) * qChoosePoly n (k + 1) + qChoosePoly n k :=
  _root_.QAnalogue.polyQBinom_succ_succ ℕ n k

/-- Bridge identifying `Combinatorics.QAnalogue.qChoosePoly` with `QAnalogue.polyQBinom ℕ`. -/
theorem qChoosePoly_eq_habiro_polyQBinom (n k : ℕ) :
    qChoosePoly n k = _root_.QAnalogue.polyQBinom ℕ n k := rfl

/-- The Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ in any associative unital semiring `R`,
defined as `QAnalogue.qBinom q n k`. -/
@[expose] noncomputable def qChoose {R : Type*} [Semiring R] (q : R) (n k : ℕ) : R :=
  _root_.QAnalogue.qBinom q n k

/-- Explicit unfolding of `Combinatorics.QAnalogue.qChoose` via `Polynomial.aeval`. -/
theorem qChoose_def {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qChoose q n k = Polynomial.aeval q (qChoosePoly n k) :=
  (_root_.QAnalogue.aeval_polyQBinom q n k).symm

/-- Bridge identifying `Combinatorics.QAnalogue.qChoose` with `QAnalogue.qBinom`. -/
theorem qChoose_eq_habiro_qBinom {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qChoose q n k = _root_.QAnalogue.qBinom q n k := rfl

/-- Bridge identifying `Combinatorics.QAnalogue.qChoose` with the linear-algebraic `qBinom`. -/
theorem qChoose_eq_qBinom {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    qChoose q n k = qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact _root_.QAnalogue.qBinom_zero_right q 0
    | succ k => exact _root_.QAnalogue.qBinom_zero_left_succ q k
  | succ n ih =>
    cases k with
    | zero => simp [qChoose]
    | succ k =>
      rw [qChoose, _root_.QAnalogue.qBinom_succ_succ, ← qChoose, ← qChoose, ih (k + 1), ih k,
        qBinom_succ_succ]

end QChoosePolyAndEval

section SemiringIdentities

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Right-zero boundary value $\binom{n}{0}_q = 1$ in any semiring `R`. -/
@[simp, grind =]
theorem qChoose_zero_right (q : R) (n : ℕ) : qChoose q n 0 = 1 :=
  _root_.QAnalogue.qBinom_zero_right q n

/-- Left-zero boundary value $\binom{0}{k + 1}_q = 0$ in any semiring `R`. -/
@[grind =]
theorem qChoose_zero_left_succ (q : R) (k : ℕ) : qChoose q 0 (k + 1) = 0 :=
  _root_.QAnalogue.qBinom_zero_left_succ q k

/-- Primary $q$-Pascal recurrence
$\binom{n + 1}{k + 1}_q = q^{k + 1} \binom{n}{k + 1}_q + \binom{n}{k}_q$ in any semiring `R`. -/
theorem qChoose_succ_succ (q : R) (n k : ℕ) :
    qChoose q (n + 1) (k + 1) = q ^ (k + 1) * qChoose q n (k + 1) + qChoose q n k :=
  _root_.QAnalogue.qBinom_succ_succ q n k

/-- Dual $q$-Pascal recurrence
$\binom{n + 1}{k + 1}_q = q^{n - k} \binom{n}{k}_q + \binom{n}{k + 1}_q$ in any semiring `R`. -/
theorem qChoose_succ_succ_dual (q : R) (n k : ℕ) :
    qChoose q (n + 1) (k + 1) = q ^ (n - k) * qChoose q n k + qChoose q n (k + 1) :=
  _root_.QAnalogue.qBinom_succ_succ_dual q n k

/-- Vanishing above the diagonal: $\binom{n}{k}_q = 0$ whenever $n < k$. -/
@[simp, grind =]
theorem qChoose_eq_zero_of_lt (q : R) {n k : ℕ} (h : n < k) : qChoose q n k = 0 :=
  _root_.QAnalogue.qBinom_eq_zero_of_lt q h

/-- Diagonal evaluation $\binom{n}{n}_q = 1$ in any semiring `R`. -/
@[simp, grind =]
theorem qChoose_self (q : R) (n : ℕ) : qChoose q n n = 1 :=
  _root_.QAnalogue.qBinom_self q n

/-- First column evaluation $\binom{n}{1}_q = [n]_q$ in any semiring `R`. -/
@[simp, grind =]
theorem qChoose_one_right (q : R) (n : ℕ) : qChoose q n 1 = qNat q n :=
  _root_.QAnalogue.qBinom_one_right q n

/-- Ring-homomorphism naturality: every semiring homomorphism $f : R \to+* S$ satisfies
$f\bigl(\binom{n}{k}_q\bigr) = \binom{n}{k}_{f(q)}$. -/
theorem map_qChoose (f : R →+* S) (q : R) (n k : ℕ) :
    f (qChoose q n k) = qChoose (f q) n k :=
  _root_.QAnalogue.map_qBinom f q n k

/-- Specialization at $q = 1$: $\binom{n}{k}_1 = \binom{n}{k}$ in any semiring `R`. -/
@[simp, grind =]
theorem qChoose_eval_one (n k : ℕ) : qChoose (1 : R) n k = (n.choose k : R) :=
  _root_.QAnalogue.qBinom_one_left n k

/-- Specialization at $q = 0$: $\binom{n}{k}_0 = 1$ if $k \le n$ and $0$ otherwise. -/
theorem qChoose_eval_zero (n k : ℕ) : qChoose (0 : R) n k = if k ≤ n then 1 else 0 :=
  _root_.QAnalogue.qBinom_zero_left n k

/-- Reflection symmetry $\binom{n}{n - k}_q = \binom{n}{k}_q$ for $k \le n$ in any semiring `R`. -/
theorem qChoose_symm (q : R) {n k : ℕ} (h : k ≤ n) : qChoose q n (n - k) = qChoose q n k :=
  _root_.QAnalogue.qBinom_sub_self q h

/-- In any semiring `R`, $q$ commutes multiplicatively with $\binom{n}{k}_q$. -/
theorem commute_qChoose (q : R) (n k : ℕ) : Commute q (qChoose q n k) :=
  _root_.QAnalogue.commute_qBinom q n k

/-- For natural numbers $q, n, k \in \mathbb{N}$ with $k \le n$, $\binom{n}{k}_q > 0$. -/
theorem qChoose_pos (q : ℕ) {n k : ℕ} (h : k ≤ n) : 0 < qChoose q n k :=
  _root_.QAnalogue.qBinom_pos q h

end SemiringIdentities

section CommSemiringIdentities

variable {R : Type*} [CommSemiring R]

/-- Multiplicative $q$-factorial formula over any commutative semiring `R`: for $k \le n$,
$\binom{n}{k}_q [k]_q! [n - k]_q! = [n]_q!$. -/
theorem qChoose_mul_qFact_mul_qFact (q : R) {n k : ℕ} (h : k ≤ n) :
    qChoose q n k * qFact q k * qFact q (n - k) = qFact q n :=
  _root_.QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q h

/-- Absorption identity $\binom{n + 1}{k + 1}_q [k + 1]_q = [n + 1]_q \binom{n}{k}_q$ in any
commutative semiring `R`. -/
theorem qChoose_succ_mul_qNat (q : R) (n k : ℕ) :
    qChoose q (n + 1) (k + 1) * qNat q (k + 1) = qNat q (n + 1) * qChoose q n k :=
  _root_.QAnalogue.qBinom_succ_mul_qInt q n k

/-- Dual absorption identity $\binom{n + 1}{k}_q [n + 1 - k]_q = [n + 1]_q \binom{n}{k}_q$ in any
commutative semiring `R`. -/
theorem qChoose_mul_qNat_sub (q : R) (n k : ℕ) :
    qChoose q (n + 1) k * qNat q (n + 1 - k) = qNat q (n + 1) * qChoose q n k :=
  _root_.QAnalogue.qBinom_mul_qInt_sub q n k

end CommSemiringIdentities

section PolynomialStructure

open scoped Polynomial

/-- Vanishing of `qChoosePoly n k` when $n < k$. -/
@[simp, grind =]
theorem qChoosePoly_eq_zero_of_lt {n k : ℕ} (h : n < k) : qChoosePoly n k = 0 :=
  _root_.QAnalogue.polyQBinom_eq_zero_of_lt ℕ h

/-- Diagonal evaluation $\binom{n}{n}_X = 1$ in $\mathbb{N}[X]$. -/
@[simp, grind =]
theorem qChoosePoly_self (n : ℕ) : qChoosePoly n n = 1 :=
  _root_.QAnalogue.polyQBinom_self ℕ n

/-- First column evaluation $\binom{n}{1}_X = [n]_X$ in $\mathbb{N}[X]$. -/
@[simp, grind =]
theorem qChoosePoly_one_right (n : ℕ) : qChoosePoly n 1 = qNat (Polynomial.X : ℕ[X]) n :=
  _root_.QAnalogue.polyQBinom_one_right ℕ n

/-- Dual $q$-Pascal recurrence for `qChoosePoly` in $\mathbb{N}[X]$. -/
theorem qChoosePoly_succ_succ_dual (n k : ℕ) :
    qChoosePoly (n + 1) (k + 1) =
      Polynomial.X ^ (n - k) * qChoosePoly n k + qChoosePoly n (k + 1) :=
  _root_.QAnalogue.polyQBinom_succ_succ_dual ℕ n k

/-- Reflection symmetry $\binom{n}{n - k}_X = \binom{n}{k}_X$ for $k \le n$ in $\mathbb{N}[X]$. -/
theorem qChoosePoly_symm {n k : ℕ} (h : k ≤ n) : qChoosePoly n (n - k) = qChoosePoly n k :=
  _root_.QAnalogue.polyQBinom_sub_self ℕ h

/-- Evaluating `qChoosePoly n k` at $1 \in \mathbb{N}$ gives $\binom{n}{k}$. -/
@[simp, grind =]
theorem qChoosePoly_eval_one (n k : ℕ) : (qChoosePoly n k).eval 1 = n.choose k := by
  rw [qChoosePoly_eq_habiro_polyQBinom, _root_.QAnalogue.polyQBinom_eval_one, Nat.cast_id]

/-- For $k \le n$, the constant term of $\binom{n}{k}_X \in \mathbb{N}[X]$ is $1$. -/
@[simp, grind =]
theorem qChoosePoly_coeff_zero {n k : ℕ} (h : k ≤ n) : (qChoosePoly n k).coeff 0 = 1 :=
  _root_.QAnalogue.polyQBinom_coeff_zero h

/-- For every $k \le n$, the universal Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in \mathbb{N}[X]$ is monic. -/
theorem monic_qChoosePoly {n k : ℕ} (h : k ≤ n) : (qChoosePoly n k).Monic :=
  _root_.QAnalogue.monic_polyQBinom ℕ h

/-- For every $k \le n$, the universal Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in \mathbb{N}[X]$ has exact degree $k (n - k)$. -/
theorem natDegree_qChoosePoly {n k : ℕ} (h : k ≤ n) :
    (qChoosePoly n k).natDegree = k * (n - k) :=
  _root_.QAnalogue.natDegree_polyQBinom ℕ h

/-- For every $k \le n$, the leading coefficient of $\binom{n}{k}_X \in \mathbb{N}[X]$ is $1$. -/
@[simp, grind =]
theorem qChoosePoly_leadingCoeff {n k : ℕ} (h : k ≤ n) : (qChoosePoly n k).leadingCoeff = 1 :=
  (monic_qChoosePoly h).leadingCoeff

/-- Over any semiring `R`, mapping `qChoosePoly n k` along `Nat.castRingHom R` produces the
polynomial Gaussian $q$-binomial $\binom{n}{k}_X \in R[X]$. -/
theorem map_qChoosePoly_eq_qChoose_X (R : Type*) [Semiring R] (n k : ℕ) :
    (qChoosePoly n k).map (Nat.castRingHom R) = qChoose (Polynomial.X : R[X]) n k :=
  _root_.QAnalogue.map_polyQBinom (Nat.castRingHom R) n k

/-- Over any semiring `R`, for $k \le n$, the Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in R[X]$ is monic. -/
theorem monic_qChoose_X (R : Type*) [Semiring R] {n k : ℕ} (h : k ≤ n) :
    (qChoose (Polynomial.X : R[X]) n k).Monic :=
  _root_.QAnalogue.monic_polyQBinom R h

/-- Over any nontrivial semiring `R`, for $k \le n$, the Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in R[X]$ has exact degree $k (n - k)$. -/
theorem natDegree_qChoose_X (R : Type*) [Semiring R] [Nontrivial R] {n k : ℕ} (h : k ≤ n) :
    (qChoose (Polynomial.X : R[X]) n k).natDegree = k * (n - k) :=
  _root_.QAnalogue.natDegree_polyQBinom R h

/-- Every coefficient of $\binom{n}{k}_X \in R[X]$ is the natural-number cast of the corresponding
coefficient of `qChoosePoly n k` in $\mathbb{N}[X]$. -/
theorem coeff_qChoose_X_eq_natCast (R : Type*) [Semiring R] (n k d : ℕ) :
    (qChoose (Polynomial.X : R[X]) n k).coeff d = ((qChoosePoly n k).coeff d : R) :=
  _root_.QAnalogue.coeff_polyQBinom_eq_natCast R n k d

/-- Every coefficient of $\binom{n}{k}_X \in R[X]$ is nonnegative in any ordered semiring `R`. -/
theorem coeff_qChoose_X_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n k d : ℕ) : 0 ≤ (qChoose (Polynomial.X : R[X]) n k).coeff d := by
  rw [coeff_qChoose_X_eq_natCast]
  exact Nat.cast_nonneg _

end PolynomialStructure

section Witnesses

open scoped Polynomial

/-- Concrete evaluation witness: $[4]_2 = 1 + 2 + 4 + 8 = 15$. -/
theorem qNat_two_four : qNat (2 : ℕ) 4 = 15 := by
  rw [qNat_def]
  decide

/-- Concrete evaluation witness: $[3]_2! = [1]_2 [2]_2 [3]_2 = 1 \cdot 3 \cdot 7 = 21$. -/
theorem qFact_two_three : qFact (2 : ℕ) 3 = 21 := by
  rw [qFact_def]
  simp only [qNat_def]
  decide

/-- Concrete evaluation witness: $\binom{4}{2}_2 = 35$ (the number of $2$-planes in
$\mathbb{F}_2^4$). -/
theorem qChoose_two_four_two : qChoose (2 : ℕ) 4 2 = 35 := by
  rw [qChoose_eq_qBinom]
  exact qBinom_two_four_two

/-- Concrete polynomial witness: $\binom{4}{2}_X = 1 + X + 2 X^2 + X^3 + X^4$ in
$\mathbb{N}[X]$. -/
theorem qChoosePoly_four_two :
    qChoosePoly 4 2 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 +
      Polynomial.X ^ 4 := by
  simp only [qChoosePoly_succ_succ, qChoosePoly_zero_right, qChoosePoly_zero_left_succ,
    qChoosePoly_self]
  ring

/-- Concrete finite $q$-Pochhammer witness over $\mathbb{Z}$:
$(2; 2)_3 = (1 - 2)(1 - 4)(1 - 8) = -21$. -/
theorem qPochhammerFin_two_three : qPochhammerFin (2 : ℤ) 2 3 = -21 := by
  rw [qPochhammerFin_def]
  decide

end Witnesses

end Combinatorics.QAnalogue
