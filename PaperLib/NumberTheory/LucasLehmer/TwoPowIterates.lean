module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.NumberTheory.Fermat

import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dyadic Iterates of Companion Lucas Sequences and Fermat Divisibility

This module studies the dyadic index subsequence $k \mapsto V_{2^k}(P, Q)$ of the companion Lucas
sequence (`LinearRecurrence.lucasV`) over an arbitrary commutative ring $R$, proves its quadratic
iteration law and pairwise coprimality of the halved iterates $S_k(c)$ when $P = 2 c$ and $Q = 1$,
and defines the canonical open converse conjecture
`PaperLib.LucasSequence.FermatLucasDivisibilityConjecture : Prop`.

## Main definitions

* `PaperLib.LucasSequence.halfLucasVTwoPow`: the halved polynomial iterate $S_0(c) = c$,
  $S_{k+1}(c) = 2 S_k(c)^2 - 1$.
* `PaperLib.LucasSequence.FermatLucasDivisibilityConjecture`: canonical open conjecture asserting
  that if $n \ge 2$ and `(Nat.fermatNumber n : ℤ) ∣ lucasV 6 1 (2 ^ k)` for some
  $1 \le k < 2^n - 1$, then `Nat.fermatNumber n` is prime.

## Main results

* `PaperLib.LucasSequence.lucasV_two_pow_succ`: quadratic recurrence
  $V_{2^{k+1}}(P, Q) = V_{2^k}(P, Q)^2 - 2 Q^{2^k}$ over any commutative ring $R$.
* `PaperLib.LucasSequence.lucasV_one_two_pow_succ`: unit-norm specialization
  $V_{2^{k+1}}(P, 1) = V_{2^k}(P, 1)^2 - 2$ over any commutative ring $R$.
* `PaperLib.LucasSequence.lucasV_two_mul_one_two_pow_eq`,
  `PaperLib.LucasSequence.even_lucasV_one_two_pow`: $V_{2^k}(2 c, 1) = 2 S_k(c)$ and parity of
  $V_{2^k}(2 c, 1)$ over any commutative ring $R$.
* `PaperLib.LucasSequence.isCoprime_halfLucasVTwoPow`: pairwise coprimality of
  `halfLucasVTwoPow c m` and `halfLucasVTwoPow c n` ($m < n$) over any commutative ring $R$.
* `PaperLib.LucasSequence.fermatLucasDivisibilityConjecture_iff`,
  `PaperLib.LucasSequence.fermatNumber_prime_of_dvd_lucasV_six_one`: unfolding equivalence and
  conditional elimination rule for `FermatLucasDivisibilityConjecture`.

## References

* D. H. Lehmer, *An Extended Theory of Lucas' Functions*, Ann. of Math. **31** (1930), 419–448,
  doi:10.2307/1968235.
* H. Riesel, *Prime Numbers and Computer Methods for Factorization*, Birkhäuser (1985),
  doi:10.1007/978-1-4757-1089-2.
* P. Ribenboim, *The New Book of Prime Number Records*, Springer (1996),
  doi:10.1007/978-1-4612-0759-7.
* Ahmed Bouzalmat, Ahmed Sani, *A new characterization of prime Fermat's numbers*,
  arXiv:2104.04875 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LucasSequence

open LinearRecurrence

section CommRing

variable {R : Type*} [CommRing R]

/-- Quadratic iteration law for dyadic indices of the companion Lucas sequence:
$V_{2^{k+1}}(P, Q) = V_{2^k}(P, Q)^2 - 2 Q^{2^k}$ over any commutative ring $R$. -/
theorem lucasV_two_pow_succ (P Q : R) (k : ℕ) :
    lucasV P Q (2 ^ (k + 1)) = lucasV P Q (2 ^ k) ^ 2 - 2 * Q ^ (2 ^ k) := by
  have hexp : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ, mul_comm]
  rw [hexp, lucasV_two_mul]

/-- Unit-norm quadratic recurrence $V_{2^{k+1}}(P, 1) = V_{2^k}(P, 1)^2 - 2$ over any commutative
ring $R$. -/
theorem lucasV_one_two_pow_succ (P : R) (k : ℕ) :
    lucasV P 1 (2 ^ (k + 1)) = lucasV P 1 (2 ^ k) ^ 2 - 2 := by
  rw [lucasV_two_pow_succ, one_pow, mul_one]

/-- The scaled dyadic companion Lucas sequence $S_k(c)$ over a commutative ring $R$, defined by
$S_0(c) = c$ and $S_{k+1}(c) = 2 S_k(c)^2 - 1$, satisfying $2 S_k(c) = V_{2^k}(2 c, 1)$. -/
def halfLucasVTwoPow (c : R) : ℕ → R
  | 0 => c
  | k + 1 => 2 * (halfLucasVTwoPow c k) ^ 2 - 1

/-- Definitional equation for `halfLucasVTwoPow`. -/
theorem halfLucasVTwoPow_def (c : R) (k : ℕ) :
    halfLucasVTwoPow c k = match k with
      | 0 => c
      | k + 1 => 2 * (halfLucasVTwoPow c k) ^ 2 - 1 := by
  cases k <;> rfl

/-- Initial value $S_0(c) = c$. -/
@[simp, grind =]
theorem halfLucasVTwoPow_zero (c : R) : halfLucasVTwoPow c 0 = c := by rfl

/-- Step recurrence $S_{k+1}(c) = 2 S_k(c)^2 - 1$. -/
@[simp, grind =]
theorem halfLucasVTwoPow_succ (c : R) (k : ℕ) :
    halfLucasVTwoPow c (k + 1) = 2 * (halfLucasVTwoPow c k) ^ 2 - 1 := by rfl

/-- Exact doubling identity $V_{2^k}(2 c, 1) = 2 S_k(c)$ over any commutative ring $R$. -/
theorem lucasV_two_mul_one_two_pow_eq (c : R) (k : ℕ) :
    lucasV (2 * c) 1 (2 ^ k) = 2 * halfLucasVTwoPow c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lucasV_one_two_pow_succ, ih, halfLucasVTwoPow_succ]
    ring

/-- Every dyadic iterate $V_{2^k}(2 c, 1)$ is even over any commutative ring $R$. -/
theorem even_lucasV_one_two_pow (c : R) (k : ℕ) :
    Even (lucasV (2 * c) 1 (2 ^ k)) :=
  ⟨halfLucasVTwoPow c k, by rw [lucasV_two_mul_one_two_pow_eq]; ring⟩

private lemma dvd_halfLucasVTwoPow_shift (c : R) (m d : ℕ) :
    halfLucasVTwoPow c m ∣
      (halfLucasVTwoPow c (m + 1 + d) - if d = 0 then (-1 : R) else 1) := by
  induction d with
  | zero =>
    simp only [add_zero, ↓reduceIte, halfLucasVTwoPow_succ]
    refine ⟨2 * halfLucasVTwoPow c m, ?_⟩
    ring
  | succ k ih =>
    have hstep : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
    rw [hstep, halfLucasVTwoPow_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte] at ih
      rcases ih with ⟨u, hu⟩
      have hval : halfLucasVTwoPow c (m + 1 + 0) = halfLucasVTwoPow c m * u - 1 := by
        linear_combination hu
      rw [hval]
      refine ⟨2 * halfLucasVTwoPow c m * u ^ 2 - 4 * u, ?_⟩
      ring
    · simp only [hk0, ↓reduceIte] at ih
      rcases ih with ⟨u, hu⟩
      have hval : halfLucasVTwoPow c (m + 1 + k) = halfLucasVTwoPow c m * u + 1 := by
        linear_combination hu
      rw [hval]
      refine ⟨2 * halfLucasVTwoPow c m * u ^ 2 + 4 * u, ?_⟩
      ring

/-- Pairwise coprimality of the polynomial iterates $S_m(c)$ and $S_n(c)$ ($m < n$) over any
commutative ring $R$. -/
theorem isCoprime_halfLucasVTwoPow (c : R) {m n : ℕ} (hmn : m < n) :
    IsCoprime (halfLucasVTwoPow c m) (halfLucasVTwoPow c n) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + 1 + d := ⟨n - m - 1, by omega⟩
  rcases dvd_halfLucasVTwoPow_shift c m d with ⟨u, hu⟩
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte] at hu
    refine ⟨u, -1, ?_⟩
    linear_combination -hu
  · simp only [hd0, ↓reduceIte] at hu
    refine ⟨-u, 1, ?_⟩
    linear_combination hu

end CommRing

/-! ### Open Fermat--Lucas Dyadic Divisibility Conjecture -/

/-- **Fermat--Lucas dyadic divisibility conjecture** (open conjecture): for every integer
$n \ge 2$, if there exists an exponent $k$ with $1 \le k < 2^n - 1$ such that the $n$-th Fermat
number $F_n = 2^{2^n} + 1$ divides $V_{2^k}(6, 1)$, then $F_n$ is prime. -/
def FermatLucasDivisibilityConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ k : ℕ, 1 ≤ k ∧ k < 2 ^ n - 1 ∧ (Nat.fermatNumber n : ℤ) ∣ lucasV (6 : ℤ) 1 (2 ^ k)) →
    (Nat.fermatNumber n).Prime

/-- Logical equivalence unfolding `PaperLib.LucasSequence.FermatLucasDivisibilityConjecture`. -/
theorem fermatLucasDivisibilityConjecture_iff :
    FermatLucasDivisibilityConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        (∃ k : ℕ, 1 ≤ k ∧ k < 2 ^ n - 1 ∧
          (Nat.fermatNumber n : ℤ) ∣ lucasV (6 : ℤ) 1 (2 ^ k)) →
        (Nat.fermatNumber n).Prime := Iff.rfl

/-- Direct conditional elimination rule for `FermatLucasDivisibilityConjecture`: if the conjecture
holds, $n \ge 2$, $1 \le k < 2^n - 1$, and $F_n \mid V_{2^k}(6, 1)$, then $F_n$ is prime. -/
theorem fermatNumber_prime_of_dvd_lucasV_six_one
    (h : FermatLucasDivisibilityConjecture) {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k < 2 ^ n - 1) (hdvd : (Nat.fermatNumber n : ℤ) ∣ lucasV (6 : ℤ) 1 (2 ^ k)) :
    (Nat.fermatNumber n).Prime :=
  h n hn ⟨k, hk1, hk2, hdvd⟩

end PaperLib.LucasSequence
