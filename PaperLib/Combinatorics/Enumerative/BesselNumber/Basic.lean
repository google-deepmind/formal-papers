module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Bessel Numbers, Matching Triangles, and Krall–Frink Bessel Polynomials

This module develops the enumerative and algebraic theory of classical Bessel numbers of the
second and first kinds together with the Krall–Frink Bessel polynomials:

1. **Bessel numbers of the second kind** (`PaperLib.Nat.besselNumber`, OEIS A001498): Defined for
   `n k : ℕ` by `besselNumber n k := (n + k).choose (2 * k) * (2 * k - 1)‼`, where `0‼ = 1`
   encodes the classical `(-1)!! = 1` convention at `k = 0`. We establish boundary, diagonal,
   subdiagonal, and column-`1` formulas, support and positivity characterizations, explicit triangle
   rows for `0 ≤ n ≤ 4`, and the exact factorial identity
   `2 ^ k * k.factorial * (n - k).factorial * besselNumber n k = (n + k).factorial` for `k ≤ n`
   together with its divisibility corollary and quotient formula.
2. **Triangular, uniqueness, and falling-factorial convolution recurrences**: We prove the
   same-row two-term recurrence, its shifted form, its unconditional `ℤ`-cast extension, the
   unconditional previous-row recurrence, the three-term coefficient recurrence, the differential
   step identity, the boundary-value uniqueness theorem, and the falling-factorial convolution
   recurrences.
3. **Bessel numbers of the first kind** (`PaperLib.Nat.besselFirst`, OEIS A001497): Defined as the
   shifted row-reversal of `PaperLib.Nat.besselNumber` with `besselFirst 0 0 = 1`. We prove
   boundary, diagonal, positivity, and row formulas, the factorial identity and quotient formula,
   and the triangular recurrences.
4. **Krall–Frink Bessel polynomials** (`PaperLib.Polynomial.besselPoly`): Over an arbitrary
   semiring `R`, `besselPoly R n := ∑ k ∈ Finset.range (n + 1), C (besselNumber n k : R) * X ^ k`.
   We establish its coefficient formula, small-degree evaluations, ring-homomorphism
   functoriality, exact degree `n` and leading coefficient `(2 * n - 1)‼` in characteristic zero,
   the three-term recurrence, and the Krall–Frink second-order differential equation.

## Main definitions

- `PaperLib.Nat.besselNumber`: classical Bessel numbers of the second kind (OEIS A001498).
- `PaperLib.Nat.besselFirst`: unsigned Bessel numbers of the first kind (OEIS A001497).
- `PaperLib.Polynomial.besselPoly`: `n`-th Krall–Frink Bessel polynomial over a semiring `R`.

## Main results

- `PaperLib.Nat.besselNumber_zero_right`, `PaperLib.Nat.besselNumber_zero_succ`,
  `PaperLib.Nat.besselNumber_eq_zero_of_lt`, `PaperLib.Nat.besselNumber_eq_zero_iff`,
  `PaperLib.Nat.besselNumber_pos_iff`, `PaperLib.Nat.besselNumber_ne_zero_iff`,
  `PaperLib.Nat.besselNumber_self`, `PaperLib.Nat.besselNumber_succ_self`,
  `PaperLib.Nat.besselNumber_one_right`, `PaperLib.Nat.besselNumber_row_zero` through
  `PaperLib.Nat.besselNumber_row_four`: boundary values, positivity, and initial rows.
- `PaperLib.Nat.two_pow_mul_factorial_mul_factorial_mul_besselNumber`,
  `PaperLib.Nat.dvd_factorial_add_of_le`, `PaperLib.Nat.besselNumber_eq_factorial_div`:
  factorial product, divisibility, and quotient formulas.
- `PaperLib.Nat.besselNumber_succ_succ`, `PaperLib.Nat.besselNumber_rec_sub`,
  `PaperLib.Nat.cast_besselNumber_succ_succ`, `PaperLib.Nat.besselNumber_succ_succ_prev_row`,
  `PaperLib.Nat.besselNumber_add_two_succ`, `PaperLib.Nat.besselNumber_diff_step`,
  `PaperLib.Nat.eq_besselNumber_of_rec`, `PaperLib.Nat.besselNumber_succ_eq_sum_descFactorial`,
  `PaperLib.Nat.besselNumber_eq_sum_descFactorial`: triangular, three-term, uniqueness, and
  falling-factorial convolution recurrences.
- `PaperLib.Nat.besselFirst_eq_besselNumber`, `PaperLib.Nat.besselFirst_pos_iff`,
  `PaperLib.Nat.two_pow_mul_factorial_mul_factorial_mul_besselFirst`,
  `PaperLib.Nat.besselFirst_eq_factorial_div`, `PaperLib.Nat.besselFirst_succ_left`,
  `PaperLib.Nat.besselFirst_succ_succ`, `PaperLib.Nat.cast_besselFirst_succ_succ`: factorial
  formula and recurrences for Bessel numbers of the first kind.
- `PaperLib.Polynomial.coeff_besselPoly`, `PaperLib.Polynomial.map_besselPoly`,
  `PaperLib.Polynomial.natDegree_besselPoly`, `PaperLib.Polynomial.leadingCoeff_besselPoly`,
  `PaperLib.Polynomial.besselPoly_add_two`, `PaperLib.Polynomial.besselPoly_differential_eq`:
  Krall–Frink Bessel polynomial properties, three-term recurrence, and differential equation.

## References

- H. L. Krall and O. Frink, *A New Class of Orthogonal Polynomials: The Bessel Polynomials*,
  Trans. Amer. Math. Soc. **65** (1949), 100–115, DOI `10.1090/s0002-9947-1949-0028473-1`.
- E. Grosswald, *Bessel Polynomials*, Lecture Notes in Math. **698**, Springer, 1978,
  ISBN `9783540091042`, DOI `10.1007/bfb0063135`.
- J. Y. Choi and J. D. H. Smith, *On the unimodality and combinatorics of Bessel numbers*,
  Discrete Math. **264** (2003), 45–53, DOI `10.1016/s0012-365x(02)00549-6`.
- H. Han and S. Seo, *Combinatorial proofs of inverse relations and log-concavity for Bessel
  numbers*, European J. Combin. **29** (2008), 1544–1554, DOI `10.1016/j.ejc.2007.12.002`.
- L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company, 1974,
  ISBN `9789401021982`, DOI `10.1007/978-94-010-2196-8`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  ISBN `9780521560696`, DOI `10.1017/cbo9780511609589`.
* Abdelhay Benmoussa, *Normal Ordering in the Algebra Generated by $x$ and $\mathrm{I}$ and a
  Combinatorial Generalization of Bessel Numbers*, arXiv:2512.00416 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Nat

namespace PaperLib.Nat

open _root_.Nat

/-! ### Classical Bessel numbers of the second kind (OEIS A001498) -/

/-- Classical Bessel number of the second kind `a(n, k)` (OEIS A001498), defined for `n k : ℕ` by
`(n + k).choose (2 * k) * (2 * k - 1)‼`. At `k = 0`, `2 * 0 - 1 = 0` and `0‼ = 1` match the
standard boundary convention `(-1)!! = 1`. -/
@[expose] def besselNumber (n k : ℕ) : ℕ :=
  (n + k).choose (2 * k) * (2 * k - 1)‼

/-- Definitional unfolding lemma for `PaperLib.Nat.besselNumber`. -/
theorem besselNumber_def (n k : ℕ) :
    besselNumber n k = (n + k).choose (2 * k) * (2 * k - 1)‼ :=
  rfl

/-- Right-boundary value `a(n, 0) = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem besselNumber_zero_right (n : ℕ) : besselNumber n 0 = 1 := by
  simp [besselNumber_def]

/-- Top-row vanishing `a(0, k + 1) = 0` for every `k : ℕ`. -/
@[simp, grind =]
theorem besselNumber_zero_succ (k : ℕ) : besselNumber 0 (k + 1) = 0 := by
  rw [besselNumber_def, zero_add, choose_eq_zero_of_lt (by omega), zero_mul]

/-- Above-diagonal vanishing: `a(n, k) = 0` whenever `n < k`. -/
theorem besselNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) : besselNumber n k = 0 := by
  rw [besselNumber_def, choose_eq_zero_of_lt (by omega), zero_mul]

/-- Characterization of vanishing entries in the Bessel triangle: `a(n, k) = 0 ↔ n < k`. -/
@[simp, grind =]
theorem besselNumber_eq_zero_iff {n k : ℕ} : besselNumber n k = 0 ↔ n < k := by
  rw [besselNumber_def, mul_eq_zero, choose_eq_zero_iff]
  have hdf : (2 * k - 1)‼ ≠ 0 := (doubleFactorial_pos _).ne'
  simp only [hdf, or_false]
  omega

/-- Strict positivity characterization: `0 < a(n, k) ↔ k ≤ n`. -/
@[simp, grind =]
theorem besselNumber_pos_iff {n k : ℕ} : 0 < besselNumber n k ↔ k ≤ n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, besselNumber_eq_zero_iff, not_lt]

/-- Nonvanishing characterization: `a(n, k) ≠ 0 ↔ k ≤ n`. -/
theorem besselNumber_ne_zero_iff {n k : ℕ} : besselNumber n k ≠ 0 ↔ k ≤ n := by
  rw [ne_eq, besselNumber_eq_zero_iff, not_lt]

/-- Main-diagonal evaluation `a(n, n) = (2 * n - 1)‼`. -/
theorem besselNumber_self (n : ℕ) : besselNumber n n = (2 * n - 1)‼ := by
  rw [besselNumber_def, ← two_mul, choose_self, one_mul]

/-- First-subdiagonal evaluation `a(n + 1, n) = (2 * n + 1)‼`. -/
theorem besselNumber_succ_self (n : ℕ) : besselNumber (n + 1) n = (2 * n + 1)‼ := by
  rw [besselNumber_def, show n + 1 + n = 2 * n + 1 by omega, choose_succ_self_right,
    doubleFactorial_add_one (2 * n)]

/-- Column-`1` evaluation `a(n, 1) = (n + 1).choose 2`. -/
theorem besselNumber_one_right (n : ℕ) : besselNumber n 1 = (n + 1).choose 2 := by
  simp [besselNumber_def]

/-- Row `0` of the Bessel triangle of the second kind (OEIS A001498): `[1]`. -/
theorem besselNumber_row_zero : (List.range 1).map (besselNumber 0) = [1] := by
  decide

/-- Row `1` of the Bessel triangle of the second kind (OEIS A001498): `[1, 1]`. -/
theorem besselNumber_row_one : (List.range 2).map (besselNumber 1) = [1, 1] := by
  decide

/-- Row `2` of the Bessel triangle of the second kind (OEIS A001498): `[1, 3, 3]`. -/
theorem besselNumber_row_two : (List.range 3).map (besselNumber 2) = [1, 3, 3] := by
  decide

/-- Row `3` of the Bessel triangle of the second kind (OEIS A001498): `[1, 6, 15, 15]`. -/
theorem besselNumber_row_three : (List.range 4).map (besselNumber 3) = [1, 6, 15, 15] := by
  decide

/-- Row `4` of the Bessel triangle of the second kind (OEIS A001498): `[1, 10, 45, 105, 105]`. -/
theorem besselNumber_row_four :
    (List.range 5).map (besselNumber 4) = [1, 10, 45, 105, 105] := by
  decide

/-! ### Factorial, divisibility, and quotient formulas -/

private lemma two_pow_mul_factorial_mul_odd_doubleFactorial (k : ℕ) :
    2 ^ k * k ! * (2 * k - 1)‼ = (2 * k)! := by
  rcases k with _ | k
  · simp
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ← doubleFactorial_two_mul (k + 1),
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, factorial_eq_mul_doubleFactorial (2 * k + 1)]

/-- Exact division-free factorial identity for Bessel numbers of the second kind: whenever
`k ≤ n`, `2 ^ k * k! * (n - k)! * a(n, k) = (n + k)!`. -/
theorem two_pow_mul_factorial_mul_factorial_mul_besselNumber {n k : ℕ} (hk : k ≤ n) :
    2 ^ k * k.factorial * (n - k).factorial * besselNumber n k = (n + k).factorial := by
  have hsub : n + k - 2 * k = n - k := by omega
  have hle : 2 * k ≤ n + k := by omega
  calc
    2 ^ k * k ! * (n - k)! * besselNumber n k
      = (n + k).choose (2 * k) * (2 ^ k * k ! * (2 * k - 1)‼) * (n + k - 2 * k)! := by
          rw [besselNumber_def, hsub]
          ring
    _ = (n + k).choose (2 * k) * (2 * k)! * (n + k - 2 * k)! := by
          rw [two_pow_mul_factorial_mul_odd_doubleFactorial]
    _ = (n + k)! := choose_mul_factorial_mul_factorial hle

/-- Divisibility corollary of the Bessel factorial identity: for `k ≤ n`,
`2 ^ k * k! * (n - k)!` divides `(n + k)!`. -/
theorem dvd_factorial_add_of_le {n k : ℕ} (hk : k ≤ n) :
    2 ^ k * k.factorial * (n - k).factorial ∣ (n + k).factorial :=
  ⟨besselNumber n k, (two_pow_mul_factorial_mul_factorial_mul_besselNumber hk).symm⟩

/-- Closed factorial quotient formula for `PaperLib.Nat.besselNumber` when `k ≤ n`:
`a(n, k) = (n + k)! / (2 ^ k * k! * (n - k)!)`. -/
theorem besselNumber_eq_factorial_div {n k : ℕ} (hk : k ≤ n) :
    besselNumber n k = (n + k).factorial / (2 ^ k * k.factorial * (n - k).factorial) := by
  have hpos : 0 < 2 ^ k * k.factorial * (n - k).factorial := by positivity
  exact Nat.eq_div_of_mul_eq_right hpos.ne'
    (two_pow_mul_factorial_mul_factorial_mul_besselNumber hk)

/-! ### Triangular, three-term, uniqueness, and falling-factorial convolution recurrences -/

private lemma besselNumber_pascal_step (n k : ℕ) :
    besselNumber (n + 1) (k + 1) =
      besselNumber n (k + 1) +
        (n + k + 1).choose (2 * k + 1) * (2 * k + 1) * (2 * k - 1)‼ := by
  rw [besselNumber_def, besselNumber_def,
    show n + 1 + (k + 1) = (n + k + 1) + 1 by omega,
    show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    show n + (k + 1) = n + k + 1 by omega,
    show (2 * k + 1 + 1) - 1 = 2 * k + 1 by omega,
    choose_succ_succ', add_mul, doubleFactorial_add_one (2 * k)]
  ring

/-- Same-row two-term triangular recurrence for Bessel numbers: for `k ≤ n`,
`a(n + 1, k + 1) = a(n, k + 1) + (n + 1 - k) * a(n + 1, k)`. -/
theorem besselNumber_succ_succ {n k : ℕ} (hk : k ≤ n) :
    besselNumber (n + 1) (k + 1) =
      besselNumber n (k + 1) + (n + 1 - k) * besselNumber (n + 1) k := by
  rw [besselNumber_pascal_step, besselNumber_def (n + 1) k,
    choose_succ_right_eq (n + k + 1) (2 * k),
    show n + k + 1 - 2 * k = n + 1 - k by omega,
    show n + k + 1 = (n + 1) + k by omega]
  ring

/-- Index-shifted triangular recurrence for `1 ≤ n` and `1 ≤ k ≤ n`:
`a(n, k) = a(n - 1, k) + (n - k + 1) * a(n, k - 1)`. -/
theorem besselNumber_rec_sub {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    besselNumber n k = besselNumber (n - 1) k + (n - k + 1) * besselNumber n (k - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hk' : k' ≤ n' := by omega
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
    show n' + 1 - (k' + 1) + 1 = n' + 1 - k' by omega]
  exact besselNumber_succ_succ hk'

/-- Unconditional integer-cast two-term recurrence for Bessel numbers, valid for all `n k : ℕ`:
`(a(n + 1, k + 1) : ℤ) = a(n, k + 1) + (n - k + 1) * a(n + 1, k)`. -/
theorem cast_besselNumber_succ_succ (n k : ℕ) :
    (besselNumber (n + 1) (k + 1) : ℤ) =
      besselNumber n (k + 1) + ((n : ℤ) - k + 1) * besselNumber (n + 1) k := by
  by_cases hk : k ≤ n
  · rw [besselNumber_succ_succ hk]
    push_cast
    rw [Nat.cast_sub (show k ≤ n + 1 by omega)]
    push_cast
    ring
  · by_cases hkn1 : k = n + 1
    · subst hkn1
      rw [besselNumber_eq_zero_of_lt (by omega), besselNumber_eq_zero_of_lt (by omega)]
      push_cast
      ring
    · have hk2 : n + 2 ≤ k := by omega
      rw [besselNumber_eq_zero_of_lt (by omega), besselNumber_eq_zero_of_lt (by omega),
        besselNumber_eq_zero_of_lt (by omega)]
      simp

/-- Unconditional previous-row recurrence valid for all `n k : ℕ`:
`a(n + 1, k + 1) = a(n, k + 1) + (n + k + 1) * a(n, k)`. -/
theorem besselNumber_succ_succ_prev_row (n k : ℕ) :
    besselNumber (n + 1) (k + 1) =
      besselNumber n (k + 1) + (n + k + 1) * besselNumber n k := by
  rw [besselNumber_pascal_step, ← add_one_mul_choose_eq (n + k) (2 * k), besselNumber_def n k,
    mul_assoc]

/-- Unconditional three-term column recurrence valid for all `n k : ℕ`:
`a(n + 2, k + 1) = (2 * n + 3) * a(n + 1, k) + a(n, k + 1)`. -/
theorem besselNumber_add_two_succ (n k : ℕ) :
    besselNumber (n + 2) (k + 1) =
      (2 * n + 3) * besselNumber (n + 1) k + besselNumber n (k + 1) := by
  have h1 : (besselNumber (n + 2) (k + 1) : ℤ) =
      besselNumber (n + 1) (k + 1) + ((n : ℤ) + k + 2) * besselNumber (n + 1) k := by
    rw [show n + 2 = (n + 1) + 1 by omega, besselNumber_succ_succ_prev_row]
    push_cast
    ring
  have h2 := cast_besselNumber_succ_succ n k
  have h3 : (besselNumber (n + 2) (k + 1) : ℤ) =
      ((2 * (n : ℤ) + 3) * besselNumber (n + 1) k + besselNumber n (k + 1) : ℤ) := by
    rw [h1, h2]
    ring
  exact_mod_cast h3

/-- Differential step identity for Bessel numbers valid for all `n k : ℕ`:
`k * (k + 1) * a(n, k) + 2 * (k + 1) * a(n, k + 1) = n * (n + 1) * a(n, k)`. -/
theorem besselNumber_diff_step (n k : ℕ) :
    k * (k + 1) * besselNumber n k + 2 * (k + 1) * besselNumber n (k + 1) =
      n * (n + 1) * besselNumber n k := by
  rcases lt_or_ge k n with hlt | hge
  · have hk1 : k + 1 ≤ n := hlt
    have hstep : 2 * (k + 1) * besselNumber n (k + 1) =
        (n - k) * (n + k + 1) * besselNumber n k := by
      have hpos : 0 < 2 ^ k * k ! * (n - (k + 1))! := by positivity
      apply Nat.mul_left_cancel hpos
      have hf1 : (n - k)! = (n - k) * (n - (k + 1))! := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, factorial_succ]
      calc
        2 ^ k * k ! * (n - (k + 1))! * (2 * (k + 1) * besselNumber n (k + 1))
          = 2 ^ (k + 1) * (k + 1)! * (n - (k + 1))! * besselNumber n (k + 1) := by
              rw [pow_succ, factorial_succ]
              ring
        _ = (n + (k + 1))! := two_pow_mul_factorial_mul_factorial_mul_besselNumber hk1
        _ = (n + k + 1) * (n + k)! := by
              rw [show n + (k + 1) = (n + k) + 1 by omega, factorial_succ]
        _ = (n + k + 1) * (2 ^ k * k ! * (n - k)! * besselNumber n k) := by
              rw [two_pow_mul_factorial_mul_factorial_mul_besselNumber hlt.le]
        _ = 2 ^ k * k ! * (n - (k + 1))! * ((n - k) * (n + k + 1) * besselNumber n k) := by
              rw [hf1]
              ring
    rw [hstep, ← add_mul]
    have hpoly : k * (k + 1) + (n - k) * (n + k + 1) = n * (n + 1) := by
      zify [hlt.le]
      ring
    rw [hpoly]
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [besselNumber_eq_zero_of_lt (lt_succ_self _), mul_zero, add_zero]
    · rw [besselNumber_eq_zero_of_lt hgt, besselNumber_eq_zero_of_lt (by omega),
        mul_zero, mul_zero, mul_zero, add_zero]

/-- Uniqueness characterization of `PaperLib.Nat.besselNumber` by its boundary conditions and
two-term triangular recurrence. -/
theorem eq_besselNumber_of_rec {f : ℕ → ℕ → ℕ}
    (h0 : ∀ n, f n 0 = 1)
    (hlt : ∀ n k, n < k → f n k = 0)
    (hrec : ∀ n k, k ≤ n → f (n + 1) (k + 1) = f n (k + 1) + (n + 1 - k) * f (n + 1) k) :
    f = besselNumber := by
  funext n k
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · rw [h0, besselNumber_zero_right]
    · rw [hlt 0 (k + 1) (succ_pos k), besselNumber_zero_succ]
  | succ n ihn =>
    induction k with
    | zero => rw [h0, besselNumber_zero_right]
    | succ k ihk =>
      by_cases hkn : k ≤ n
      · rw [hrec n k hkn, ihn (k + 1), ihk, besselNumber_succ_succ hkn]
      · have hgt : n + 1 < k + 1 := by omega
        rw [hlt (n + 1) (k + 1) hgt, besselNumber_eq_zero_of_lt hgt]

/-- Falling-factorial convolution recurrence connecting adjacent rows of the Bessel triangle:
`a(n + 1, i) = ∑ k ∈ Finset.Iic (min n i), (n + 1 - k).descFactorial (i - k) * a(n, k)`. -/
theorem besselNumber_succ_eq_sum_descFactorial (n i : ℕ) :
    besselNumber (n + 1) i =
      ∑ k ∈ Finset.Iic (min n i), (n + 1 - k).descFactorial (i - k) * besselNumber n k := by
  induction i with
  | zero =>
    rw [min_zero, ← range_succ_eq_Iic, Finset.sum_range_one]
    simp
  | succ i ih =>
    by_cases hni : n < i
    · rw [besselNumber_eq_zero_of_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Iic] at hk
      have hlt : n + 1 - k < i + 1 - k := by omega
      rw [descFactorial_eq_zero_iff_lt.mpr hlt, zero_mul]
    · have hin : i ≤ n := not_lt.mp hni
      rcases eq_or_lt_of_le hin with rfl | hilt
      · have hmin1 : min i (i + 1) = i := by omega
        have hmin2 : min i i = i := min_self i
        rw [besselNumber_succ_succ (le_refl i), besselNumber_eq_zero_of_lt (lt_succ_self i),
          zero_add, show i + 1 - i = 1 by omega, one_mul, hmin1, ih, hmin2]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Iic] at hk
        have hd : (i + 1 - k).descFactorial (i + 1 - k) =
            (i + 1 - k).descFactorial (i - k) := by
          rw [show i + 1 - k = (i - k) + 1 by omega, descFactorial_succ,
            Nat.add_sub_cancel_left, one_mul]
        rw [hd]
      · have hmin1 : min n (i + 1) = i + 1 := by omega
        have hmin2 : min n i = i := by omega
        rw [hmin2] at ih
        rw [hmin1, ← range_succ_eq_Iic (i + 1), Finset.sum_range_succ, range_succ_eq_Iic i]
        have htop : (n + 1 - (i + 1)).descFactorial (i + 1 - (i + 1)) * besselNumber n (i + 1) =
            besselNumber n (i + 1) := by simp
        have hsum :
            (∑ k ∈ Finset.Iic i, (n + 1 - k).descFactorial (i + 1 - k) * besselNumber n k) =
              (n + 1 - i) *
                ∑ k ∈ Finset.Iic i, (n + 1 - k).descFactorial (i - k) * besselNumber n k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Iic] at hk
          rw [show i + 1 - k = (i - k) + 1 by omega, descFactorial_succ,
            show (n + 1 - k) - (i - k) = n + 1 - i by omega, mul_assoc]
        rw [htop, hsum, ← ih, besselNumber_succ_succ hin]
        ring

/-- Shifted falling-factorial convolution recurrence for `1 ≤ n`:
`a(n, i) = ∑ k ∈ Finset.Iic (min (n - 1) i), (n - k).descFactorial (i - k) * a(n - 1, k)`. -/
theorem besselNumber_eq_sum_descFactorial {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    besselNumber n i =
      ∑ k ∈ Finset.Iic (min (n - 1) i), (n - k).descFactorial (i - k) * besselNumber (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using besselNumber_succ_eq_sum_descFactorial m i

/-! ### Bessel numbers of the first kind (OEIS A001497) -/

/-- Bessel number of the first kind `B(n, k)` (OEIS A001497), given by `B(0, 0) = 1`,
`B(n, k) = a(n - 1, n - k)` for `1 ≤ k ≤ n`, and `0` otherwise. -/
@[expose] def besselFirst (n k : ℕ) : ℕ :=
  if n = 0 then (if k = 0 then 1 else 0)
  else if 1 ≤ k ∧ k ≤ n then besselNumber (n - 1) (n - k)
  else 0

/-- Definitional unfolding lemma for `PaperLib.Nat.besselFirst`. -/
theorem besselFirst_def (n k : ℕ) :
    besselFirst n k =
      if n = 0 then (if k = 0 then 1 else 0)
      else if 1 ≤ k ∧ k ≤ n then besselNumber (n - 1) (n - k)
      else 0 :=
  rfl

/-- Origin value `B(0, 0) = 1`. -/
@[simp, grind =]
theorem besselFirst_zero_zero : besselFirst 0 0 = 1 :=
  rfl

/-- Top-row vanishing `B(0, k + 1) = 0` for all `k : ℕ`. -/
@[simp, grind =]
theorem besselFirst_zero_succ (k : ℕ) : besselFirst 0 (k + 1) = 0 :=
  rfl

/-- Left-column vanishing `B(n + 1, 0) = 0` for all `n : ℕ`. -/
@[simp, grind =]
theorem besselFirst_succ_zero (n : ℕ) : besselFirst (n + 1) 0 = 0 :=
  rfl

/-- Above-diagonal vanishing `B(n, k) = 0` whenever `n < k`. -/
theorem besselFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) : besselFirst n k = 0 := by
  rw [besselFirst_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.ne_of_gt h]
  · simp [hn, not_le.mpr h]

/-- Expression of `PaperLib.Nat.besselFirst` in terms of `PaperLib.Nat.besselNumber` on `1 ≤ k ≤ n`:
`B(n, k) = a(n - 1, n - k)`. -/
theorem besselFirst_eq_besselNumber {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    besselFirst n k = besselNumber (n - 1) (n - k) := by
  have hn : n ≠ 0 := by omega
  simp [besselFirst_def, hn, hk1, hkn]

/-- Main-diagonal evaluation `B(n, n) = 1` for all `n : ℕ`. -/
@[simp, grind =]
theorem besselFirst_self (n : ℕ) : besselFirst n n = 1 := by
  rcases n with _ | n
  · rfl
  · rw [besselFirst_eq_besselNumber (by omega) (le_refl _), Nat.sub_self, besselNumber_zero_right]

/-- Column-`1` evaluation `B(n + 1, 1) = (2 * n - 1)‼` for all `n : ℕ`. -/
theorem besselFirst_succ_one (n : ℕ) : besselFirst (n + 1) 1 = (2 * n - 1)‼ := by
  rw [besselFirst_eq_besselNumber (le_refl 1) (by omega), Nat.add_sub_cancel, besselNumber_self]

/-- Strict positivity characterization for `PaperLib.Nat.besselFirst`:
`0 < B(n, k) ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ n)`. -/
theorem besselFirst_pos_iff {n k : ℕ} :
    0 < besselFirst n k ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ n) := by
  rw [besselFirst_def]
  rcases eq_or_ne n 0 with rfl | hn
  · rcases k with _ | k <;> simp
  · by_cases hk : 1 ≤ k ∧ k ≤ n
    · have hle : n - k ≤ n - 1 := by omega
      simp [hn, hk, hle]
    · simp [hn, hk]

/-- Exact division-free factorial identity for Bessel numbers of the first kind: whenever
`1 ≤ k ≤ n`, `2 ^ (n - k) * (n - k)! * (k - 1)! * B(n, k) = (2 * n - k - 1)!`. -/
theorem two_pow_mul_factorial_mul_factorial_mul_besselFirst {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    2 ^ (n - k) * (n - k).factorial * (k - 1).factorial * besselFirst n k =
      (2 * n - k - 1).factorial := by
  rw [besselFirst_eq_besselNumber hk1 hkn]
  have hle : n - k ≤ n - 1 := by omega
  have hsub : (n - 1) - (n - k) = k - 1 := by omega
  have hadd : (n - 1) + (n - k) = 2 * n - k - 1 := by omega
  have h := two_pow_mul_factorial_mul_factorial_mul_besselNumber hle
  rwa [hsub, hadd] at h

/-- Closed factorial quotient formula for `PaperLib.Nat.besselFirst` on `1 ≤ k ≤ n`:
`B(n, k) = (2 * n - k - 1)! / (2 ^ (n - k) * (n - k)! * (k - 1)!)`. -/
theorem besselFirst_eq_factorial_div {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    besselFirst n k =
      (2 * n - k - 1).factorial / (2 ^ (n - k) * (n - k).factorial * (k - 1).factorial) := by
  have hpos : 0 < 2 ^ (n - k) * (n - k).factorial * (k - 1).factorial := by positivity
  exact Nat.eq_div_of_mul_eq_right hpos.ne'
    (two_pow_mul_factorial_mul_factorial_mul_besselFirst hk1 hkn)

/-- Unconditional integer-cast recurrence for `PaperLib.Nat.besselFirst`, valid for all `n k : ℕ`:
`(B(n + 1, k + 1) : ℤ) = B(n, k) + (2 * n - 1 - k) * B(n, k + 1)`. -/
theorem cast_besselFirst_succ_succ (n k : ℕ) :
    (besselFirst (n + 1) (k + 1) : ℤ) =
      besselFirst n k + (2 * (n : ℤ) - 1 - k) * besselFirst n (k + 1) := by
  rcases n with _ | m
  · rcases k with _ | k
    · simp
    · rw [besselFirst_eq_zero_of_lt (by omega), besselFirst_zero_succ, besselFirst_zero_succ]
      simp
  · rcases k with _ | k
    · rw [besselFirst_succ_one, besselFirst_succ_zero, besselFirst_succ_one]
      have hdf : (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, doubleFactorial_add_one (2 * m)]
      rw [hdf]
      push_cast
      ring
    · by_cases hkm : k < m
      · have h1 : besselFirst (m + 2) (k + 2) = besselNumber (m + 1) (m - k) := by
          rw [besselFirst_eq_besselNumber (by omega) (by omega)]
          congr 1; omega
        have h2 : besselFirst (m + 1) (k + 1) = besselNumber m (m - k) := by
          rw [besselFirst_eq_besselNumber (by omega) (by omega)]
          congr 1; omega
        have h3 : besselFirst (m + 1) (k + 2) = besselNumber m (m - 1 - k) := by
          rw [besselFirst_eq_besselNumber (by omega) (by omega)]
          congr 1; omega
        have hstep := besselNumber_succ_succ_prev_row m (m - 1 - k)
        rw [show m - 1 - k + 1 = m - k by omega] at hstep
        rw [h1, h2, h3, hstep]
        push_cast
        have hlin : (m : ℤ) + ((m - 1 - k : ℕ) : ℤ) + 1 =
            2 * ((m : ℤ) + 1) - 1 - ((k : ℤ) + 1) := by omega
        rw [hlin]
      · rcases eq_or_lt_of_le (not_lt.mp hkm) with rfl | hgt
        · rw [besselFirst_self, besselFirst_self, besselFirst_eq_zero_of_lt (lt_succ_self _)]
          simp
        · rw [besselFirst_eq_zero_of_lt (by omega), besselFirst_eq_zero_of_lt (by omega),
            besselFirst_eq_zero_of_lt (by omega)]
          simp

/-- Triangular recurrence for `PaperLib.Nat.besselFirst` at `(n + 1, k + 1)` when `k ≤ n`:
`B(n + 1, k + 1) = B(n, k) + (2 * n - 1 - k) * B(n, k + 1)`. -/
theorem besselFirst_succ_succ {n k : ℕ} (hk : k ≤ n) :
    besselFirst (n + 1) (k + 1) =
      besselFirst n k + (2 * n - 1 - k) * besselFirst n (k + 1) := by
  rcases n with _ | m
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  · have hcast := cast_besselFirst_succ_succ (m + 1) k
    have hsub : ((2 * (m + 1) - 1 - k : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) - 1 - k := by omega
    rw [← hsub] at hcast
    exact_mod_cast hcast

/-- Triangular recurrence for `PaperLib.Nat.besselFirst` in `1`-indexed column form
(`1 ≤ k ≤ n + 1`): `B(n + 1, k) = B(n, k - 1) + (2 * n - k) * B(n, k)`. -/
theorem besselFirst_succ_left {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    besselFirst (n + 1) k = besselFirst n (k - 1) + (2 * n - k) * besselFirst n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hj : j ≤ n := by omega
  simpa [show 2 * n - (j + 1) = 2 * n - 1 - j by omega] using besselFirst_succ_succ hj

/-- Row `0` of the Bessel triangle of the first kind (OEIS A001497): `[1]`. -/
theorem besselFirst_row_zero : (List.range 1).map (besselFirst 0) = [1] := by
  decide

/-- Row `1` of the Bessel triangle of the first kind (OEIS A001497): `[0, 1]`. -/
theorem besselFirst_row_one : (List.range 2).map (besselFirst 1) = [0, 1] := by
  decide

/-- Row `2` of the Bessel triangle of the first kind (OEIS A001497): `[0, 1, 1]`. -/
theorem besselFirst_row_two : (List.range 3).map (besselFirst 2) = [0, 1, 1] := by
  decide

/-- Row `3` of the Bessel triangle of the first kind (OEIS A001497): `[0, 3, 3, 1]`. -/
theorem besselFirst_row_three : (List.range 4).map (besselFirst 3) = [0, 3, 3, 1] := by
  decide

/-- Row `4` of the Bessel triangle of the first kind (OEIS A001497): `[0, 15, 15, 6, 1]`. -/
theorem besselFirst_row_four : (List.range 5).map (besselFirst 4) = [0, 15, 15, 6, 1] := by
  decide

end PaperLib.Nat

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Krall–Frink Bessel polynomials -/

/-- The `n`-th Krall–Frink Bessel polynomial over a semiring `R`, defined by
`yₙ(X) = ∑ k ∈ Finset.range (n + 1), C (PaperLib.Nat.besselNumber n k : R) * X ^ k`. -/
noncomputable def besselPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (PaperLib.Nat.besselNumber n k : R) * X ^ k

/-- Definitional unfolding lemma for `PaperLib.Polynomial.besselPoly`. -/
theorem besselPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    besselPoly R n = ∑ k ∈ Finset.range (n + 1), C (PaperLib.Nat.besselNumber n k : R) * X ^ k := by
  rfl

/-- Every `k`-th coefficient of `PaperLib.Polynomial.besselPoly R n` equals
`(PaperLib.Nat.besselNumber n k : R)`. -/
@[simp, grind =]
theorem coeff_besselPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (besselPoly R n).coeff k = (PaperLib.Nat.besselNumber n k : R) := by
  rw [besselPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.besselNumber_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The `0`-th Krall–Frink Bessel polynomial is `1`. -/
@[simp]
theorem besselPoly_zero (R : Type*) [Semiring R] : besselPoly R 0 = 1 := by
  simp [besselPoly_def]

/-- The `1`-st Krall–Frink Bessel polynomial is `1 + X`. -/
theorem besselPoly_one (R : Type*) [Semiring R] : besselPoly R 1 = 1 + X := by
  rw [besselPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h11 : Nat.besselNumber 1 1 = 1 := Nat.besselNumber_self 1
  simp [h11]

/-- The `2`-nd Krall–Frink Bessel polynomial is `1 + C 3 * X + C 3 * X ^ 2`. -/
theorem besselPoly_two (R : Type*) [Semiring R] :
    besselPoly R 2 = 1 + C 3 * X + C 3 * X ^ 2 := by
  rw [besselPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h21 : Nat.besselNumber 2 1 = 3 := by decide
  have h22 : Nat.besselNumber 2 2 = 3 := by decide
  simp [h21, h22]

/-- The `3`-rd Krall–Frink Bessel polynomial is `1 + C 6 * X + C 15 * X ^ 2 + C 15 * X ^ 3`. -/
theorem besselPoly_three (R : Type*) [Semiring R] :
    besselPoly R 3 = 1 + C 6 * X + C 15 * X ^ 2 + C 15 * X ^ 3 := by
  rw [besselPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h31 : Nat.besselNumber 3 1 = 6 := by decide
  have h32 : Nat.besselNumber 3 2 = 15 := by decide
  have h33 : Nat.besselNumber 3 3 = 15 := by decide
  simp [h31, h32, h33]

/-- Krall–Frink Bessel polynomials commute with semiring homomorphisms `f : R →+* S`. -/
@[simp]
theorem map_besselPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (besselPoly R n).map f = besselPoly S n := by
  ext k
  simp

/-- Degree upper bound `(besselPoly R n).natDegree ≤ n` over any semiring `R`. -/
theorem natDegree_besselPoly_le (R : Type*) [Semiring R] (n : ℕ) :
    (besselPoly R n).natDegree ≤ n := by
  rw [natDegree_le_iff_degree_le, degree_le_iff_coeff_zero]
  intro k hk
  have hlt : n < k := WithBot.coe_lt_coe.mp hk
  rw [coeff_besselPoly, Nat.besselNumber_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Over a characteristic-zero semiring `R`, the `n`-th Krall–Frink Bessel polynomial has exact
degree `n`. -/
@[simp]
theorem natDegree_besselPoly (R : Type*) [Semiring R] [CharZero R] (n : ℕ) :
    (besselPoly R n).natDegree = n := by
  refine le_antisymm (natDegree_besselPoly_le R n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_besselPoly, Nat.besselNumber_self, Nat.cast_ne_zero]
  exact (Nat.doubleFactorial_pos _).ne'

/-- Over a characteristic-zero semiring `R`, the leading coefficient of `besselPoly R n` equals
`((2 * n - 1)‼ : R)`. -/
theorem leadingCoeff_besselPoly (R : Type*) [Semiring R] [CharZero R] (n : ℕ) :
    (besselPoly R n).leadingCoeff = ((2 * n - 1)‼ : R) := by
  rw [leadingCoeff, natDegree_besselPoly, coeff_besselPoly, Nat.besselNumber_self]

/-- Over a characteristic-zero semiring `R`, `besselPoly R n` is nonzero for every `n : ℕ`. -/
theorem besselPoly_ne_zero (R : Type*) [Semiring R] [CharZero R] (n : ℕ) :
    besselPoly R n ≠ 0 := by
  intro h
  have h0 : (besselPoly R n).coeff 0 = 0 := by simp [h]
  simp at h0

/-- Three-term linear recurrence for Krall–Frink Bessel polynomials over any semiring `R`:
`y_{n + 2}(X) = (2n + 3) X y_{n + 1}(X) + y_n(X)`. -/
theorem besselPoly_add_two (R : Type*) [Semiring R] (n : ℕ) :
    besselPoly R (n + 2) = C (2 * n + 3 : R) * X * besselPoly R (n + 1) + besselPoly R n := by
  ext k
  have hcast : (C (2 * n + 3 : R) : R[X]) = C (((2 * n + 3 : ℕ) : R)) := by push_cast; rfl
  rw [hcast, mul_assoc, coeff_add, coeff_C_mul]
  rcases k with _ | j
  · simp
  · rw [coeff_X_mul, coeff_besselPoly, coeff_besselPoly, coeff_besselPoly,
      Nat.besselNumber_add_two_succ]
    push_cast
    rfl

/-- Index-shifted three-term recurrence for Krall–Frink Bessel polynomials when `2 ≤ n`:
`y_n(X) = (2n - 1) X y_{n - 1}(X) + y_{n - 2}(X)`. -/
theorem besselPoly_eq_of_two_le (R : Type*) [Semiring R] {n : ℕ} (hn : 2 ≤ n) :
    besselPoly R n =
      C (((2 * n - 1 : ℕ) : R)) * X * besselPoly R (n - 1) + besselPoly R (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlin : ((2 * (m + 2) - 1 : ℕ) : R) = (2 * m + 3 : R) := by
    rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega]
    push_cast
    rfl
  simpa [hlin] using besselPoly_add_two R m

private lemma coeff_derivative_besselPoly (R : Type*) [Semiring R] (n m : ℕ) :
    (derivative (besselPoly R n)).coeff m =
      ((Nat.besselNumber n (m + 1) * (m + 1) : ℕ) : R) := by
  rw [coeff_derivative, coeff_besselPoly]
  push_cast
  rfl

private lemma coeff_derivative_derivative_besselPoly (R : Type*) [Semiring R] (n m : ℕ) :
    (derivative (derivative (besselPoly R n))).coeff m =
      ((Nat.besselNumber n (m + 2) * (m + 2) * (m + 1) : ℕ) : R) := by
  rw [coeff_derivative, coeff_derivative_besselPoly, show m + 1 + 1 = m + 2 from rfl]
  push_cast
  rfl

/-- Krall–Frink second-order linear differential equation over any semiring `R`:
`X ^ 2 * y_n''(X) + (2 X + 2) * y_n'(X) = n (n + 1) * y_n(X)`. -/
theorem besselPoly_differential_eq (R : Type*) [Semiring R] (n : ℕ) :
    X ^ 2 * derivative (derivative (besselPoly R n)) +
        (C 2 * X + C 2) * derivative (besselPoly R n) =
      C (n * (n + 1) : R) * besselPoly R n := by
  ext k
  have hC2 : (C 2 : R[X]) = C ((2 : ℕ) : R) := by norm_num
  have hCn : (C (n * (n + 1) : R) : R[X]) = C (((n * (n + 1) : ℕ) : R)) := by push_cast; rfl
  rw [sq, mul_assoc X X, add_mul, mul_assoc (C 2) X, hC2, hCn,
    coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  rcases k with _ | _ | m
  · rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_derivative_besselPoly, coeff_besselPoly,
      mul_zero, zero_add, zero_add, ← Nat.cast_mul, ← Nat.cast_mul]
    congr 1
    have h0 := Nat.besselNumber_diff_step n 0
    omega
  · rw [coeff_X_mul, coeff_X_mul_zero, coeff_X_mul, coeff_derivative_besselPoly,
      coeff_derivative_besselPoly, coeff_besselPoly, zero_add, ← Nat.cast_mul, ← Nat.cast_mul,
      ← Nat.cast_add, ← Nat.cast_mul]
    congr 1
    rw [Nat.zero_add]
    have h1 := Nat.besselNumber_diff_step n 1
    omega
  · rw [coeff_X_mul, coeff_X_mul, coeff_X_mul, coeff_derivative_derivative_besselPoly,
      coeff_derivative_besselPoly, coeff_derivative_besselPoly, coeff_besselPoly,
      ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_mul]
    congr 1
    calc
      Nat.besselNumber n (m + 2) * (m + 2) * (m + 1) +
          (2 * (Nat.besselNumber n (m + 2) * (m + 2)) +
            2 * (Nat.besselNumber n (m + 2 + 1) * (m + 2 + 1)))
        = (m + 2) * (m + 2 + 1) * Nat.besselNumber n (m + 2) +
            2 * (m + 2 + 1) * Nat.besselNumber n (m + 2 + 1) := by ring
      _ = n * (n + 1) * Nat.besselNumber n (m + 2) := Nat.besselNumber_diff_step n (m + 2)

end PaperLib.Polynomial

end
