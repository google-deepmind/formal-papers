module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Fibonacci Polynomials and Their Laplace Transforms

This module develops the basic algebraic theory of the **Fibonacci polynomials**
`Polynomial.fibonacciPoly R n` over an arbitrary semiring `R`, together with the evaluation of the
Laplace transform at $s = 1$ of real polynomials and of the Fibonacci polynomials
$F_n \in \mathbb{R}[X]$.

The Fibonacci polynomials are defined recursively by $F_0(X) = 0$, $F_1(X) = 1$, and
$F_{n+2}(X) = X F_{n+1}(X) + F_n(X)$. Over any semiring they commute with coefficient base change,
specialize at $X = 1$ to the Fibonacci numbers, are monic for $n \ge 1$ (with degree $n - 1$ over
any nontrivial semiring), and admit the explicit binomial expansion
$F_{n+1}(X) = \sum_{i=0}^{\lfloor n/2 \rfloor} \binom{n-i}{i} X^{n-2i}$. Evaluating the Laplace
transform at $s = 1$ via Euler's Gamma integral shows that $\int_0^\infty e^{-t} F_n(t)\,dt$ equals
the exact natural-number factorial-ratio sum
$\sum_{i=0}^{\lfloor (n-1)/2 \rfloor} (n - i - 1)! / i!$ for every $n \ge 1$.

## Main declarations

* `Polynomial.fibonacciPoly`: recursive definition of the Fibonacci polynomials over a semiring `R`,
  with base-value lemmas `Polynomial.fibonacciPoly_zero`, `Polynomial.fibonacciPoly_one`,
  `Polynomial.fibonacciPoly_add_two`, `Polynomial.fibonacciPoly_two`,
  `Polynomial.fibonacciPoly_three`, and `Polynomial.fibonacciPoly_four`.
* `Polynomial.map_fibonacciPoly`, `Polynomial.eval_one_fibonacciPoly`: compatibility with semiring
  homomorphisms and specialization at $1$ to `Nat.fib`.
* `Polynomial.monic_fibonacciPoly`, `Polynomial.natDegree_fibonacciPoly`,
  `Polynomial.fibonacciPoly_ne_zero`: monicity, degree, and nonvanishing over nontrivial semirings.
* `Polynomial.coeff_fibonacciPoly_succ`, `Polynomial.coeff_fibonacciPoly_succ_sub_two_mul`,
  `Polynomial.fibonacciPoly_succ_eq_sum`: explicit binomial coefficient and sum expansions.
* `Polynomial.integrableOn_exp_neg_mul_pow_Ioi`, `Polynomial.integral_exp_neg_mul_pow_Ioi`,
  `Polynomial.integrableOn_exp_neg_mul_eval_Ioi`, `Polynomial.integral_exp_neg_mul_eval_Ioi`,
  `Polynomial.integral_exp_neg_mul_eval_Ioi_eq_sum_range`: integrability and Laplace transform at
  $s = 1$ for monomials and real polynomials.
* `Polynomial.factorial_dvd_factorial_sub_of_le_div_two`, `Polynomial.choose_mul_factorial_eq_div`:
  factorial divisibility and binomial-factorial simplification.
* `Polynomial.integral_exp_neg_mul_fibonacciPoly_Ioi_zero`,
  `Polynomial.integral_exp_neg_mul_fibonacciPoly_Ioi_eq_sum_nat`,
  `Polynomial.integral_exp_neg_mul_fibonacciPoly_Ioi_eq_sum_div`: evaluation of
  $\int_0^\infty e^{-t} F_n(t)\,dt$ as an exact natural-number sum and as a real sum of factorial
  ratios.

## References

* Robert Frontczak, Taras Goy, *Chebyshev-Fibonacci polynomial relations using generating
  functions*, arXiv:2103.08015 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### Fibonacci polynomials -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The sequence of Fibonacci polynomials `F_n(X) ∈ R[X]` over a semiring `R`, defined recursively
by `F_0(X) = 0`, `F_1(X) = 1`, and `F_{n+2}(X) = X * F_{n+1}(X) + F_n(X)`. -/
noncomputable def fibonacciPoly : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => X * fibonacciPoly (n + 1) + fibonacciPoly n

/-- The zeroth Fibonacci polynomial is `0`. -/
@[simp, grind =]
theorem fibonacciPoly_zero : fibonacciPoly R 0 = 0 := rfl

/-- The first Fibonacci polynomial is `1`. -/
@[simp, grind =]
theorem fibonacciPoly_one : fibonacciPoly R 1 = 1 := rfl

/-- Three-term recurrence `F_{n+2}(X) = X * F_{n+1}(X) + F_n(X)` for Fibonacci polynomials. -/
@[simp, grind =]
theorem fibonacciPoly_add_two (n : ℕ) :
    fibonacciPoly R (n + 2) = X * fibonacciPoly R (n + 1) + fibonacciPoly R n := rfl

/-- The second Fibonacci polynomial is `X`. -/
theorem fibonacciPoly_two : fibonacciPoly R 2 = X := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, fibonacciPoly_add_two, fibonacciPoly_one, fibonacciPoly_zero,
    mul_one, add_zero]

/-- The third Fibonacci polynomial is `X ^ 2 + 1`. -/
theorem fibonacciPoly_three : fibonacciPoly R 3 = X ^ 2 + 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, fibonacciPoly_add_two, fibonacciPoly_two, fibonacciPoly_one,
    sq]

/-- The fourth Fibonacci polynomial is `X ^ 3 + 2 * X`. -/
theorem fibonacciPoly_four : fibonacciPoly R 4 = X ^ 3 + 2 * X := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, fibonacciPoly_add_two, fibonacciPoly_three, fibonacciPoly_two,
    mul_add, mul_one, ← pow_succ', add_assoc, ← two_mul]

end Semiring

/-- Mapping coefficients along a semiring homomorphism preserves Fibonacci polynomials. -/
@[simp]
theorem map_fibonacciPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (fibonacciPoly R n).map f = fibonacciPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp [ih0, ih1]

section Semiring

variable (R : Type*) [Semiring R]

/-- Evaluating the `n`-th Fibonacci polynomial over a semiring `R` at `1` yields the `n`-th
Fibonacci number cast into `R`. -/
@[simp]
theorem eval_one_fibonacciPoly (n : ℕ) :
    (fibonacciPoly R n).eval 1 = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [fibonacciPoly_add_two, eval_add, (commute_X _).eq, eval_mul_X, ih1, ih0, mul_one,
      Nat.fib_add_two, Nat.cast_add, add_comm]

private lemma monic_and_natDegree_fibonacciPoly [Nontrivial R] (n : ℕ) :
    (fibonacciPoly R (n + 1)).Monic ∧ (fibonacciPoly R (n + 1)).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨monic_one, natDegree_one⟩
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, fibonacciPoly_two]
    exact ⟨monic_X, natDegree_X⟩
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, fibonacciPoly_add_two]
    have hXp_monic : (X * fibonacciPoly R (n + 2)).Monic := monic_X.mul ih1.1
    have hXp_deg : (X * fibonacciPoly R (n + 2)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul ih1.1, natDegree_X, ih1.2]
      omega
    have hlt : (fibonacciPoly R (n + 1)).natDegree < (X * fibonacciPoly R (n + 2)).natDegree := by
      rw [ih0.2, hXp_deg]
      omega
    refine ⟨hXp_monic.add_of_left (degree_lt_degree hlt), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hXp_deg]

/-- For every natural number `n`, the Fibonacci polynomial `F_{n+1}(X)` is monic over any semiring
`R`. -/
theorem monic_fibonacciPoly (n : ℕ) : (fibonacciPoly R (n + 1)).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (monic_and_natDegree_fibonacciPoly R n).1

/-- Over a nontrivial semiring `R`, the Fibonacci polynomial `F_{n+1}(X)` has degree `n`. -/
@[simp]
theorem natDegree_fibonacciPoly [Nontrivial R] (n : ℕ) :
    (fibonacciPoly R (n + 1)).natDegree = n :=
  (monic_and_natDegree_fibonacciPoly R n).2

/-- Over a nontrivial semiring `R`, every Fibonacci polynomial `F_n(X)` with `n ≥ 1` is nonzero. -/
theorem fibonacciPoly_ne_zero [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    fibonacciPoly R n ≠ 0 := by
  cases n with
  | zero => omega
  | succ m => exact (monic_fibonacciPoly R m).ne_zero

/-- Explicit coefficient formula for `F_{n+1}(X)`: the coefficient of `X ^ k` is
`((n + k) / 2).choose ((n - k) / 2)` when `k ≤ n` and `n - k` is even, and `0` otherwise. -/
theorem coeff_fibonacciPoly_succ (n k : ℕ) :
    (fibonacciPoly R (n + 1)).coeff k =
      if k ≤ n ∧ (n - k) % 2 = 0 then
        (((n + k) / 2).choose ((n - k) / 2) : R)
      else 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [fibonacciPoly_one, coeff_one]
    split_ifs <;> simp_all
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, fibonacciPoly_two, coeff_X]
    split_ifs with h1 h2
    · subst h1; simp
    · omega
    · omega
    · rfl
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, fibonacciPoly_add_two, coeff_add]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, zero_add, ih0 0]
      split_ifs <;> first | omega | simp
    | succ m =>
      rw [coeff_X_mul, ih1 m, ih0 (m + 1)]
      split_ifs with h1 h2 hcond
      · rw [← Nat.cast_add]
        congr 1
        have hr1 : (n + 1 + m) / 2 = (n + (m + 1)) / 2 := by omega
        have hr2 : (n + 2 + (m + 1)) / 2 = (n + (m + 1)) / 2 + 1 := by omega
        have hj : (n + 1 - m) / 2 = (n - (m + 1)) / 2 + 1 := by omega
        have hj2 : (n + 2 - (m + 1)) / 2 = (n - (m + 1)) / 2 + 1 := by omega
        rw [hr1, hr2, hj, hj2, add_comm, Nat.choose_succ_succ]
      · omega
      · have hm : m = n + 1 := by omega
        subst hm
        simp
      · omega
      · omega
      · omega
      · omega
      · exact add_zero 0

/-- For `2 * i ≤ n`, the coefficient of `X ^ (n - 2 * i)` in `F_{n+1}(X)` is `(n - i).choose i`.
-/
theorem coeff_fibonacciPoly_succ_sub_two_mul {n i : ℕ} (hi : 2 * i ≤ n) :
    (fibonacciPoly R (n + 1)).coeff (n - 2 * i) = ((n - i).choose i : R) := by
  rw [coeff_fibonacciPoly_succ]
  split_ifs with hcond
  · have h1 : (n + (n - 2 * i)) / 2 = n - i := by omega
    have h2 : (n - (n - 2 * i)) / 2 = i := by omega
    rw [h1, h2]
  · omega

/-- Explicit binomial sum expansion of the Fibonacci polynomial `F_{n+1}(X)` over any semiring `R`.
-/
theorem fibonacciPoly_succ_eq_sum (n : ℕ) :
    fibonacciPoly R (n + 1) =
      ∑ i ∈ Finset.range (n / 2 + 1), C ((n - i).choose i : R) * X ^ (n - 2 * i) := by
  ext k
  rw [coeff_fibonacciPoly_succ, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hcond
  · symm
    rw [Finset.sum_eq_single ((n - k) / 2)]
    · split_ifs with hk
      · have h1 : n - (n - k) / 2 = (n + k) / 2 := by omega
        rw [h1]
      · omega
    · intro i hi hne
      rw [Finset.mem_range] at hi
      split_ifs with hk
      · omega
      · rfl
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    split_ifs with hk
    · omega
    · rfl

end Semiring

/-! ### Laplace transform at `s = 1` of polynomials and Fibonacci polynomials -/

section Laplace

open MeasureTheory

/-- The monomial Laplace integrand `t ↦ exp (-t) * t ^ k` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_pow_Ioi (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ k) (Set.Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)

/-- The Laplace transform of `t ^ k` at `s = 1` is `k!`. -/
theorem integral_exp_neg_mul_pow_Ioi (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ k = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using h.symm

private lemma exp_neg_mul_eval_eq_sum (f : ℝ[X]) (t : ℝ) :
    Real.exp (-t) * f.eval t =
      ∑ k ∈ f.support, f.coeff k * (Real.exp (-t) * t ^ k) := by
  rw [eval_eq_sum, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- For any real polynomial `f`, the Laplace integrand `t ↦ exp (-t) * f.eval t` is integrable on
`(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_eval_Ioi (f : ℝ[X]) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * f.eval t) (Set.Ioi 0) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * f.eval t) =
      fun t ↦ ∑ k ∈ f.support, f.coeff k * (Real.exp (-t) * t ^ k) := by
    ext t
    exact exp_neg_mul_eval_eq_sum f t
  rw [hfun]
  exact integrable_finsetSum _ fun k _ ↦
    (integrableOn_exp_neg_mul_pow_Ioi k).const_mul (f.coeff k)

/-- The Laplace transform of a real polynomial `f` at `s = 1` equals the sum over `f.support` of
`f.coeff k * k!`. -/
theorem integral_exp_neg_mul_eval_Ioi (f : ℝ[X]) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * f.eval t =
      ∑ k ∈ f.support, f.coeff k * (k.factorial : ℝ) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * f.eval t) =
      fun t ↦ ∑ k ∈ f.support, f.coeff k * (Real.exp (-t) * t ^ k) := by
    ext t
    exact exp_neg_mul_eval_eq_sum f t
  rw [hfun, integral_finsetSum _ fun k _ ↦
    (integrableOn_exp_neg_mul_pow_Ioi k).const_mul (f.coeff k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_exp_neg_mul_pow_Ioi]

/-- The Laplace transform of a real polynomial `f` at `s = 1` expressed as a sum over
`Finset.range (f.natDegree + 1)`. -/
theorem integral_exp_neg_mul_eval_Ioi_eq_sum_range (f : ℝ[X]) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * f.eval t =
      ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (k.factorial : ℝ) := by
  rw [integral_exp_neg_mul_eval_Ioi]
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp k hk))
  · simp [notMem_support_iff.mp hk]

/-- For `1 ≤ n` and `i ≤ (n - 1) / 2`, `i!` divides `(n - i - 1)!`. -/
theorem factorial_dvd_factorial_sub_of_le_div_two {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ (n - 1) / 2) :
    i.factorial ∣ (n - i - 1).factorial :=
  Nat.factorial_dvd_factorial (by omega)

/-- For `2 * i ≤ m`, `(m - i).choose i * (m - 2 * i)! = (m - i)! / i!` in `ℕ`. -/
theorem choose_mul_factorial_eq_div {m i : ℕ} (hi : 2 * i ≤ m) :
    (m - i).choose i * (m - 2 * i).factorial = (m - i).factorial / i.factorial := by
  have hle : i ≤ m - i := by omega
  have hsub : m - i - i = m - 2 * i := by omega
  have hmul : (m - i).choose i * (m - 2 * i).factorial * i.factorial = (m - i).factorial := by
    calc
      (m - i).choose i * (m - 2 * i).factorial * i.factorial
          = (m - i).choose i * i.factorial * (m - i - i).factorial := by
            rw [hsub, mul_right_comm]
      _ = (m - i).factorial := Nat.choose_mul_factorial_mul_factorial hle
  exact Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero i) hmul

/-- The Laplace transform of `F_0(X) = 0` at `s = 1` is `0`. -/
theorem integral_exp_neg_mul_fibonacciPoly_Ioi_zero :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (fibonacciPoly ℝ 0).eval t = 0 := by
  simp

/-- For `n ≥ 1`, the Laplace transform of the Fibonacci polynomial `F_n` at `s = 1` equals the
natural-number sum `∑ i ∈ Finset.range ((n - 1) / 2 + 1), (n - i - 1)! / i!` cast to `ℝ`. -/
theorem integral_exp_neg_mul_fibonacciPoly_Ioi_eq_sum_nat (n : ℕ) (hn : 1 ≤ n) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (fibonacciPoly ℝ n).eval t =
      ((∑ i ∈ Finset.range ((n - 1) / 2 + 1), (n - i - 1).factorial / i.factorial : ℕ) : ℝ) := by
  cases n with
  | zero => omega
  | succ m =>
    have hfun : (fun t : ℝ ↦ Real.exp (-t) * (fibonacciPoly ℝ (m + 1)).eval t) =
        fun t ↦ ∑ i ∈ Finset.range (m / 2 + 1),
          ((m - i).choose i : ℝ) * (Real.exp (-t) * t ^ (m - 2 * i)) := by
      ext t
      rw [fibonacciPoly_succ_eq_sum, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [hfun, integral_finsetSum _ fun i _ ↦
      (integrableOn_exp_neg_mul_pow_Ioi (m - 2 * i)).const_mul _]
    simp only [Nat.add_sub_cancel, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have h2i : 2 * i ≤ m := by omega
    rw [integral_const_mul, integral_exp_neg_mul_pow_Ioi, ← Nat.cast_mul,
      choose_mul_factorial_eq_div h2i]
    have hsub : m + 1 - i - 1 = m - i := by omega
    rw [hsub]

/-- For `n ≥ 1`, the Laplace transform of the Fibonacci polynomial `F_n` at `s = 1` equals the
sum of real factorial ratios `∑ i ∈ Finset.range ((n - 1) / 2 + 1), (n - i - 1)! / i!`. -/
theorem integral_exp_neg_mul_fibonacciPoly_Ioi_eq_sum_div (n : ℕ) (hn : 1 ≤ n) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (fibonacciPoly ℝ n).eval t =
      ∑ i ∈ Finset.range ((n - 1) / 2 + 1), ((n - i - 1).factorial : ℝ) / (i.factorial : ℝ) := by
  rw [integral_exp_neg_mul_fibonacciPoly_Ioi_eq_sum_nat n hn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hle : i ≤ (n - 1) / 2 := by omega
  rw [Nat.cast_div (factorial_dvd_factorial_sub_of_le_div_two hn hle)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]

end Laplace

end Polynomial
