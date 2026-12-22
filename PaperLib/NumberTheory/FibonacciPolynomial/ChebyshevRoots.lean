module

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Pell Polynomials, Formal Derivatives, Chebyshev Bridges, and Trigonometric Roots

This module extends `PaperLib.NumberTheory.FibonacciPolynomial.Lucas` with the algebraic and
analytic theory of the **Pell** and **Pell–Lucas polynomials** (`Polynomial.pellPoly`,
`Polynomial.pellLucasPoly`), degree and formal derivative formulas for `Polynomial.lucasPoly` and
`Polynomial.fibonacciPoly`, bridges to the Chebyshev polynomials `Polynomial.Chebyshev.T` and
`Polynomial.Chebyshev.U` over `ℂ` and at `3`, and the complex trigonometric root factorizations
of Fibonacci and Lucas polynomials over `ℝ[X]`:

* Positivity, parity, and lower bounds `Nat.pell_pos`, `Nat.pell_ne_zero`, `Nat.pellLucas_pos`,
  `Nat.two_lt_pellLucas`, and `Nat.even_pellLucas`.
* Recursive definitions `Polynomial.pellPoly` and `Polynomial.pellLucasPoly`, base-change
  invariance, $2X$-composition identities `P_n(X) = F_n(2X)` and `Q_n(X) = L_n(2X)`, and
  arithmetic specializations at $1$.
* Monicity, degree, and nonvanishing of `lucasPoly`, linear companion and norm identities
  $L_n(X)^2 - (X^2 + 4) F_n(X)^2 = 4 (-1)^n$, and formal derivative formulas
  $L_n'(X) = n F_n(X)$ and $(X^2 + 4) F_n'(X) = n L_n(X) - X F_n(X)$.
* Bridges to Chebyshev polynomials `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U` over
  $\mathbb{C}$ and at $3$, parity laws, purely imaginary trigonometric roots, monic quadratic
  product factorizations over $\mathbb{R}[X]$, and nonvanishing on $\mathbb{R} \setminus \{0\}$.

## Main declarations

* `Nat.pell_pos`, `Nat.pell_ne_zero`, `Nat.pellLucas_pos`, `Nat.two_lt_pellLucas`,
  `Nat.even_pellLucas`: positivity, lower bounds, and evenness of Pell and Pell–Lucas numbers.
* `Polynomial.pellPoly`, `Polynomial.pellLucasPoly`: Pell polynomials $P_n(X)$ and Pell–Lucas
  polynomials $Q_n(X)$ over a semiring $R$.
* `Polynomial.map_pellPoly`, `Polynomial.map_pellLucasPoly`,
  `Polynomial.pellPoly_eq_comp_two_mul_X`, `Polynomial.pellLucasPoly_eq_comp_two_mul_X`,
  `Polynomial.eval_pellPoly`, `Polynomial.eval_pellLucasPoly`, `Polynomial.eval_one_pellPoly`,
  `Polynomial.eval_one_pellLucasPoly`: base-change invariance, $2X$-composition identities, and
  arithmetic specializations at $1$.
* `Polynomial.monic_lucasPoly`, `Polynomial.natDegree_lucasPoly`, `Polynomial.lucasPoly_ne_zero`,
  `Polynomial.two_mul_fibonacciPoly_succ_eq`, `Polynomial.lucasPoly_sq_sub_mul_fibonacciPoly_sq`,
  `Polynomial.derivative_lucasPoly`, `Polynomial.X_sq_add_four_mul_derivative_fibonacciPoly`,
  `Polynomial.eval_derivative_fibonacciPoly_real`: degree, companion, norm, and derivative laws.
* `Polynomial.eval_lucasPoly_two_mul_complex`, `Polynomial.eval_pellLucasPoly_complex`,
  `Polynomial.pellLucas_complex_eq_chebyshev_T_I`, `Polynomial.eval_fibonacciPoly_two_mul_complex`,
  `Polynomial.eval_pellPoly_complex`, `Polynomial.pell_complex_eq_chebyshev_U_I`,
  `Polynomial.two_mul_chebyshev_T_eval_three`, `Polynomial.chebyshev_T_eval_three_real`,
  `Polynomial.two_mul_chebyshev_U_eval_three`, `Polynomial.chebyshev_U_eval_three_real`: Chebyshev
  bridges over $\mathbb{C}$ and evaluations at $3$.
* `Polynomial.fibonacciPoly_two_mul_eq_prod`, `Polynomial.fibonacciPoly_two_mul_add_one_eq_prod`,
  `Polynomial.lucasPoly_two_mul_eq_prod`, `Polynomial.lucasPoly_two_mul_add_one_eq_prod`,
  `Polynomial.eval_fibonacciPoly_real_ne_zero`, `Polynomial.eval_lucasPoly_real_ne_zero`: complex
  trigonometric roots, quadratic factorizations in $\mathbb{R}[X]$, and nonvanishing on nonzero
  reals.

## References

* Lejla Smajlović, Zenan Šabanac, Lamija Šćeta, *Relations between Chebyshev, Fibonacci and
  Lucas polynomials via trigonometric sums*, arXiv:2403.12516 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Positivity, lower bounds, and parity for Pell and Pell–Lucas numbers -/

/-- Every Pell number `pell n` with `1 ≤ n` is strictly positive. -/
theorem pell_pos {n : ℕ} (hn : 1 ≤ n) : 0 < pell n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => decide
  | more n _ ih1 =>
    rw [pell_add_two]
    have h1 : 0 < pell (n + 1) := ih1 (by omega)
    omega

/-- Every Pell number `pell n` with `1 ≤ n` is nonzero. -/
theorem pell_ne_zero {n : ℕ} (hn : 1 ≤ n) : pell n ≠ 0 :=
  Nat.ne_of_gt (pell_pos hn)

/-- Every Pell–Lucas number is strictly positive. -/
theorem pellLucas_pos (n : ℕ) : 0 < pellLucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    rw [pellLucas_add_two]
    omega

/-- Every Pell–Lucas number `pellLucas n` with `2 ≤ n` is strictly greater than `2`. -/
theorem two_lt_pellLucas {n : ℕ} (hn : 2 ≤ n) : 2 < pellLucas n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := pellLucas_pos (k + 1)
  have h0 := pellLucas_pos k
  rw [pellLucas_add_two]
  omega

/-- Every Pell–Lucas number `pellLucas n` is even (`pellLucas n = L_n(2)`). -/
theorem even_pellLucas (n : ℕ) : Even (pellLucas n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, rfl⟩
  | one => exact ⟨1, rfl⟩
  | more n ih0 ih1 =>
    obtain ⟨a, ha⟩ := ih0
    obtain ⟨b, hb⟩ := ih1
    rw [pellLucas_add_two, ha, hb]
    exact ⟨2 * b + a, by ring⟩

private lemma pell_add_four_add (k : ℕ) : pell (k + 4) + pell k = 6 * pell (k + 2) := by
  have h1 : pell (k + 4) = 2 * pell (k + 3) + pell (k + 2) := pell_add_two (k + 2)
  have h2 : pell (k + 3) = 2 * pell (k + 2) + pell (k + 1) := pell_add_two (k + 1)
  have h3 : pell (k + 2) = 2 * pell (k + 1) + pell k := pell_add_two k
  rw [h1, h2, h3]
  ring

private lemma pellLucas_add_four_add (k : ℕ) :
    pellLucas (k + 4) + pellLucas k = 6 * pellLucas (k + 2) := by
  have h1 : pellLucas (k + 4) = 2 * pellLucas (k + 3) + pellLucas (k + 2) :=
    pellLucas_add_two (k + 2)
  have h2 : pellLucas (k + 3) = 2 * pellLucas (k + 2) + pellLucas (k + 1) :=
    pellLucas_add_two (k + 1)
  have h3 : pellLucas (k + 2) = 2 * pellLucas (k + 1) + pellLucas k := pellLucas_add_two k
  rw [h1, h2, h3]
  ring

end Nat

namespace Polynomial

/-! ### Pell and Pell–Lucas polynomials -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The sequence of Pell polynomials `P_n(X) ∈ R[X]` over a semiring `R`, defined recursively by
`P_0(X) = 0`, `P_1(X) = 1`, and `P_{n+2}(X) = 2 * X * P_{n+1}(X) + P_n(X)`. -/
noncomputable def pellPoly : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * X * pellPoly (n + 1) + pellPoly n

/-- Explicit recursive characterization of `Polynomial.pellPoly`. -/
theorem pellPoly_def (n : ℕ) :
    pellPoly R n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => 2 * X * pellPoly R (n + 1) + pellPoly R n := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-- The zeroth Pell polynomial is `0`. -/
@[simp, grind =]
theorem pellPoly_zero : pellPoly R 0 = 0 := rfl

/-- The first Pell polynomial is `1`. -/
@[simp, grind =]
theorem pellPoly_one : pellPoly R 1 = 1 := rfl

/-- Three-term recurrence `P_{n+2}(X) = 2 * X * P_{n+1}(X) + P_n(X)` for Pell polynomials. -/
@[simp, grind =]
theorem pellPoly_add_two (n : ℕ) :
    pellPoly R (n + 2) = 2 * X * pellPoly R (n + 1) + pellPoly R n := rfl

/-- The second Pell polynomial is `2 * X`. -/
theorem pellPoly_two : pellPoly R 2 = 2 * X := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, pellPoly_add_two, pellPoly_one, pellPoly_zero, mul_one,
    add_zero]

/-- The sequence of Pell–Lucas polynomials `Q_n(X) ∈ R[X]` over a semiring `R`, defined recursively
by `Q_0(X) = 2`, `Q_1(X) = 2 * X`, and `Q_{n+2}(X) = 2 * X * Q_{n+1}(X) + Q_n(X)`. -/
noncomputable def pellLucasPoly : ℕ → R[X]
  | 0 => 2
  | 1 => 2 * X
  | n + 2 => 2 * X * pellLucasPoly (n + 1) + pellLucasPoly n

/-- Explicit recursive characterization of `Polynomial.pellLucasPoly`. -/
theorem pellLucasPoly_def (n : ℕ) :
    pellLucasPoly R n = match n with
      | 0 => 2
      | 1 => 2 * X
      | n + 2 => 2 * X * pellLucasPoly R (n + 1) + pellLucasPoly R n := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-- The zeroth Pell–Lucas polynomial is `2`. -/
@[simp, grind =]
theorem pellLucasPoly_zero : pellLucasPoly R 0 = 2 := rfl

/-- The first Pell–Lucas polynomial is `2 * X`. -/
@[simp, grind =]
theorem pellLucasPoly_one : pellLucasPoly R 1 = 2 * X := rfl

/-- Three-term recurrence `Q_{n+2}(X) = 2 * X * Q_{n+1}(X) + Q_n(X)` for Pell–Lucas polynomials. -/
@[simp, grind =]
theorem pellLucasPoly_add_two (n : ℕ) :
    pellLucasPoly R (n + 2) = 2 * X * pellLucasPoly R (n + 1) + pellLucasPoly R n := rfl

/-- The second Pell–Lucas polynomial is `4 * X ^ 2 + 2`. -/
theorem pellLucasPoly_two : pellLucasPoly R 2 = 4 * X ^ 2 + 2 := by
  have h : pellLucasPoly R 2 = 2 * X * (2 * X) + 2 := rfl
  rw [h]
  congr 1
  calc
    2 * (X : R[X]) * (2 * X) = 2 * (X * 2) * X := by simp only [mul_assoc]
    _ = 2 * (2 * X) * X := by rw [(commute_X (2 : R[X])).eq]
    _ = (2 * 2) * (X * X) := by simp only [mul_assoc]
    _ = 4 * X ^ 2 := by
      rw [show (2 : R[X]) * 2 = 4 by norm_num, sq]

end Semiring

/-! ### Base change, compositions, and evaluations -/

/-- Mapping coefficients along a semiring homomorphism preserves Pell polynomials. -/
@[simp]
theorem map_pellPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (pellPoly R n).map f = pellPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => simp [ih0, ih1]

/-- Mapping coefficients along a semiring homomorphism preserves Pell–Lucas polynomials. -/
@[simp]
theorem map_pellLucasPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (pellLucasPoly R n).map f = pellLucasPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => simp [ih0, ih1]

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Over a commutative semiring `R`, the `n`-th Pell polynomial equals `(fibonacciPoly R n)`
composed with `2 * X`. -/
theorem pellPoly_eq_comp_two_mul_X (n : ℕ) :
    pellPoly R n = (fibonacciPoly R n).comp (2 * X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp [ih0, ih1, add_comp, mul_comp]

/-- Over a commutative semiring `R`, the `n`-th Pell–Lucas polynomial equals `(lucasPoly R n)`
composed with `2 * X`. -/
theorem pellLucasPoly_eq_comp_two_mul_X (n : ℕ) :
    pellLucasPoly R n = (lucasPoly R n).comp (2 * X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp [ih0, ih1, add_comp, mul_comp]

end CommSemiring

/-- Over a commutative semiring `R`, evaluating the `n`-th Pell polynomial at `x` equals evaluating
the `n`-th Fibonacci polynomial at `2 * x`. -/
theorem eval_pellPoly {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (pellPoly R n).eval x = (fibonacciPoly R n).eval (2 * x) := by
  rw [pellPoly_eq_comp_two_mul_X, eval_comp, eval_mul, eval_ofNat, eval_X]

/-- Over a commutative semiring `R`, evaluating the `n`-th Pell–Lucas polynomial at `x` equals
evaluating the `n`-th Lucas polynomial at `2 * x`. -/
theorem eval_pellLucasPoly {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (pellLucasPoly R n).eval x = (lucasPoly R n).eval (2 * x) := by
  rw [pellLucasPoly_eq_comp_two_mul_X, eval_comp, eval_mul, eval_ofNat, eval_X]

section Semiring

variable (R : Type*) [Semiring R]

private lemma eval_two_mul_X_mul (p : R[X]) (x : R) :
    (2 * X * p).eval x = 2 * (p.eval x * x) := by
  calc
    (2 * X * p).eval x = ((X + X) * p).eval x := by rw [two_mul]
    _ = (p * X + p * X).eval x := by rw [add_mul, (commute_X p).eq]
    _ = p.eval x * x + p.eval x * x := by rw [eval_add, eval_mul_X]
    _ = 2 * (p.eval x * x) := by rw [← two_mul]

/-- Evaluating the `n`-th Pell polynomial over a semiring `R` at `1` yields the `n`-th Pell number
`Nat.pell n` cast into `R`. -/
@[simp]
theorem eval_one_pellPoly (n : ℕ) :
    (pellPoly R n).eval 1 = (Nat.pell n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [pellPoly_add_two, eval_add, eval_two_mul_X_mul, mul_one, ih1, ih0, Nat.pell_add_two]
    push_cast
    rfl

/-- Evaluating the `n`-th Pell–Lucas polynomial over a semiring `R` at `1` yields the `n`-th
Pell–Lucas number `Nat.pellLucas n` cast into `R`. -/
@[simp]
theorem eval_one_pellLucasPoly (n : ℕ) :
    (pellLucasPoly R n).eval 1 = (Nat.pellLucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pellLucasPoly_one, two_mul, eval_add, eval_X, Nat.pellLucas_one, Nat.cast_ofNat,
      one_add_one_eq_two]
  | more n ih0 ih1 =>
    rw [pellLucasPoly_add_two, eval_add, eval_two_mul_X_mul, mul_one, ih1, ih0,
      Nat.pellLucas_add_two]
    push_cast
    rfl

/-! ### Monicity, degree, and nonvanishing of Lucas polynomials -/

private lemma monic_and_natDegree_lucasPoly_succ [Nontrivial R] (m : ℕ) :
    (lucasPoly R (m + 1)).Monic ∧ (lucasPoly R (m + 1)).natDegree = m + 1 := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨monic_X, natDegree_X⟩
  | one =>
    rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, lucasPoly_add_two, lucasPoly_one, lucasPoly_zero,
      ← C_ofNat]
    have hXX_monic : (X * X : R[X]).Monic := monic_X.mul monic_X
    have hXX_deg : (X * X : R[X]).natDegree = 2 := by
      rw [monic_X.natDegree_mul monic_X, natDegree_X]
    have hlt : (C (2 : R)).natDegree < (X * X : R[X]).natDegree := by
      rw [natDegree_C, hXX_deg]
      omega
    refine ⟨hXX_monic.add_of_left (degree_lt_degree hlt), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hXX_deg]
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, lucasPoly_add_two]
    have hXp_monic : (X * lucasPoly R (m + 2)).Monic := monic_X.mul ih1.1
    have hXp_deg : (X * lucasPoly R (m + 2)).natDegree = m + 3 := by
      rw [monic_X.natDegree_mul ih1.1, natDegree_X, ih1.2]
      omega
    have hlt : (lucasPoly R (m + 1)).natDegree < (X * lucasPoly R (m + 2)).natDegree := by
      rw [ih0.2, hXp_deg]
      omega
    refine ⟨hXp_monic.add_of_left (degree_lt_degree hlt), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hXp_deg]

/-- Every Lucas polynomial `lucasPoly R n` with `1 ≤ n` is monic over any semiring `R`. -/
theorem monic_lucasPoly {n : ℕ} (hn : 1 ≤ n) : (lucasPoly R n).Monic := by
  cases n with
  | zero => omega
  | succ m =>
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    · exact (monic_and_natDegree_lucasPoly_succ R m).1

/-- Over a nontrivial semiring `R`, the `n`-th Lucas polynomial has degree `n`. -/
@[simp]
theorem natDegree_lucasPoly [Nontrivial R] (n : ℕ) :
    (lucasPoly R n).natDegree = n := by
  cases n with
  | zero =>
    rw [lucasPoly_zero, ← C_ofNat, natDegree_C]
  | succ m => exact (monic_and_natDegree_lucasPoly_succ R m).2

/-- Over a nontrivial semiring `R`, every Lucas polynomial `lucasPoly R n` with `1 ≤ n` is
nonzero. -/
theorem lucasPoly_ne_zero [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    lucasPoly R n ≠ 0 :=
  (monic_lucasPoly R hn).ne_zero

/-! ### Companion, norm, and derivative identities -/

/-- Linear companion identity `2 * F_{n+1}(X) = X * F_n(X) + L_n(X)` over any semiring `R`. -/
theorem two_mul_fibonacciPoly_succ_eq (n : ℕ) :
    2 * fibonacciPoly R (n + 1) = X * fibonacciPoly R n + lucasPoly R n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [fibonacciPoly_one, mul_one, fibonacciPoly_zero, mul_zero, zero_add, lucasPoly_zero]
  | one =>
    rw [fibonacciPoly_two, fibonacciPoly_one, mul_one, lucasPoly_one, two_mul]
  | more n ih0 ih1 =>
    calc
      2 * fibonacciPoly R (n + 3)
        = (X * fibonacciPoly R (n + 2) + fibonacciPoly R (n + 1)) +
            (X * fibonacciPoly R (n + 2) + fibonacciPoly R (n + 1)) := by
              rw [fibonacciPoly_add_two, two_mul]
      _ = X * (2 * fibonacciPoly R (n + 2)) + 2 * fibonacciPoly R (n + 1) := by
            rw [two_mul (fibonacciPoly R (n + 2)), two_mul (fibonacciPoly R (n + 1)), mul_add]
            ac_rfl
      _ = X * (X * fibonacciPoly R (n + 1) + lucasPoly R (n + 1)) +
            (X * fibonacciPoly R n + lucasPoly R n) := by rw [ih1, ih0]
      _ = X * (X * fibonacciPoly R (n + 1) + fibonacciPoly R n) +
            (X * lucasPoly R (n + 1) + lucasPoly R n) := by
            simp only [mul_add]
            ac_rfl
      _ = X * fibonacciPoly R (n + 2) + lucasPoly R (n + 2) := by
            rw [← fibonacciPoly_add_two, ← lucasPoly_add_two]

/-- Over any semiring `R`, the formal derivative of `L_n(X)` equals `n * F_n(X)`. -/
@[simp]
theorem derivative_lucasPoly (n : ℕ) :
    (lucasPoly R n).derivative = n * fibonacciPoly R n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [lucasPoly_zero, ← C_ofNat, derivative_C, Nat.cast_zero, zero_mul]
  | one =>
    rw [lucasPoly_one, derivative_X, Nat.cast_one, fibonacciPoly_one, one_mul]
  | more n ih0 ih1 =>
    rw [lucasPoly_add_two, derivative_add, derivative_mul, derivative_X, one_mul, ih1, ih0,
      lucasPoly_succ, add_comm (fibonacciPoly R n), ← mul_assoc,
      ← (Nat.cast_commute (n + 1) (X : R[X])).eq, mul_assoc]
    calc
      fibonacciPoly R (n + 2) + fibonacciPoly R n +
          ((n + 1 : ℕ) : R[X]) * (X * fibonacciPoly R (n + 1)) +
          (n : R[X]) * fibonacciPoly R n
        = fibonacciPoly R (n + 2) +
            (((n + 1 : ℕ) : R[X]) * (X * fibonacciPoly R (n + 1)) +
              (fibonacciPoly R n + (n : R[X]) * fibonacciPoly R n)) := by ac_rfl
      _ = fibonacciPoly R (n + 2) +
            ((n + 1 : ℕ) : R[X]) * (X * fibonacciPoly R (n + 1) + fibonacciPoly R n) := by
            have hfn : fibonacciPoly R n + (n : R[X]) * fibonacciPoly R n =
                ((n + 1 : ℕ) : R[X]) * fibonacciPoly R n := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
            rw [hfn, ← mul_add]
      _ = (n + 2 : ℕ) * fibonacciPoly R (n + 2) := by
            rw [← fibonacciPoly_add_two, add_comm, ← add_one_mul ((n + 1 : ℕ) : R[X])]
            rw [← Nat.cast_succ (n + 1)]

end Semiring

section CommRing

variable (R : Type*) [CommRing R]

private lemma fibonacciPoly_cassini (m : ℕ) :
    fibonacciPoly R (m + 1) ^ 2 - X * fibonacciPoly R (m + 1) * fibonacciPoly R m -
        fibonacciPoly R m ^ 2 = (-1) ^ m := by
  induction m with
  | zero =>
    rw [fibonacciPoly_one, fibonacciPoly_zero]
    ring
  | succ m ih =>
    rw [fibonacciPoly_add_two, pow_succ]
    linear_combination -ih

/-- Norm identity `L_n(X)^2 - (X^2 + 4) * F_n(X)^2 = 4 * (-1)^n` over any commutative ring `R`. -/
theorem lucasPoly_sq_sub_mul_fibonacciPoly_sq (n : ℕ) :
    lucasPoly R n ^ 2 - (X ^ 2 + 4) * fibonacciPoly R n ^ 2 = 4 * (-1) ^ n := by
  cases n with
  | zero =>
    rw [lucasPoly_zero, fibonacciPoly_zero]
    ring
  | succ m =>
    rw [lucasPoly_succ, add_comm (fibonacciPoly R m), fibonacciPoly_add_two, pow_succ]
    linear_combination -4 * fibonacciPoly_cassini R m

/-- Derivative identity `(X^2 + 4) * F_n'(X) = n * L_n(X) - X * F_n(X)` over any commutative ring
`R`. -/
theorem X_sq_add_four_mul_derivative_fibonacciPoly (n : ℕ) :
    (X ^ 2 + 4) * (fibonacciPoly R n).derivative =
      (n : R[X]) * lucasPoly R n - X * fibonacciPoly R n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [fibonacciPoly_zero, derivative_zero, Nat.cast_zero]
    ring
  | one =>
    rw [fibonacciPoly_one, derivative_one, lucasPoly_one, Nat.cast_one]
    ring
  | more n ih0 ih1 =>
    have hF : (fibonacciPoly R (n + 2)).derivative =
        fibonacciPoly R (n + 1) + X * (fibonacciPoly R (n + 1)).derivative +
          (fibonacciPoly R n).derivative := by
      rw [fibonacciPoly_add_two, derivative_add, derivative_mul, derivative_X, one_mul]
    have hL1 : lucasPoly R (n + 1) = X * fibonacciPoly R (n + 1) + 2 * fibonacciPoly R n := by
      rw [lucasPoly_succ, add_comm (fibonacciPoly R n), fibonacciPoly_add_two]
      ring
    have hL2 : lucasPoly R (n + 2) = X * lucasPoly R (n + 1) + lucasPoly R n :=
      lucasPoly_add_two R n
    have h2F := two_mul_fibonacciPoly_succ_eq R n
    rw [hF, fibonacciPoly_add_two]
    push_cast at ih1 ⊢
    linear_combination (X : R[X]) * ih1 + ih0 - (X : R[X]) * hL1 + 2 * h2F -
      ((n : R[X]) + 2) * hL2

end CommRing

/-- Real evaluation formula for the derivative of `F_n(X)`:
`F_n'(x) = (n * L_n(x) - x * F_n(x)) / (x ^ 2 + 4)` for all `x ∈ ℝ`. -/
theorem eval_derivative_fibonacciPoly_real (n : ℕ) (x : ℝ) :
    (fibonacciPoly ℝ n).derivative.eval x =
      (n * (lucasPoly ℝ n).eval x - x * (fibonacciPoly ℝ n).eval x) / (x ^ 2 + 4) := by
  have h := congr_arg (eval x) (X_sq_add_four_mul_derivative_fibonacciPoly ℝ n)
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_ofNat, eval_sub, eval_natCast] at h
  rw [eq_div_iff (by positivity)]
  linarith

/-! ### Chebyshev bridges and special evaluations at `3` -/

/-- Bridge between Lucas polynomials and Chebyshev polynomials of the first kind over `ℂ`:
`L_n(2z) = 2 * (-i)^n * T_n(i * z)`. -/
theorem eval_lucasPoly_two_mul_complex (n : ℕ) (z : ℂ) :
    (lucasPoly ℂ n).eval (2 * z) =
      2 * (-Complex.I) ^ n * (Chebyshev.T ℂ n).eval (Complex.I * z) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [lucasPoly_one, eval_X, pow_one, Nat.cast_one, Chebyshev.T_one]
    linear_combination 2 * z * Complex.I_sq
  | more n ih0 ih1 =>
    rw [lucasPoly_add_two, eval_add, eval_mul, eval_X, ih1, ih0]
    push_cast
    rw [Chebyshev.T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, pow_succ]
    linear_combination
      (4 * z * (-Complex.I) ^ (n + 1) * (Chebyshev.T ℂ (n + 1)).eval (Complex.I * z) +
        2 * (-Complex.I) ^ n * (Chebyshev.T ℂ n).eval (Complex.I * z)) * Complex.I_sq

/-- Bridge between Pell–Lucas polynomials and Chebyshev polynomials of the first kind over `ℂ`:
`Q_n(z) = 2 * (-i)^n * T_n(i * z)`. -/
theorem eval_pellLucasPoly_complex (n : ℕ) (z : ℂ) :
    (pellLucasPoly ℂ n).eval z =
      2 * (-Complex.I) ^ n * (Chebyshev.T ℂ n).eval (Complex.I * z) := by
  rw [eval_pellLucasPoly, eval_lucasPoly_two_mul_complex]

/-- Representation of the `n`-th Pell–Lucas number via the Chebyshev polynomial `T_n` at `i`:
`Q_n = 2 * (-i)^n * T_n(i)`. -/
theorem pellLucas_complex_eq_chebyshev_T_I (n : ℕ) :
    (Nat.pellLucas n : ℂ) = 2 * (-Complex.I) ^ n * (Chebyshev.T ℂ n).eval Complex.I := by
  simpa using eval_pellLucasPoly_complex n 1

private lemma eval_fibonacciPoly_succ_two_mul_complex (m : ℕ) (z : ℂ) :
    (fibonacciPoly ℂ (m + 1)).eval (2 * z) =
      (-Complex.I) ^ m * (Chebyshev.U ℂ m).eval (Complex.I * z) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, fibonacciPoly_two, eval_X, pow_one, Nat.cast_one,
      Chebyshev.U_one, eval_mul, eval_ofNat, eval_X]
    linear_combination 2 * z * Complex.I_sq
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, fibonacciPoly_add_two, eval_add, eval_mul, eval_X,
      ih1, ih0]
    push_cast
    rw [Chebyshev.U_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, pow_succ]
    linear_combination
      (2 * z * (-Complex.I) ^ (m + 1) * (Chebyshev.U ℂ (m + 1)).eval (Complex.I * z) +
        (-Complex.I) ^ m * (Chebyshev.U ℂ m).eval (Complex.I * z)) * Complex.I_sq

/-- Bridge between Fibonacci polynomials (`1 ≤ n`) and Chebyshev polynomials of the second kind
over `ℂ`: `F_n(2z) = (-i)^(n - 1) * U_{n - 1}(i * z)`. -/
theorem eval_fibonacciPoly_two_mul_complex {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (fibonacciPoly ℂ n).eval (2 * z) =
      (-Complex.I) ^ (n - 1) * (Chebyshev.U ℂ ((n : ℤ) - 1)).eval (Complex.I * z) := by
  cases n with
  | zero => omega
  | succ m =>
    simpa using eval_fibonacciPoly_succ_two_mul_complex m z

/-- Bridge between Pell polynomials (`1 ≤ n`) and Chebyshev polynomials of the second kind over
`ℂ`: `P_n(z) = (-i)^(n - 1) * U_{n - 1}(i * z)`. -/
theorem eval_pellPoly_complex {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (pellPoly ℂ n).eval z =
      (-Complex.I) ^ (n - 1) * (Chebyshev.U ℂ ((n : ℤ) - 1)).eval (Complex.I * z) := by
  rw [eval_pellPoly, eval_fibonacciPoly_two_mul_complex hn]

/-- Representation of the `n`-th Pell number (`1 ≤ n`) via the Chebyshev polynomial `U_{n - 1}` at
`i`: `P_n = (-i)^(n - 1) * U_{n - 1}(i)`. -/
theorem pell_complex_eq_chebyshev_U_I {n : ℕ} (hn : 1 ≤ n) :
    (Nat.pell n : ℂ) = (-Complex.I) ^ (n - 1) * (Chebyshev.U ℂ ((n : ℤ) - 1)).eval Complex.I := by
  simpa using eval_pellPoly_complex hn 1

section EvalThree

variable (R : Type*) [CommRing R]

/-- Over any commutative ring `R`, `2 * T_n(3)` equals the even-indexed Pell–Lucas number
`Nat.pellLucas (2 * n)` cast into `R`. -/
theorem two_mul_chebyshev_T_eval_three (n : ℕ) :
    2 * (Chebyshev.T R n).eval 3 = (Nat.pellLucas (2 * n) : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.cast_one, Chebyshev.T_one, eval_X, mul_one, Nat.pellLucas_two]
    norm_num
  | more n ih0 ih1 =>
    have hrec : (Nat.pellLucas (2 * n + 4) : R) + (Nat.pellLucas (2 * n) : R) =
        6 * (Nat.pellLucas (2 * n + 2) : R) := by
      have hnat := congr_arg (Nat.cast (R := R)) (Nat.pellLucas_add_four_add (2 * n))
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hnat
    push_cast
    rw [Chebyshev.T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    push_cast at ih1
    rw [show 2 * (n + 2) = 2 * n + 4 by omega]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega] at ih1
    linear_combination 6 * ih1 - ih0 - hrec

/-- Over any commutative ring `R`, `2 * U_{n - 1}(3)` equals the even-indexed Pell number
`Nat.pell (2 * n)` cast into `R`. -/
theorem two_mul_chebyshev_U_eval_three (n : ℕ) :
    2 * (Chebyshev.U R ((n : ℤ) - 1)).eval 3 = (Nat.pell (2 * n) : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.cast_one, sub_self, Chebyshev.U_zero, eval_one, mul_one, mul_one, Nat.pell_two]
    norm_num
  | more n ih0 ih1 =>
    have hrec : (Nat.pell (2 * n + 4) : R) + (Nat.pell (2 * n) : R) =
        6 * (Nat.pell (2 * n + 2) : R) := by
      have hnat := congr_arg (Nat.cast (R := R)) (Nat.pell_add_four_add (2 * n))
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hnat
    have hU := congr_arg (eval (3 : R)) (Chebyshev.U_add_two R ((n : ℤ) - 1))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hU
    rw [show ((n : ℤ) - 1) + 2 = ((n + 2 : ℕ) : ℤ) - 1 by push_cast; ring,
      show ((n : ℤ) - 1) + 1 = ((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at hU
    rw [show 2 * (n + 2) = 2 * n + 4 by omega]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega] at ih1
    linear_combination 2 * hU + 6 * ih1 - ih0 - hrec

end EvalThree

/-- Real evaluation `T_n(3) = Nat.pellLucas (2 * n) / 2`. -/
theorem chebyshev_T_eval_three_real (n : ℕ) :
    (Chebyshev.T ℝ n).eval 3 = (Nat.pellLucas (2 * n) : ℝ) / 2 := by
  have h := two_mul_chebyshev_T_eval_three ℝ n
  linarith

/-- Real evaluation `U_{n - 1}(3) = Nat.pell (2 * n) / 2`. -/
theorem chebyshev_U_eval_three_real (n : ℕ) :
    (Chebyshev.U ℝ ((n : ℤ) - 1)).eval 3 = (Nat.pell (2 * n) : ℝ) / 2 := by
  have h := two_mul_chebyshev_U_eval_three ℝ n
  linarith

/-! ### Parity, complex trigonometric roots, and quadratic factorizations -/

/-- Parity of Fibonacci polynomials over a commutative ring `R`:
`F_n(-x) = (-1)^(n + 1) * F_n(x)`. -/
theorem eval_neg_fibonacciPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (fibonacciPoly R n).eval (-x) = (-1) ^ (n + 1) * (fibonacciPoly R n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [fibonacciPoly_add_two, eval_add, eval_mul, eval_X, ih1, ih0]
    simp only [eval_add, eval_mul, eval_X, pow_succ]
    ring

/-- Parity of Lucas polynomials over a commutative ring `R`:
`L_n(-x) = (-1)^n * L_n(x)`. -/
theorem eval_neg_lucasPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (lucasPoly R n).eval (-x) = (-1) ^ n * (lucasPoly R n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasPoly_add_two, eval_add, eval_mul, eval_X, ih1, ih0]
    simp only [eval_add, eval_mul, eval_X, pow_succ]
    ring

private lemma eval_U_complex_neg_sin_eq_zero {n : ℕ} {θ : ℝ} (hn : 1 ≤ n)
    (hsin_pi : Real.sin ((n : ℝ) * (Real.pi / 2 - θ)) = 0)
    (hpos : 0 < Real.pi / 2 - θ) (hlt : Real.pi / 2 - θ < Real.pi) :
    (Chebyshev.U ℂ ((n : ℤ) - 1)).eval (-(Real.sin θ : ℂ)) = 0 := by
  cases n with
  | zero => omega
  | succ d =>
    have hα_sin : Real.sin (Real.pi / 2 - θ) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    have hU := Chebyshev.U_real_cos (Real.pi / 2 - θ) d
    rw [Real.cos_pi_div_two_sub, show ((d : ℤ) : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
      hsin_pi] at hU
    have hd0 : (Chebyshev.U ℝ d).eval (Real.sin θ) = 0 :=
      (mul_eq_zero.mp hU).resolve_right hα_sin
    have hneg : (Chebyshev.U ℝ d).eval (-Real.sin θ) = 0 := by
      rw [Chebyshev.U_eval_neg, hd0, mul_zero]
    have hc := (Chebyshev.complex_ofReal_eval_U (-Real.sin θ) d).symm
    simpa [hneg] using hc

private lemma eval_T_complex_neg_sin_eq_zero {n : ℕ} {θ : ℝ}
    (hcos : Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) = 0) :
    (Chebyshev.T ℂ n).eval (-(Real.sin θ : ℂ)) = 0 := by
  have hT := Chebyshev.T_real_cos (Real.pi / 2 - θ) n
  rw [Real.cos_pi_div_two_sub, Int.cast_natCast, hcos] at hT
  have hneg : (Chebyshev.T ℝ n).eval (-Real.sin θ) = 0 := by
    rw [Chebyshev.T_eval_neg, hT, mul_zero]
  have hc := (Chebyshev.complex_ofReal_eval_T (-Real.sin θ) n).symm
  simpa [hneg] using hc

private lemma I_mul_I_mul_ofReal (s : ℝ) :
    Complex.I * (Complex.I * (s : ℂ)) = -(s : ℂ) := by
  linear_combination (s : ℂ) * Complex.I_sq

/-- For `1 ≤ m` and `k < m`, `2 * i * sin (k * π / (2 * m))` is a complex root of
`fibonacciPoly ℂ (2 * m)`. -/
theorem eval_fibonacciPoly_two_mul_sin_eq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    (fibonacciPoly ℂ (2 * m)).eval (2 * Complex.I * Real.sin (k * Real.pi / (2 * m))) = 0 := by
  have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  rw [show (2 : ℂ) * Complex.I * Real.sin (k * Real.pi / (2 * m)) =
      2 * (Complex.I * Real.sin (k * Real.pi / (2 * m))) by ring,
    eval_fibonacciPoly_two_mul_complex (by omega), I_mul_I_mul_ofReal]
  have hsub : Real.pi / 2 - k * Real.pi / (2 * m) = ((m - k : ℕ) : ℝ) * Real.pi / (2 * m) := by
    rw [Nat.cast_sub hk.le]
    field_simp
  have hU0 : (Chebyshev.U ℂ (((2 * m : ℕ) : ℤ) - 1)).eval
      (-(Real.sin (k * Real.pi / (2 * m)) : ℂ)) = 0 := by
    refine eval_U_complex_neg_sin_eq_zero (by omega) ?_ ?_ ?_
    · rw [hsub]
      have hmul : ((2 * m : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) * Real.pi / (2 * m)) =
          ((m - k : ℕ) : ℝ) * Real.pi := by
        push_cast
        field_simp
      rw [hmul, Real.sin_nat_mul_pi]
    · rw [hsub]
      have hmk : 0 < ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
      positivity
    · rw [hsub, div_lt_iff₀ (by positivity)]
      have hmk : ((m - k : ℕ) : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : m - k < 2 * m)
      nlinarith [Real.pi_pos]
  rw [hU0, mul_zero]

/-- For `1 ≤ m` and `k < m`, `-(2 * i * sin (k * π / (2 * m)))` is a complex root of
`fibonacciPoly ℂ (2 * m)`. -/
theorem eval_fibonacciPoly_two_mul_neg_sin_eq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    (fibonacciPoly ℂ (2 * m)).eval (-(2 * Complex.I * Real.sin (k * Real.pi / (2 * m)))) = 0 := by
  rw [eval_neg_fibonacciPoly, eval_fibonacciPoly_two_mul_sin_eq_zero hm hk, mul_zero]

/-- For `k < m`, `2 * i * sin ((k + 1 / 2) * π / (2 * m + 1))` is a complex root of
`fibonacciPoly ℂ (2 * m + 1)`. -/
theorem eval_fibonacciPoly_two_mul_add_one_sin_eq_zero {m k : ℕ} (hk : k < m) :
    (fibonacciPoly ℂ (2 * m + 1)).eval
      (2 * Complex.I * Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m + 1))) = 0 := by
  have hm_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [show (2 : ℂ) * Complex.I * Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) =
      2 * (Complex.I * Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m + 1))) by ring,
    eval_fibonacciPoly_two_mul_complex (by omega), I_mul_I_mul_ofReal]
  have hsub : Real.pi / 2 - (k + 1 / 2 : ℝ) * Real.pi / (2 * m + 1) =
      ((m - k : ℕ) : ℝ) * Real.pi / (2 * m + 1) := by
    rw [Nat.cast_sub hk.le]
    field_simp
    ring
  have hU0 : (Chebyshev.U ℂ (((2 * m + 1 : ℕ) : ℤ) - 1)).eval
      (-(Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) : ℂ)) = 0 := by
    refine eval_U_complex_neg_sin_eq_zero (by omega) ?_ ?_ ?_
    · rw [hsub]
      have hmul : ((2 * m + 1 : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) * Real.pi / (2 * m + 1)) =
          ((m - k : ℕ) : ℝ) * Real.pi := by
        push_cast
        field_simp
      rw [hmul, Real.sin_nat_mul_pi]
    · rw [hsub]
      have hmk : 0 < ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
      positivity
    · rw [hsub, div_lt_iff₀ (by positivity)]
      have hmk : ((m - k : ℕ) : ℝ) < 2 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : m - k < 2 * m + 1)
      nlinarith [Real.pi_pos]
  rw [hU0, mul_zero]

/-- For `k < m`, `-(2 * i * sin ((k + 1 / 2) * π / (2 * m + 1)))` is a complex root of
`fibonacciPoly ℂ (2 * m + 1)`. -/
theorem eval_fibonacciPoly_two_mul_add_one_neg_sin_eq_zero {m k : ℕ} (hk : k < m) :
    (fibonacciPoly ℂ (2 * m + 1)).eval
      (-(2 * Complex.I * Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)))) = 0 := by
  rw [eval_neg_fibonacciPoly, eval_fibonacciPoly_two_mul_add_one_sin_eq_zero hk, mul_zero]

/-- For `1 ≤ m` and `k < m`, `2 * i * sin ((k + 1 / 2) * π / (2 * m))` is a complex root of
`lucasPoly ℂ (2 * m)`. -/
theorem eval_lucasPoly_two_mul_sin_eq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    (lucasPoly ℂ (2 * m)).eval
      (2 * Complex.I * Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m))) = 0 := by
  have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  rw [show (2 : ℂ) * Complex.I * Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m)) =
      2 * (Complex.I * Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m))) by ring,
    eval_lucasPoly_two_mul_complex, I_mul_I_mul_ofReal]
  have hT0 : (Chebyshev.T ℂ ((2 * m : ℕ) : ℤ)).eval
      (-(Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m)) : ℂ)) = 0 := by
    refine eval_T_complex_neg_sin_eq_zero ?_
    have hmul : (2 * (m : ℝ)) *
        (Real.pi / 2 - (k + 1 / 2 : ℝ) * Real.pi / (2 * m)) =
        (2 * ((m - 1 - k : ℕ) : ℤ) + 1) * Real.pi / 2 := by
      rw [Int.natCast_sub (Nat.le_sub_one_of_lt hk), Int.natCast_sub hm]
      push_cast
      field_simp
      ring
    rw [Nat.cast_mul, Nat.cast_ofNat, hmul, Real.cos_eq_zero_iff]
    exact ⟨((m - 1 - k : ℕ) : ℤ), rfl⟩
  rw [hT0, mul_zero]

/-- For `1 ≤ m` and `k < m`, `-(2 * i * sin ((k + 1 / 2) * π / (2 * m)))` is a complex root of
`lucasPoly ℂ (2 * m)`. -/
theorem eval_lucasPoly_two_mul_neg_sin_eq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    (lucasPoly ℂ (2 * m)).eval
      (-(2 * Complex.I * Real.sin ((k + 1 / 2 : ℝ) * Real.pi / (2 * m)))) = 0 := by
  rw [eval_neg_lucasPoly, eval_lucasPoly_two_mul_sin_eq_zero hm hk, mul_zero]

/-- For `k ≤ m`, `2 * i * sin (k * π / (2 * m + 1))` is a complex root of
`lucasPoly ℂ (2 * m + 1)`. -/
theorem eval_lucasPoly_two_mul_add_one_sin_eq_zero {m k : ℕ} (hk : k ≤ m) :
    (lucasPoly ℂ (2 * m + 1)).eval
      (2 * Complex.I * Real.sin (k * Real.pi / (2 * m + 1))) = 0 := by
  have hm_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [show (2 : ℂ) * Complex.I * Real.sin (k * Real.pi / (2 * m + 1)) =
      2 * (Complex.I * Real.sin (k * Real.pi / (2 * m + 1))) by ring,
    eval_lucasPoly_two_mul_complex, I_mul_I_mul_ofReal]
  have hT0 : (Chebyshev.T ℂ ((2 * m + 1 : ℕ) : ℤ)).eval
      (-(Real.sin (k * Real.pi / (2 * m + 1)) : ℂ)) = 0 := by
    refine eval_T_complex_neg_sin_eq_zero ?_
    have hmul : (2 * (m : ℝ) + 1) *
        (Real.pi / 2 - k * Real.pi / (2 * m + 1)) =
        (2 * ((m - k : ℕ) : ℤ) + 1) * Real.pi / 2 := by
      rw [Int.natCast_sub hk]
      push_cast
      field_simp
      ring
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hmul, Real.cos_eq_zero_iff]
    exact ⟨((m - k : ℕ) : ℤ), rfl⟩
  rw [hT0, mul_zero]

/-- For `k ≤ m`, `-(2 * i * sin (k * π / (2 * m + 1)))` is a complex root of
`lucasPoly ℂ (2 * m + 1)`. -/
theorem eval_lucasPoly_two_mul_add_one_neg_sin_eq_zero {m k : ℕ} (hk : k ≤ m) :
    (lucasPoly ℂ (2 * m + 1)).eval
      (-(2 * Complex.I * Real.sin (k * Real.pi / (2 * m + 1)))) = 0 := by
  rw [eval_neg_lucasPoly, eval_lucasPoly_two_mul_add_one_sin_eq_zero hk, mul_zero]

private lemma linear_pair_eq_quad_map_complex (r : ℝ) :
    (X - C (2 * Complex.I * (r : ℂ))) * (X - C (-(2 * Complex.I * (r : ℂ)))) =
      (X ^ 2 + C (4 * r ^ 2)).map (algebraMap ℝ ℂ) := by
  simp only [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, Complex.coe_algebraMap]
  have hC : C (-(2 * Complex.I * (r : ℂ))) = -C (2 * Complex.I * (r : ℂ)) := map_neg C _
  have hsq : C (2 * Complex.I * (r : ℂ)) * C (2 * Complex.I * (r : ℂ)) =
      -C (((4 * r ^ 2 : ℝ) : ℂ)) := by
    rw [← map_mul, ← map_neg]
    congr 1
    push_cast
    linear_combination (4 * (r : ℂ) ^ 2) * Complex.I_sq
  calc
    (X - C (2 * Complex.I * (r : ℂ))) * (X - C (-(2 * Complex.I * (r : ℂ))))
      = X ^ 2 - C (2 * Complex.I * (r : ℂ)) * C (2 * Complex.I * (r : ℂ)) := by
          rw [hC]
          ring
    _ = X ^ 2 + C (((4 * r ^ 2 : ℝ) : ℂ)) := by rw [hsq, sub_neg_eq_add]

private lemma nodup_imag_roots (S : Finset ℕ) (r : ℕ → ℝ)
    (hr_pos : ∀ j ∈ S, 0 < r j) (hr_inj : Set.InjOn r ↑S) :
    (S.val.map (fun j ↦ (2 * Complex.I * (r j : ℂ))) +
        S.val.map (fun j ↦ -(2 * Complex.I * (r j : ℂ)))).Nodup := by
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [Multiset.nodup_add]
  refine ⟨S.nodup_map_iff_injOn.mpr fun j hj k hk hjk ↦ ?_,
    S.nodup_map_iff_injOn.mpr fun j hj k hk hjk ↦ ?_, ?_⟩
  · exact hr_inj hj hk (Complex.ofReal_injective (mul_left_cancel₀ h2I hjk))
  · exact hr_inj hj hk (Complex.ofReal_injective (mul_left_cancel₀ h2I (neg_inj.mp hjk)))
  · rw [Multiset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hz1
    obtain ⟨k, hk, hzk⟩ := Multiset.mem_map.mp hz2
    have hjk : (r j : ℂ) = -((r k : ℂ)) := by
      apply mul_left_cancel₀ h2I
      linear_combination -hzk
    have hreal : r j = -r k := Complex.ofReal_injective (by simpa using hjk)
    linarith [hr_pos j hj, hr_pos k hk]

private lemma prod_imag_roots_eq_map (S : Finset ℕ) (r : ℕ → ℝ) :
    ((S.val.map (fun j ↦ (2 * Complex.I * (r j : ℂ))) +
        S.val.map (fun j ↦ -(2 * Complex.I * (r j : ℂ)))).map fun a ↦ X - C a).prod =
      (∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2))).map (algebraMap ℝ ℂ) := by
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
  change (∏ j ∈ S, (X - C (2 * Complex.I * (r j : ℂ)))) *
      (∏ j ∈ S, (X - C (-(2 * Complex.I * (r j : ℂ))))) = _
  rw [← Finset.prod_mul_distrib, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ linear_pair_eq_quad_map_complex (r j)

private lemma monic_even_eq_prod_quad {P : ℝ[X]} (hP : P.Monic) (S : Finset ℕ) (r : ℕ → ℝ)
    (hdeg : P.natDegree = 2 * S.card) (hr_pos : ∀ j ∈ S, 0 < r j) (hr_inj : Set.InjOn r ↑S)
    (hroot : ∀ j ∈ S, (P.map (algebraMap ℝ ℂ)).eval (2 * Complex.I * (r j : ℂ)) = 0)
    (hroot_neg : ∀ j ∈ S, (P.map (algebraMap ℝ ℂ)).eval (-(2 * Complex.I * (r j : ℂ))) = 0) :
    P = ∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2)) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  set p : ℂ[X] := P.map (algebraMap ℝ ℂ)
  set s : Multiset ℂ := S.val.map (fun j ↦ (2 * Complex.I * (r j : ℂ))) +
      S.val.map (fun j ↦ -(2 * Complex.I * (r j : ℂ)))
  have hp_monic : p.Monic := hP.map _
  have hp_deg : p.natDegree = 2 * S.card := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
  have hs_nodup : s.Nodup := nodup_imag_roots S r hr_pos hr_inj
  have hs_le : s ≤ p.roots := by
    rw [Multiset.le_iff_subset hs_nodup]
    intro z hz
    rw [mem_roots hp_monic.ne_zero, IsRoot]
    rcases Multiset.mem_add.mp hz with hz1 | hz2
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hz1
      exact hroot j hj
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hz2
      exact hroot_neg j hj
  have hdvd : (s.map fun a ↦ X - C a).prod ∣ p :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hp_monic.ne_zero s).mpr hs_le
  have hs_card : s.card = 2 * S.card := by
    simp only [s, Multiset.card_add, Multiset.card_map, Finset.card_def, two_mul]
  have hprod_eq : (s.map fun a ↦ X - C a).prod = p := by
    have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (monic_multisetProd_X_sub_C s) hdvd
      (by rw [natDegree_multiset_prod_X_sub_C_eq_card, hs_card, hp_deg])
    rw [hp_monic.leadingCoeff, C_1, one_mul] at h
    exact h.symm
  rw [← prod_imag_roots_eq_map S r, hprod_eq]

private lemma monic_odd_eq_X_mul_prod_quad {P : ℝ[X]} (hP : P.Monic) (S : Finset ℕ) (r : ℕ → ℝ)
    (hdeg : P.natDegree = 2 * S.card + 1) (hr_pos : ∀ j ∈ S, 0 < r j) (hr_inj : Set.InjOn r ↑S)
    (hroot0 : (P.map (algebraMap ℝ ℂ)).eval 0 = 0)
    (hroot : ∀ j ∈ S, (P.map (algebraMap ℝ ℂ)).eval (2 * Complex.I * (r j : ℂ)) = 0)
    (hroot_neg : ∀ j ∈ S, (P.map (algebraMap ℝ ℂ)).eval (-(2 * Complex.I * (r j : ℂ))) = 0) :
    P = X * ∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2)) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  set p : ℂ[X] := P.map (algebraMap ℝ ℂ)
  set s : Multiset ℂ := S.val.map (fun j ↦ (2 * Complex.I * (r j : ℂ))) +
      S.val.map (fun j ↦ -(2 * Complex.I * (r j : ℂ)))
  set s0 : Multiset ℂ := 0 ::ₘ s
  have hp_monic : p.Monic := hP.map _
  have hp_deg : p.natDegree = 2 * S.card + 1 := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h0_not_mem : (0 : ℂ) ∉ s := by
    intro hmem
    rcases Multiset.mem_add.mp hmem with h1 | h2
    · obtain ⟨j, hj, hj0⟩ := Multiset.mem_map.mp h1
      have : (r j : ℂ) = 0 := (mul_eq_zero.mp hj0).resolve_left h2I
      linarith [hr_pos j hj, Complex.ofReal_eq_zero.mp this]
    · obtain ⟨j, hj, hj0⟩ := Multiset.mem_map.mp h2
      have : (r j : ℂ) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hj0)).resolve_left h2I
      linarith [hr_pos j hj, Complex.ofReal_eq_zero.mp this]
  have hs0_nodup : s0.Nodup :=
    Multiset.nodup_cons.mpr ⟨h0_not_mem, nodup_imag_roots S r hr_pos hr_inj⟩
  have hs0_le : s0 ≤ p.roots := by
    rw [Multiset.le_iff_subset hs0_nodup]
    intro z hz
    rw [mem_roots hp_monic.ne_zero, IsRoot]
    rcases Multiset.mem_cons.mp hz with rfl | hzs
    · exact hroot0
    · rcases Multiset.mem_add.mp hzs with hz1 | hz2
      · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hz1
        exact hroot j hj
      · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hz2
        exact hroot_neg j hj
  have hdvd : (s0.map fun a ↦ X - C a).prod ∣ p :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hp_monic.ne_zero s0).mpr hs0_le
  have hs0_card : s0.card = 2 * S.card + 1 := by
    simp only [s0, s, Multiset.card_cons, Multiset.card_add, Multiset.card_map, Finset.card_def,
      two_mul]
  have hprod_eq : (s0.map fun a ↦ X - C a).prod = p := by
    have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (monic_multisetProd_X_sub_C s0) hdvd
      (by rw [natDegree_multiset_prod_X_sub_C_eq_card, hs0_card, hp_deg])
    rw [hp_monic.leadingCoeff, C_1, one_mul] at h
    exact h.symm
  have hs0_prod : (s0.map fun a ↦ X - C a).prod =
      X * (s.map fun a ↦ X - C a).prod := by
    simp [s0]
  rw [Polynomial.map_mul, map_X, ← prod_imag_roots_eq_map S r, ← hs0_prod, hprod_eq]

private lemma injOn_sin_of_Ioo_pi_div_two {S : Finset ℕ} {θ : ℕ → ℝ}
    (hθ_pos : ∀ j ∈ S, 0 < θ j) (hθ_lt : ∀ j ∈ S, θ j < Real.pi / 2)
    (hθ_inj : Set.InjOn θ ↑S) :
    Set.InjOn (fun j ↦ Real.sin (θ j)) ↑S := by
  refine Real.injOn_sin.comp hθ_inj fun j hj ↦ Set.mem_Icc.mpr ⟨?_, (hθ_lt j hj).le⟩
  linarith [hθ_pos j hj, Real.pi_pos]

/-- Monic quadratic product factorization of `fibonacciPoly ℝ (2 * m)` (`1 ≤ m`) in `ℝ[X]`. -/
theorem fibonacciPoly_two_mul_eq_prod {m : ℕ} (hm : 1 ≤ m) :
    fibonacciPoly ℝ (2 * m) =
      X * ∏ j ∈ Finset.Ico 1 m, (X ^ 2 + C (4 * Real.sin (j * Real.pi / (2 * m)) ^ 2)) := by
  have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  have hθ_pos : ∀ j ∈ Finset.Ico 1 m, 0 < (j : ℝ) * Real.pi / (2 * m) := by
    intro j hj
    have hj1 : 0 < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    positivity
  have hθ_lt : ∀ j ∈ Finset.Ico 1 m, (j : ℝ) * Real.pi / (2 * m) < Real.pi / 2 := by
    intro j hj
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hjm : (j : ℝ) < m := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    nlinarith [Real.pi_pos]
  refine monic_odd_eq_X_mul_prod_quad
    (by rw [show 2 * m = (2 * m - 1) + 1 by omega]; exact monic_fibonacciPoly ℝ _)
    (Finset.Ico 1 m) (fun j ↦ Real.sin (j * Real.pi / (2 * m))) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [show 2 * m = (2 * m - 1) + 1 by omega, natDegree_fibonacciPoly, Nat.card_Ico]
    omega
  · exact fun j hj ↦ Real.sin_pos_of_pos_of_lt_pi (hθ_pos j hj)
      (by linarith [hθ_lt j hj, Real.pi_pos])
  · refine injOn_sin_of_Ioo_pi_div_two hθ_pos hθ_lt fun j _ k _ hjk ↦ ?_
    field_simp [Real.pi_ne_zero] at hjk
    exact_mod_cast hjk
  · rw [map_fibonacciPoly]
    simpa using eval_fibonacciPoly_two_mul_sin_eq_zero hm (by omega : 0 < m)
  · intro j hj
    rw [map_fibonacciPoly]
    exact eval_fibonacciPoly_two_mul_sin_eq_zero hm (Finset.mem_Ico.mp hj).2
  · intro j hj
    rw [map_fibonacciPoly]
    exact eval_fibonacciPoly_two_mul_neg_sin_eq_zero hm (Finset.mem_Ico.mp hj).2

/-- Monic quadratic product factorization of `fibonacciPoly ℝ (2 * m + 1)` in `ℝ[X]`. -/
theorem fibonacciPoly_two_mul_add_one_eq_prod (m : ℕ) :
    fibonacciPoly ℝ (2 * m + 1) =
      ∏ j ∈ Finset.range m,
        (X ^ 2 + C (4 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1)) ^ 2)) := by
  have hm_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hθ_pos : ∀ j ∈ Finset.range m, 0 < (j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1) := by
    intro j _
    positivity
  have hθ_lt : ∀ j ∈ Finset.range m,
      (j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1) < Real.pi / 2 := by
    intro j hj
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    nlinarith [Real.pi_pos]
  refine monic_even_eq_prod_quad (monic_fibonacciPoly ℝ (2 * m)) (Finset.range m)
    (fun j ↦ Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m + 1))) ?_ ?_ ?_ ?_ ?_
  · rw [natDegree_fibonacciPoly, Finset.card_range]
  · exact fun j hj ↦ Real.sin_pos_of_pos_of_lt_pi (hθ_pos j hj)
      (by linarith [hθ_lt j hj, Real.pi_pos])
  · refine injOn_sin_of_Ioo_pi_div_two hθ_pos hθ_lt fun j _ k _ hjk ↦ ?_
    field_simp [Real.pi_ne_zero] at hjk
    exact_mod_cast (by linarith : (j : ℝ) = k)
  · intro j hj
    rw [map_fibonacciPoly]
    exact eval_fibonacciPoly_two_mul_add_one_sin_eq_zero (Finset.mem_range.mp hj)
  · intro j hj
    rw [map_fibonacciPoly]
    exact eval_fibonacciPoly_two_mul_add_one_neg_sin_eq_zero (Finset.mem_range.mp hj)

/-- Monic quadratic product factorization of `lucasPoly ℝ (2 * m)` (`1 ≤ m`) in `ℝ[X]`. -/
theorem lucasPoly_two_mul_eq_prod {m : ℕ} (hm : 1 ≤ m) :
    lucasPoly ℝ (2 * m) =
      ∏ j ∈ Finset.range m,
        (X ^ 2 + C (4 * Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m)) ^ 2)) := by
  have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  have hθ_pos : ∀ j ∈ Finset.range m, 0 < (j + 1 / 2 : ℝ) * Real.pi / (2 * m) := by
    intro j _
    positivity
  have hθ_lt : ∀ j ∈ Finset.range m,
      (j + 1 / 2 : ℝ) * Real.pi / (2 * m) < Real.pi / 2 := by
    intro j hj
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    nlinarith [Real.pi_pos]
  refine monic_even_eq_prod_quad (monic_lucasPoly ℝ (by omega)) (Finset.range m)
    (fun j ↦ Real.sin ((j + 1 / 2 : ℝ) * Real.pi / (2 * m))) ?_ ?_ ?_ ?_ ?_
  · rw [natDegree_lucasPoly, Finset.card_range]
  · exact fun j hj ↦ Real.sin_pos_of_pos_of_lt_pi (hθ_pos j hj)
      (by linarith [hθ_lt j hj, Real.pi_pos])
  · refine injOn_sin_of_Ioo_pi_div_two hθ_pos hθ_lt fun j _ k _ hjk ↦ ?_
    field_simp [Real.pi_ne_zero] at hjk
    exact_mod_cast (by linarith : (j : ℝ) = k)
  · intro j hj
    rw [map_lucasPoly]
    exact eval_lucasPoly_two_mul_sin_eq_zero hm (Finset.mem_range.mp hj)
  · intro j hj
    rw [map_lucasPoly]
    exact eval_lucasPoly_two_mul_neg_sin_eq_zero hm (Finset.mem_range.mp hj)

/-- Monic quadratic product factorization of `lucasPoly ℝ (2 * m + 1)` in `ℝ[X]`. -/
theorem lucasPoly_two_mul_add_one_eq_prod (m : ℕ) :
    lucasPoly ℝ (2 * m + 1) =
      X * ∏ j ∈ Finset.Ico 1 (m + 1),
        (X ^ 2 + C (4 * Real.sin (j * Real.pi / (2 * m + 1)) ^ 2)) := by
  have hm_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hθ_pos : ∀ j ∈ Finset.Ico 1 (m + 1), 0 < (j : ℝ) * Real.pi / (2 * m + 1) := by
    intro j hj
    have hj1 : 0 < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    positivity
  have hθ_lt : ∀ j ∈ Finset.Ico 1 (m + 1), (j : ℝ) * Real.pi / (2 * m + 1) < Real.pi / 2 := by
    intro j hj
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    nlinarith [Real.pi_pos]
  refine monic_odd_eq_X_mul_prod_quad (monic_lucasPoly ℝ (by omega))
    (Finset.Ico 1 (m + 1)) (fun j ↦ Real.sin (j * Real.pi / (2 * m + 1))) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [natDegree_lucasPoly, Nat.card_Ico]
    omega
  · exact fun j hj ↦ Real.sin_pos_of_pos_of_lt_pi (hθ_pos j hj)
      (by linarith [hθ_lt j hj, Real.pi_pos])
  · refine injOn_sin_of_Ioo_pi_div_two hθ_pos hθ_lt fun j _ k _ hjk ↦ ?_
    field_simp [Real.pi_ne_zero] at hjk
    exact_mod_cast hjk
  · rw [map_lucasPoly]
    simpa using eval_lucasPoly_two_mul_add_one_sin_eq_zero (Nat.zero_le m)
  · intro j hj
    rw [map_lucasPoly]
    exact eval_lucasPoly_two_mul_add_one_sin_eq_zero (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)
  · intro j hj
    rw [map_lucasPoly]
    exact eval_lucasPoly_two_mul_add_one_neg_sin_eq_zero
      (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)

/-! ### Nonvanishing on nonzero real numbers -/

private lemma eval_quad_prod_ne_zero {S : Finset ℕ} (r : ℕ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    (∏ j ∈ S, (X ^ 2 + C (4 * r j ^ 2))).eval x ≠ 0 := by
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro j _
  rw [eval_add, eval_pow, eval_X, eval_C]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  positivity

/-- For every `1 ≤ n` and every nonzero real `x ≠ 0`, `(fibonacciPoly ℝ n).eval x ≠ 0`. -/
theorem eval_fibonacciPoly_real_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    (fibonacciPoly ℝ n).eval x ≠ 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [fibonacciPoly_two_mul_eq_prod (by omega), eval_mul, eval_X]
    exact mul_ne_zero hx (eval_quad_prod_ne_zero _ hx)
  · rw [fibonacciPoly_two_mul_add_one_eq_prod]
    exact eval_quad_prod_ne_zero _ hx

/-- For every `1 ≤ n` and every nonzero real `x ≠ 0`, `(lucasPoly ℝ n).eval x ≠ 0`. -/
theorem eval_lucasPoly_real_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    (lucasPoly ℝ n).eval x ≠ 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [lucasPoly_two_mul_eq_prod (by omega)]
    exact eval_quad_prod_ne_zero _ hx
  · rw [lucasPoly_two_mul_add_one_eq_prod, eval_mul, eval_X]
    exact mul_ne_zero hx (eval_quad_prod_ne_zero _ hx)

end Polynomial
