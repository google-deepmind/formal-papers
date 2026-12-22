module

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Complex.SqrtDeriv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Leonardo Polynomials, Chebyshev Representations, and Binet Identities

This module develops the algebraic theory of the **Leonardo polynomials**
`Polynomial.leonardoPoly R n` over an arbitrary ring `R`, together with Chebyshev, trigonometric,
Binet, and hyperbolic representations for both Fibonacci and Leonardo polynomials.

The Leonardo polynomials are defined recursively by $\mathcal{L}_0(X) = 1$,
$\mathcal{L}_1(X) = 2X - 1$, and
$\mathcal{L}_{n+2}(X) = X \mathcal{L}_{n+1}(X) + \mathcal{L}_n(X) + X$,
satisfying $\mathcal{L}_n(X) = 2 F_{n+1}(X) - 1$ over any ring $R$. Over any domain of
characteristic $\ne 2$, $\mathcal{L}_{n+1}(X)$ has leading coefficient $2$ and degree $n + 1$. Over
$\mathbb{C}$ and $\mathbb{R}$, $F_{n+1}(x)$ and $\mathcal{L}_n(x)$ are expressed in terms of
Chebyshev polynomials of the second kind `Polynomial.Chebyshev.U`, trigonometric ratios at
$2 i \cos \theta$, Binet's square-root formula, and hyperbolic functions at $2 \sinh t$.

## Main declarations

* `Polynomial.leonardoPoly`: recursive definition of the Leonardo polynomials over a ring `R`,
  with `Polynomial.leonardoPoly_def`, `Polynomial.leonardoPoly_zero`,
  `Polynomial.leonardoPoly_one`, `Polynomial.leonardoPoly_add_two`, `Polynomial.leonardoPoly_two`,
  `Polynomial.leonardoPoly_three`, `Polynomial.leonardoPoly_four`, `Polynomial.leonardoPoly_five`,
  and `Polynomial.leonardoPoly_eight`.
* `Polynomial.map_leonardoPoly`, `Polynomial.leonardoPoly_eq_two_mul_fibonacciPoly_sub_one`,
  `Polynomial.eval_leonardoPoly_eq`, `Polynomial.eval_zero_leonardoPoly_even`,
  `Polynomial.eval_zero_leonardoPoly_odd`, `Polynomial.eval_one_leonardoPoly`,
  `Polynomial.leonardoPoly_eq_sum`, `Polynomial.coeff_leonardoPoly_zero_even`,
  `Polynomial.coeff_leonardoPoly_zero_odd`, `Polynomial.leonardoPoly_add_two_sub`: structural
  identities and evaluations over arbitrary rings.
* `Polynomial.leadingCoeff_leonardoPoly_succ`, `Polynomial.natDegree_leonardoPoly_succ`,
  `Polynomial.leonardoPoly_ne_zero`: leading coefficient, degree, and nonvanishing over domains
  with `NeZero (2 : R)`.
* `Polynomial.fibonacciPoly_succ_eval_eq_chebyshevU`, `Polynomial.leonardoPoly_eval_eq_chebyshevU`,
  `Polynomial.fibonacciPoly_succ_eval_two_mul_I_mul_cos`,
  `Polynomial.leonardoPoly_eval_two_mul_I_mul_cos`, `Polynomial.fibonacciPoly_eval_eq_binet`,
  `Polynomial.fibonacciPoly_two_mul_sinh_even`, `Polynomial.fibonacciPoly_two_mul_sinh_odd`,
  `Polynomial.leonardoPoly_two_mul_sinh_odd`: Chebyshev, trigonometric, Binet, and hyperbolic
  identities.

## References

* Muhammet Karagöz, Nihal Özgür, *Zeros and Their Distribution for Leonardo Polynomials*,
  arXiv:2610.14080 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### Leonardo polynomials over arbitrary rings -/

section Ring

variable (R : Type*) [Ring R]

/-- The sequence of Leonardo polynomials `L_n(X) ∈ R[X]` over a ring `R`, defined recursively by
`L_0(X) = 1`, `L_1(X) = 2 * X - 1`, and `L_{n+2}(X) = X * L_{n+1}(X) + L_n(X) + X`. -/
noncomputable def leonardoPoly : ℕ → R[X]
  | 0 => 1
  | 1 => 2 * X - 1
  | n + 2 => X * leonardoPoly (n + 1) + leonardoPoly n + X

/-- Explicit recursive unfolding equation for `Polynomial.leonardoPoly`. -/
theorem leonardoPoly_def (n : ℕ) :
    leonardoPoly R n = match n with
      | 0 => 1
      | 1 => 2 * X - 1
      | n + 2 => X * leonardoPoly R (n + 1) + leonardoPoly R n + X := by
  rcases n with _ | _ | _ <;> rfl

/-- The zeroth Leonardo polynomial is `1`. -/
@[simp, grind =]
theorem leonardoPoly_zero : leonardoPoly R 0 = 1 := rfl

/-- The first Leonardo polynomial is `2 * X - 1`. -/
@[simp, grind =]
theorem leonardoPoly_one : leonardoPoly R 1 = 2 * X - 1 := rfl

/-- Three-term affine recurrence `L_{n+2}(X) = X * L_{n+1}(X) + L_n(X) + X` for Leonardo
polynomials. -/
@[simp, grind =]
theorem leonardoPoly_add_two (n : ℕ) :
    leonardoPoly R (n + 2) = X * leonardoPoly R (n + 1) + leonardoPoly R n + X := rfl

end Ring

/-- Mapping coefficients along a ring homomorphism preserves Leonardo polynomials. -/
@[simp]
theorem map_leonardoPoly {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) :
    (leonardoPoly R n).map f = leonardoPoly S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp [ih0, ih1]

section Ring

variable (R : Type*) [Ring R]

private lemma leonardoPoly_eq_map_int (n : ℕ) :
    leonardoPoly R n = (leonardoPoly ℤ n).map (Int.castRingHom R) :=
  (map_leonardoPoly (Int.castRingHom R) n).symm

/-- The second Leonardo polynomial is `2 * X ^ 2 + 1`. -/
theorem leonardoPoly_two : leonardoPoly R 2 = 2 * X ^ 2 + 1 := by
  have h : leonardoPoly ℤ 2 = 2 * X ^ 2 + 1 := by
    rw [leonardoPoly_add_two ℤ 0, leonardoPoly_one, leonardoPoly_zero]
    ring
  rw [leonardoPoly_eq_map_int, h]
  simp

/-- The third Leonardo polynomial is `2 * X ^ 3 + 4 * X - 1`. -/
theorem leonardoPoly_three : leonardoPoly R 3 = 2 * X ^ 3 + 4 * X - 1 := by
  have h : leonardoPoly ℤ 3 = 2 * X ^ 3 + 4 * X - 1 := by
    rw [leonardoPoly_add_two ℤ 1, leonardoPoly_two, leonardoPoly_one]
    ring
  rw [leonardoPoly_eq_map_int, h]
  simp

/-- The fourth Leonardo polynomial is `2 * X ^ 4 + 6 * X ^ 2 + 1`. -/
theorem leonardoPoly_four : leonardoPoly R 4 = 2 * X ^ 4 + 6 * X ^ 2 + 1 := by
  have h : leonardoPoly ℤ 4 = 2 * X ^ 4 + 6 * X ^ 2 + 1 := by
    rw [leonardoPoly_add_two ℤ 2, leonardoPoly_three, leonardoPoly_two]
    ring
  rw [leonardoPoly_eq_map_int, h]
  simp

/-- The fifth Leonardo polynomial is `2 * X ^ 5 + 8 * X ^ 3 + 6 * X - 1`. -/
theorem leonardoPoly_five : leonardoPoly R 5 = 2 * X ^ 5 + 8 * X ^ 3 + 6 * X - 1 := by
  have h : leonardoPoly ℤ 5 = 2 * X ^ 5 + 8 * X ^ 3 + 6 * X - 1 := by
    rw [leonardoPoly_add_two ℤ 3, leonardoPoly_four, leonardoPoly_three]
    ring
  rw [leonardoPoly_eq_map_int, h]
  simp

/-- The eighth Leonardo polynomial is `2 * X ^ 8 + 14 * X ^ 6 + 30 * X ^ 4 + 20 * X ^ 2 + 1`. -/
theorem leonardoPoly_eight :
    leonardoPoly R 8 = 2 * X ^ 8 + 14 * X ^ 6 + 30 * X ^ 4 + 20 * X ^ 2 + 1 := by
  have h6 : leonardoPoly ℤ 6 = 2 * X ^ 6 + 10 * X ^ 4 + 12 * X ^ 2 + 1 := by
    rw [leonardoPoly_add_two ℤ 4, leonardoPoly_five, leonardoPoly_four]
    ring
  have h7 : leonardoPoly ℤ 7 = 2 * X ^ 7 + 12 * X ^ 5 + 20 * X ^ 3 + 8 * X - 1 := by
    rw [leonardoPoly_add_two ℤ 5, h6, leonardoPoly_five]
    ring
  have h8 : leonardoPoly ℤ 8 = 2 * X ^ 8 + 14 * X ^ 6 + 30 * X ^ 4 + 20 * X ^ 2 + 1 := by
    rw [leonardoPoly_add_two ℤ 6, h7, h6]
    ring
  rw [leonardoPoly_eq_map_int, h8]
  simp

/-- Over any ring `R`, the `n`-th Leonardo polynomial equals `2 * F_{n+1}(X) - 1`. -/
theorem leonardoPoly_eq_two_mul_fibonacciPoly_sub_one (n : ℕ) :
    leonardoPoly R n = 2 * fibonacciPoly R (n + 1) - 1 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [leonardoPoly_zero, zero_add, fibonacciPoly_one, mul_one]
    norm_num
  | one =>
    rw [leonardoPoly_one, show (1 + 1 : ℕ) = 2 from rfl, fibonacciPoly_two]
  | more n ih0 ih1 =>
    have hfib :
        fibonacciPoly R (n + 3) = X * fibonacciPoly R (n + 2) + fibonacciPoly R (n + 1) := by
      rw [show n + 3 = (n + 1) + 2 from rfl, fibonacciPoly_add_two]
    rw [leonardoPoly_add_two, ih1, ih0, hfib]
    noncomm_ring

/-- Evaluating the `n`-th Leonardo polynomial at `x : R` yields `2 * F_{n+1}(x) - 1`. -/
theorem eval_leonardoPoly_eq (n : ℕ) (x : R) :
    (leonardoPoly R n).eval x = 2 * (fibonacciPoly R (n + 1)).eval x - 1 := by
  rw [leonardoPoly_eq_two_mul_fibonacciPoly_sub_one, eval_sub, eval_one, two_mul, eval_add, two_mul]

private lemma eval_zero_leonardoPoly_add_two (k : ℕ) :
    (leonardoPoly R (k + 2)).eval 0 = (leonardoPoly R k).eval 0 := by
  rw [leonardoPoly_add_two, eval_add, eval_add, (commute_X _).eq, eval_mul_X, eval_X,
    mul_zero, zero_add, add_zero]

/-- Evaluating an even-indexed Leonardo polynomial at `0` yields `1`. -/
theorem eval_zero_leonardoPoly_even (m : ℕ) :
    (leonardoPoly R (2 * m)).eval 0 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 from rfl, eval_zero_leonardoPoly_add_two, ih]

/-- Evaluating an odd-indexed Leonardo polynomial at `0` yields `-1`. -/
theorem eval_zero_leonardoPoly_odd (m : ℕ) :
    (leonardoPoly R (2 * m + 1)).eval 0 = -1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from rfl, eval_zero_leonardoPoly_add_two, ih]

/-- Evaluating the `n`-th Leonardo polynomial at `1` yields the `n`-th Leonardo number
`2 * Nat.fib (n + 1) - 1` cast into `R`. -/
theorem eval_one_leonardoPoly (n : ℕ) :
    (leonardoPoly R n).eval 1 = 2 * (Nat.fib (n + 1) : R) - 1 := by
  rw [eval_leonardoPoly_eq, eval_one_fibonacciPoly]

/-- Explicit binomial sum expansion of the `n`-th Leonardo polynomial over any ring `R`. -/
theorem leonardoPoly_eq_sum (n : ℕ) :
    leonardoPoly R n =
      2 * (∑ j ∈ Finset.range (n / 2 + 1), C ((n - j).choose j : R) * X ^ (n - 2 * j)) - 1 := by
  rw [leonardoPoly_eq_two_mul_fibonacciPoly_sub_one, fibonacciPoly_succ_eq_sum]

/-- The constant coefficient of an even-indexed Leonardo polynomial is `1`. -/
theorem coeff_leonardoPoly_zero_even (m : ℕ) :
    (leonardoPoly R (2 * m)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_leonardoPoly_even]

/-- The constant coefficient of an odd-indexed Leonardo polynomial is `-1`. -/
theorem coeff_leonardoPoly_zero_odd (m : ℕ) :
    (leonardoPoly R (2 * m + 1)).coeff 0 = -1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_leonardoPoly_odd]

/-- Consecutive-parity difference identity `L_{n+2}(X) - L_n(X) = 2 * X * F_{n+2}(X)`. -/
theorem leonardoPoly_add_two_sub (n : ℕ) :
    leonardoPoly R (n + 2) - leonardoPoly R n = 2 * X * fibonacciPoly R (n + 2) := by
  rw [leonardoPoly_eq_two_mul_fibonacciPoly_sub_one,
    leonardoPoly_eq_two_mul_fibonacciPoly_sub_one,
    show n + 2 + 1 = (n + 1) + 2 from rfl, fibonacciPoly_add_two, mul_add, mul_assoc]
  abel

end Ring

/-! ### Degree, leading coefficient, and nonvanishing -/

section Domain

variable (R : Type*) [Ring R] [IsDomain R] [NeZero (2 : R)]

/-- Over a domain `R` with `2 ≠ 0`, the `(n + 1)`-st Leonardo polynomial has leading coefficient
`2`. -/
theorem leadingCoeff_leonardoPoly_succ (n : ℕ) :
    (leonardoPoly R (n + 1)).leadingCoeff = 2 := by
  rw [leonardoPoly_eq_two_mul_fibonacciPoly_sub_one]
  have hlt : (1 : R[X]).natDegree < (2 * fibonacciPoly R (n + 2)).natDegree := by
    rw [← C_ofNat, natDegree_mul (C_ne_zero.mpr (NeZero.ne 2))
      (fibonacciPoly_ne_zero R (by omega)), natDegree_C, zero_add, natDegree_fibonacciPoly,
      natDegree_one]
    omega
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), leadingCoeff_mul, ← C_ofNat,
    leadingCoeff_C, (monic_fibonacciPoly R (n + 1)).leadingCoeff, mul_one]

/-- Over a domain `R` with `2 ≠ 0`, the `(n + 1)`-st Leonardo polynomial has degree `n + 1`. -/
@[simp]
theorem natDegree_leonardoPoly_succ (n : ℕ) :
    (leonardoPoly R (n + 1)).natDegree = n + 1 := by
  rw [leonardoPoly_eq_two_mul_fibonacciPoly_sub_one, ← C_1, natDegree_sub_C, ← C_ofNat,
    natDegree_mul (C_ne_zero.mpr (NeZero.ne 2)) (fibonacciPoly_ne_zero R (by omega)),
    natDegree_C, zero_add, natDegree_fibonacciPoly]

/-- Over a domain `R` with `2 ≠ 0`, every Leonardo polynomial `L_n(X)` is nonzero. -/
theorem leonardoPoly_ne_zero (n : ℕ) : leonardoPoly R n ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    exact leadingCoeff_ne_zero.mp (by rw [leadingCoeff_leonardoPoly_succ]; exact NeZero.ne 2)

end Domain

/-! ### Chebyshev, trigonometric, Binet, and hyperbolic representations -/

section AnalyticIdentities

/-- Complex Chebyshev representation of the `(n + 1)`-st Fibonacci polynomial:
`F_{n+1}(x) = I ^ n * U_n(x / (2 * I))`. -/
theorem fibonacciPoly_succ_eval_eq_chebyshevU (n : ℕ) (x : ℂ) :
    (fibonacciPoly ℂ (n + 1)).eval x =
      Complex.I ^ n * (Chebyshev.U ℂ n).eval (x / (2 * Complex.I)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [one_add_one_eq_two, fibonacciPoly_two, eval_X, pow_one, Nat.cast_one,
      Chebyshev.U_one, eval_mul, eval_ofNat]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, fibonacciPoly_add_two, eval_add, eval_mul, eval_X,
      ih1, ih0, show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 from by push_cast; ring,
      Chebyshev.U_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, Nat.cast_add, Nat.cast_one]
    have h1 : Complex.I ^ (n + 1) = Complex.I ^ n * Complex.I := pow_succ Complex.I n
    have h2 : Complex.I ^ (n + 2) = -Complex.I ^ n := by
      rw [pow_succ, h1, mul_assoc, Complex.I_mul_I, mul_neg_one]
    rw [h1, h2]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp
    rw [mul_add, show Complex.I * (x * Complex.I * eval (x / (Complex.I * 2))
      (Chebyshev.U ℂ (↑n + 1))) = x * (Complex.I * Complex.I) *
      eval (x / (Complex.I * 2)) (Chebyshev.U ℂ (↑n + 1)) by ring, Complex.I_mul_I]
    ring

/-- Complex Chebyshev representation of the `n`-th Leonardo polynomial:
`L_n(x) = 2 * I ^ n * U_n(x / (2 * I)) - 1`. -/
theorem leonardoPoly_eval_eq_chebyshevU (n : ℕ) (x : ℂ) :
    (leonardoPoly ℂ n).eval x =
      2 * Complex.I ^ n * (Chebyshev.U ℂ n).eval (x / (2 * Complex.I)) - 1 := by
  rw [eval_leonardoPoly_eq, fibonacciPoly_succ_eval_eq_chebyshevU, mul_assoc]

/-- Trigonometric evaluation of `F_{n+1}` at `2 * I * cos θ` for `sin θ ≠ 0`. -/
theorem fibonacciPoly_succ_eval_two_mul_I_mul_cos (n : ℕ) {θ : ℂ} (hsin : Complex.sin θ ≠ 0) :
    (fibonacciPoly ℂ (n + 1)).eval (2 * Complex.I * Complex.cos θ) =
      Complex.I ^ n * Complex.sin ((n + 1 : ℕ) * θ) / Complex.sin θ := by
  rw [fibonacciPoly_succ_eval_eq_chebyshevU]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [mul_div_cancel_left₀ _ h2I]
  have hU : (Chebyshev.U ℂ n).eval (Complex.cos θ) =
      Complex.sin ((n + 1 : ℕ) * θ) / Complex.sin θ := by
    refine eq_div_of_mul_eq hsin ?_
    simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using Chebyshev.U_complex_cos θ n
  rw [hU, mul_div_assoc]

/-- Trigonometric evaluation of `L_n` at `2 * I * cos θ` for `sin θ ≠ 0`. -/
theorem leonardoPoly_eval_two_mul_I_mul_cos (n : ℕ) {θ : ℂ} (hsin : Complex.sin θ ≠ 0) :
    (leonardoPoly ℂ n).eval (2 * Complex.I * Complex.cos θ) =
      2 * Complex.I ^ n * Complex.sin ((n + 1 : ℕ) * θ) / Complex.sin θ - 1 := by
  rw [eval_leonardoPoly_eq, fibonacciPoly_succ_eval_two_mul_I_mul_cos n hsin, mul_div_assoc',
    mul_assoc]

/-- Binet's formula for the complex Fibonacci polynomial `F_n(x)` whenever `x ^ 2 + 4 ≠ 0`. -/
theorem fibonacciPoly_eval_eq_binet (n : ℕ) {x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    (fibonacciPoly ℂ n).eval x =
      (((x + Complex.sqrt (x ^ 2 + 4)) / 2) ^ n -
        ((x - Complex.sqrt (x ^ 2 + 4)) / 2) ^ n) / Complex.sqrt (x ^ 2 + 4) := by
  set s := Complex.sqrt (x ^ 2 + 4)
  have hs2 : s ^ 2 = x ^ 2 + 4 := by
    simp [s, Complex.sqrt]
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hs2
    exact hx hs2.symm
  set α := (x + s) / 2
  set β := (x - s) / 2
  have hα2 : α ^ 2 = x * α + 1 := by
    have hsub : α ^ 2 - (x * α + 1) = (s ^ 2 - (x ^ 2 + 4)) / 4 := by
      simp only [α]
      ring
    rw [hs2, sub_self, zero_div] at hsub
    exact sub_eq_zero.mp hsub
  have hβ2 : β ^ 2 = x * β + 1 := by
    have hsub : β ^ 2 - (x * β + 1) = (s ^ 2 - (x ^ 2 + 4)) / 4 := by
      simp only [β]
      ring
    rw [hs2, sub_self, zero_div] at hsub
    exact sub_eq_zero.mp hsub
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [fibonacciPoly_one, eval_one, pow_one]
    have hdiff : α - β = s := by
      simp only [α, β]
      ring
    rw [hdiff, div_self hs]
  | more n ih0 ih1 =>
    rw [fibonacciPoly_add_two, eval_add, eval_mul, eval_X, ih1, ih0]
    have hαn : α ^ (n + 2) = x * α ^ (n + 1) + α ^ n := by
      calc
        α ^ (n + 2) = α ^ n * α ^ 2 := by rw [pow_add]
        _ = α ^ n * (x * α + 1) := by rw [hα2]
        _ = x * α ^ (n + 1) + α ^ n := by ring
    have hβn : β ^ (n + 2) = x * β ^ (n + 1) + β ^ n := by
      calc
        β ^ (n + 2) = β ^ n * β ^ 2 := by rw [pow_add]
        _ = β ^ n * (x * β + 1) := by rw [hβ2]
        _ = x * β ^ (n + 1) + β ^ n := by ring
    rw [hαn, hβn]
    ring

private lemma fibonacciPoly_two_mul_sinh_pair (m : ℕ) (t : ℝ) :
    ((fibonacciPoly ℝ (2 * m)).eval (2 * Real.sinh t) * Real.cosh t = Real.sinh (2 * m * t)) ∧
      ((fibonacciPoly ℝ (2 * m + 1)).eval (2 * Real.sinh t) * Real.cosh t =
        Real.cosh ((2 * m + 1) * t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heven :
        (fibonacciPoly ℝ (2 * (m + 1))).eval (2 * Real.sinh t) * Real.cosh t =
          Real.sinh (2 * ↑(m + 1) * t) := by
      rw [show 2 * (m + 1) = 2 * m + 2 from rfl, fibonacciPoly_add_two, eval_add, eval_mul, eval_X]
      calc
        (2 * Real.sinh t * (fibonacciPoly ℝ (2 * m + 1)).eval (2 * Real.sinh t) +
            (fibonacciPoly ℝ (2 * m)).eval (2 * Real.sinh t)) * Real.cosh t
          = 2 * Real.sinh t *
              ((fibonacciPoly ℝ (2 * m + 1)).eval (2 * Real.sinh t) * Real.cosh t) +
            (fibonacciPoly ℝ (2 * m)).eval (2 * Real.sinh t) * Real.cosh t := by ring
        _ = 2 * Real.sinh t * Real.cosh ((2 * m + 1) * t) + Real.sinh (2 * m * t) := by
            rw [ih.2, ih.1]
        _ = Real.sinh ((2 * m + 1) * t + t) := by
            have hadd := Real.sinh_add ((2 * m + 1) * t) t
            have hsub := Real.sinh_sub ((2 * m + 1) * t) t
            have harg : (2 * (m : ℝ) + 1) * t - t = 2 * (m : ℝ) * t := by ring
            rw [harg] at hsub
            linarith
        _ = Real.sinh (2 * ↑(m + 1) * t) := by
            congr 1
            push_cast
            ring
    refine ⟨heven, ?_⟩
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from rfl, fibonacciPoly_add_two, eval_add,
      eval_mul, eval_X, show 2 * m + 1 + 1 = 2 * (m + 1) from rfl]
    calc
      (2 * Real.sinh t * (fibonacciPoly ℝ (2 * (m + 1))).eval (2 * Real.sinh t) +
          (fibonacciPoly ℝ (2 * m + 1)).eval (2 * Real.sinh t)) * Real.cosh t
        = 2 * Real.sinh t *
            ((fibonacciPoly ℝ (2 * (m + 1))).eval (2 * Real.sinh t) * Real.cosh t) +
          (fibonacciPoly ℝ (2 * m + 1)).eval (2 * Real.sinh t) * Real.cosh t := by ring
      _ = 2 * Real.sinh t * Real.sinh (2 * ↑(m + 1) * t) + Real.cosh ((2 * m + 1) * t) := by
          rw [heven, ih.2]
      _ = Real.cosh (2 * ↑(m + 1) * t + t) := by
          have hadd := Real.cosh_add (2 * ↑(m + 1) * t) t
          have hsub := Real.cosh_sub (2 * ↑(m + 1) * t) t
          have harg : 2 * ((m + 1 : ℕ) : ℝ) * t - t = (2 * (m : ℝ) + 1) * t := by
            push_cast
            ring
          rw [harg] at hsub
          linarith
      _ = Real.cosh ((2 * ↑(m + 1) + 1) * t) := by
          congr 1
          push_cast
          ring

/-- Hyperbolic evaluation of even-indexed real Fibonacci polynomials:
`F_{2m}(2 * sinh t) * cosh t = sinh (2 * m * t)`. -/
theorem fibonacciPoly_two_mul_sinh_even (m : ℕ) (t : ℝ) :
    (fibonacciPoly ℝ (2 * m)).eval (2 * Real.sinh t) * Real.cosh t =
      Real.sinh (2 * m * t) :=
  (fibonacciPoly_two_mul_sinh_pair m t).1

/-- Hyperbolic evaluation of odd-indexed real Fibonacci polynomials:
`F_{2m+1}(2 * sinh t) * cosh t = cosh ((2 * m + 1) * t)`. -/
theorem fibonacciPoly_two_mul_sinh_odd (m : ℕ) (t : ℝ) :
    (fibonacciPoly ℝ (2 * m + 1)).eval (2 * Real.sinh t) * Real.cosh t =
      Real.cosh ((2 * m + 1) * t) :=
  (fibonacciPoly_two_mul_sinh_pair m t).2

/-- Hyperbolic evaluation of odd-indexed real Leonardo polynomials:
`L_{2m+1}(2 * sinh t) = 2 * sinh ((2 * m + 2) * t) / cosh t - 1`. -/
theorem leonardoPoly_two_mul_sinh_odd (m : ℕ) (t : ℝ) :
    (leonardoPoly ℝ (2 * m + 1)).eval (2 * Real.sinh t) =
      2 * Real.sinh ((2 * m + 2 : ℕ) * t) / Real.cosh t - 1 := by
  rw [eval_leonardoPoly_eq]
  have hfib : (fibonacciPoly ℝ (2 * m + 1 + 1)).eval (2 * Real.sinh t) =
      Real.sinh ((2 * m + 2 : ℕ) * t) / Real.cosh t := by
    refine eq_div_of_mul_eq (Real.cosh_pos t).ne' ?_
    have h := fibonacciPoly_two_mul_sinh_even (m + 1) t
    have hidx : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    have harg : (2 * ((m + 1 : ℕ) : ℝ) * t) = ((2 * m + 2 : ℕ) : ℝ) * t := by
      push_cast
      ring
    rwa [hidx, harg] at h
  rw [hfib, mul_div_assoc']

end AnalyticIdentities

end Polynomial
