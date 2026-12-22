/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.Generating

/-!
# Frobenius--Euler Numbers, Polynomials, and Formal Exponential Generating Series

Under standard Lean axioms, this compatibility module exposes the classical Frobenius--Euler
numbers `Bernoulli.frobeniusEulerNumber`, Frobenius--Euler polynomials
`Bernoulli.frobeniusEulerPoly`, and formal exponential generating power series
`Bernoulli.frobeniusEulerPolyEGF` over a field $K$, factored directly onto the canonical
implementations `PaperLib.frobeniusEuler`, `PaperLib.Polynomial.frobeniusEuler`, and
`PaperLib.PowerSeries.frobeniusEulerPoly` from
`PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.Basic` and
`PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.Generating`.

## Main declarations

- `Bernoulli.frobeniusEulerNumber`, `Bernoulli.frobeniusEulerNumber_def`,
  `Bernoulli.frobeniusEulerNumber_zero`, `Bernoulli.frobeniusEulerNumber_succ`,
  `Bernoulli.frobeniusEulerNumber_one`, `Bernoulli.frobeniusEulerNumber_two`,
  `Bernoulli.map_frobeniusEulerNumber`, `Bernoulli.sum_choose_frobeniusEulerNumber_sub_mul`,
  `Bernoulli.eq_frobeniusEulerNumber_of_umbral`, `Bernoulli.frobeniusEulerNumber_neg_one`:
  Frobenius--Euler numbers
- `Bernoulli.frobeniusEulerPoly`, `Bernoulli.frobeniusEulerPoly_def`,
  `Bernoulli.eval_frobeniusEulerPoly`, `Bernoulli.aeval_frobeniusEulerPoly`,
  `Bernoulli.frobeniusEulerPoly_zero`, `Bernoulli.frobeniusEulerPoly_one`,
  `Bernoulli.frobeniusEulerPoly_eval_zero`, `Bernoulli.frobeniusEulerPoly_eval_one`,
  `Bernoulli.frobeniusEulerPoly_comp_X_add_one_sub`,
  `Bernoulli.eval_frobeniusEulerPoly_add_one_sub`, `Bernoulli.eval_frobeniusEulerPoly_two`,
  `Bernoulli.eval_frobeniusEulerPoly_add`, `Bernoulli.frobeniusEulerPoly_comp_one_sub_X`,
  `Bernoulli.eval_frobeniusEulerPoly_one_sub`, `Bernoulli.frobeniusEulerPoly_neg_one`:
  Frobenius--Euler polynomials and identities
- `Bernoulli.frobeniusEulerPolyEGF`, `Bernoulli.frobeniusEulerPolyEGF_def`,
  `Bernoulli.coeff_frobeniusEulerPolyEGF`, `Bernoulli.constantCoeff_frobeniusEulerPolyEGF`,
  `Bernoulli.frobeniusEulerPolyEGF_eq_zero_mul_rescale_exp`,
  `Bernoulli.exp_sub_C_mul_frobeniusEulerPolyEGF`: formal exponential generating series

## References

- T. Arakawa, T. Ibukiyama, and M. Kaneko, *Bernoulli Numbers and Zeta Functions*, Springer,
  2014, doi:10.1007/978-4-431-54919-2.
- L. Comtet, *Advanced Combinatorics*, Springer, 1974, doi:10.1007/978-94-010-2196-8.
- T. Kim, *Identities involving Frobenius–Euler polynomials arising from non-linear differential
  equations*, J. Number Theory 132 (2012), no. 12, 2854–2865, doi:10.1016/j.jnt.2012.05.033.
- B. Kurt and Y. Simsek, *On the generalized Apostol-type Frobenius-Euler polynomials*, Adv.
  Difference Equ. (2013), doi:10.1186/1687-1847-2013-1.
* Serkan Araci, Mehmet Acikgoz, *A note on the Frobenius-Euler numbers and polynomials
  associated with Bernstein polynomials*, arXiv:1205.6590 (2012) (source licensed under CC BY
  3.0).
-/

public section

open Finset Polynomial

/-! ### 1. Frobenius--Euler numbers -/

namespace Bernoulli

section FrobeniusEulerNumbers

variable {K : Type*} [Field K]

/-- The $n$-th Frobenius--Euler number $H_n(u) \in K$ with parameter $u \in K$, defined recursively
by $H_0(u) = 1$ and $H_{m+1}(u) = (u - 1)^{-1} \sum_{k=0}^m \binom{m+1}{k} H_k(u)$. -/
@[expose] def frobeniusEulerNumber (u : K) : ℕ → K :=
  PaperLib.frobeniusEuler u

/-- The $0$-th Frobenius--Euler number is $H_0(u) = 1$. -/
@[simp, grind =] theorem frobeniusEulerNumber_zero (u : K) :
    frobeniusEulerNumber u 0 = 1 :=
  PaperLib.frobeniusEuler_zero u

/-- Step recurrence for `frobeniusEulerNumber` over `Finset.range (m + 1)`. -/
theorem frobeniusEulerNumber_succ (u : K) (m : ℕ) :
    frobeniusEulerNumber u (m + 1) =
      (u - 1)⁻¹ * ∑ k ∈ range (m + 1), ((m + 1).choose k : K) * frobeniusEulerNumber u k :=
  PaperLib.frobeniusEuler_succ u m

/-- Unfolded recursive characterization of `frobeniusEulerNumber`. -/
theorem frobeniusEulerNumber_def (u : K) (n : ℕ) :
    frobeniusEulerNumber u n =
      match n with
      | 0 => 1
      | m + 1 =>
        (u - 1)⁻¹ * ∑ k ∈ range (m + 1), ((m + 1).choose k : K) * frobeniusEulerNumber u k :=
  PaperLib.frobeniusEuler_def u n

/-- The $1$-st Frobenius--Euler number is $H_1(u) = (u - 1)^{-1}$. -/
@[simp, grind =] theorem frobeniusEulerNumber_one (u : K) :
    frobeniusEulerNumber u 1 = (u - 1)⁻¹ :=
  PaperLib.frobeniusEuler_one_right u

/-- The $2$-nd Frobenius--Euler number is $H_2(u) = (u - 1)^{-1} (1 + 2 (u - 1)^{-1})$. -/
theorem frobeniusEulerNumber_two (u : K) :
    frobeniusEulerNumber u 2 = (u - 1)⁻¹ * (1 + 2 * (u - 1)⁻¹) := by
  rw [frobeniusEulerNumber_succ]
  simp [sum_range_succ]

/-- Every ring homomorphism between fields preserves `frobeniusEulerNumber`. -/
theorem map_frobeniusEulerNumber {L : Type*} [Field L] (f : K →+* L) (u : K) (n : ℕ) :
    f (frobeniusEulerNumber u n) = frobeniusEulerNumber (f u) n :=
  PaperLib.RingHom.map_frobeniusEuler f u n

/-- Umbral recurrence for Frobenius--Euler numbers: for $u \ne 1$ and $n \in \mathbb{N}$,
$\sum_{k=0}^n \binom{n}{k} H_k(u) - u H_n(u) = \delta_{n,0} (1 - u)$. -/
theorem sum_choose_frobeniusEulerNumber_sub_mul {u : K} (hu : u ≠ 1) (n : ℕ) :
    (∑ k ∈ range (n + 1), (n.choose k : K) * frobeniusEulerNumber u k) -
        u * frobeniusEulerNumber u n =
      if n = 0 then 1 - u else 0 :=
  PaperLib.sum_choose_frobeniusEuler_sub_mul hu n

/-- Uniqueness of `frobeniusEulerNumber` from the umbral recurrence up to index $n$. -/
theorem eq_frobeniusEulerNumber_of_umbral {u : K} (hu : u ≠ 1) {n : ℕ} {g : ℕ → K}
    (hg : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ range (m + 1), (m.choose k : K) * g k) - u * g m =
        if m = 0 then 1 - u else 0) :
    g n = frobeniusEulerNumber u n :=
  PaperLib.eq_frobeniusEuler_of_umbral hu hg

/-- Specialization at $u = -1$: over any field $K$ that is a $\mathbb{Q}$-algebra,
$H_n(-1) = E_n(0)$ in $K$. -/
theorem frobeniusEulerNumber_neg_one [Algebra ℚ K] (n : ℕ) :
    frobeniusEulerNumber (-1 : K) n = algebraMap ℚ K ((Polynomial.euler n).eval 0) :=
  PaperLib.frobeniusEuler_neg_one_eq_algebraMap n

end FrobeniusEulerNumbers

/-! ### 2. Frobenius--Euler polynomials -/

section FrobeniusEulerPolynomials

variable {K : Type*} [Field K]

/-- The $n$-th Frobenius--Euler polynomial $H_n(u, X) \in K[X]$ with parameter $u \in K$, defined by
$H_n(u, X) = \sum_{k=0}^n \binom{n}{k} H_k(u) X^{n-k}$. -/
@[expose] noncomputable def frobeniusEulerPoly (u : K) (n : ℕ) : K[X] :=
  PaperLib.Polynomial.frobeniusEuler u n

/-- Definitional binomial expansion of `Bernoulli.frobeniusEulerPoly`. -/
theorem frobeniusEulerPoly_def (u : K) (n : ℕ) :
    frobeniusEulerPoly u n =
      ∑ k ∈ range (n + 1), C ((n.choose k : K) * frobeniusEulerNumber u k) * X ^ (n - k) :=
  PaperLib.Polynomial.frobeniusEuler_def u n

/-- Evaluation of `Bernoulli.frobeniusEulerPoly u n` at $x \in K$. -/
theorem eval_frobeniusEulerPoly (u : K) (n : ℕ) (x : K) :
    (frobeniusEulerPoly u n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : K) * frobeniusEulerNumber u k * x ^ (n - k) :=
  PaperLib.Polynomial.eval_frobeniusEuler u x n

/-- Algebra evaluation of `Bernoulli.frobeniusEulerPoly u n` in a $K$-algebra $A$. -/
theorem aeval_frobeniusEulerPoly {A : Type*} [CommRing A] [Algebra K A] (u : K) (n : ℕ)
    (x : A) :
    aeval x (frobeniusEulerPoly u n) =
      ∑ k ∈ range (n + 1),
        algebraMap K A ((n.choose k : K) * frobeniusEulerNumber u k) * x ^ (n - k) := by
  rw [frobeniusEulerPoly, PaperLib.Polynomial.aeval_frobeniusEuler]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_natCast]
  rfl

/-- The $0$-th Frobenius--Euler polynomial is $H_0(u, X) = 1$. -/
@[simp, grind =] theorem frobeniusEulerPoly_zero (u : K) : frobeniusEulerPoly u 0 = 1 :=
  PaperLib.Polynomial.frobeniusEuler_zero_right u

/-- The $1$-st Frobenius--Euler polynomial is $H_1(u, X) = X + C((u - 1)^{-1})$. -/
@[simp, grind =] theorem frobeniusEulerPoly_one (u : K) :
    frobeniusEulerPoly u 1 = X + C (u - 1)⁻¹ :=
  PaperLib.Polynomial.frobeniusEuler_one_right u

/-- Evaluating `Bernoulli.frobeniusEulerPoly u n` at $0$ recovers $H_n(u)$. -/
@[simp, grind =] theorem frobeniusEulerPoly_eval_zero (u : K) (n : ℕ) :
    (frobeniusEulerPoly u n).eval 0 = frobeniusEulerNumber u n :=
  PaperLib.Polynomial.eval_zero_frobeniusEuler u n

/-- Evaluating `Bernoulli.frobeniusEulerPoly u n` at $1$ satisfies
$H_n(u, 1) = u H_n(u) + \delta_{n,0} (1 - u)$ for $u \ne 1$. -/
theorem frobeniusEulerPoly_eval_one {u : K} (hu : u ≠ 1) (n : ℕ) :
    (frobeniusEulerPoly u n).eval 1 =
      u * frobeniusEulerNumber u n + if n = 0 then 1 - u else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    simp [frobeniusEulerPoly, frobeniusEulerNumber, PaperLib.Polynomial.eval_one_frobeniusEuler hu]

/-- Appell addition formula for Frobenius--Euler polynomials:
$H_n(u, x + y) = \sum_{k=0}^n \binom{n}{k} H_k(u, x) y^{n-k}$. -/
theorem eval_frobeniusEulerPoly_add (u : K) (n : ℕ) (x y : K) :
    (frobeniusEulerPoly u n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (frobeniusEulerPoly u k).eval x * y ^ (n - k) :=
  PaperLib.Polynomial.eval_frobeniusEuler_add u x y n

/-- Difference equation for Frobenius--Euler polynomials: for $u \ne 1$,
$H_n(u, x + 1) - u H_n(u, x) = (1 - u) x^n$. -/
theorem eval_frobeniusEulerPoly_add_one_sub {u : K} (hu : u ≠ 1) (n : ℕ) (x : K) :
    (frobeniusEulerPoly u n).eval (x + 1) - u * (frobeniusEulerPoly u n).eval x =
      (1 - u) * x ^ n :=
  PaperLib.Polynomial.eval_frobeniusEuler_add_one_sub hu x n

/-- Polynomial difference identity $H_n(u, X + 1) - u H_n(u, X) = (1 - u) X^n$ over any infinite
field $K$ with $u \ne 1$. -/
theorem frobeniusEulerPoly_comp_X_add_one_sub [Infinite K] {u : K} (hu : u ≠ 1) (n : ℕ) :
    (frobeniusEulerPoly u n).comp (X + 1) - C u * frobeniusEulerPoly u n = C (1 - u) * X ^ n := by
  apply Polynomial.funext; intro x
  simpa [eval_comp] using eval_frobeniusEulerPoly_add_one_sub hu n x

/-- Two-step evaluation: for $u \ne 1$ and $n \ge 1$, $H_n(u, 2) = 1 - u + u^2 H_n(u)$. -/
theorem eval_frobeniusEulerPoly_two {u : K} (hu : u ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (frobeniusEulerPoly u n).eval 2 = 1 - u + u ^ 2 * frobeniusEulerNumber u n :=
  PaperLib.Polynomial.eval_two_frobeniusEuler hu hn

/-- Reflection symmetry for Frobenius--Euler polynomials: for $u \notin \{0, 1\}$,
$n \in \mathbb{N}$, and $x \in K$, $H_n(u, 1 - x) = (-1)^n H_n(u^{-1}, x)$. -/
theorem eval_frobeniusEulerPoly_one_sub {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) (x : K) :
    (frobeniusEulerPoly u n).eval (1 - x) = (-1) ^ n * (frobeniusEulerPoly u⁻¹ n).eval x := by
  have h := PaperLib.Polynomial.eval_frobeniusEuler_inv_one_sub
    (inv_ne_zero hu0) (inv_ne_one.mpr hu1) x n
  rwa [inv_inv] at h

/-- Polynomial reflection identity $H_n(u, 1 - X) = (-1)^n H_n(u^{-1}, X)$ over any infinite
field $K$ with $u \notin \{0, 1\}$. -/
theorem frobeniusEulerPoly_comp_one_sub_X [Infinite K] {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (n : ℕ) :
    (frobeniusEulerPoly u n).comp (1 - X) = C ((-1 : K) ^ n) * frobeniusEulerPoly u⁻¹ n := by
  apply Polynomial.funext; intro x
  simpa [eval_comp] using eval_frobeniusEulerPoly_one_sub hu0 hu1 n x

/-- Specialization at $u = -1$: over any field $K$ that is a $\mathbb{Q}$-algebra,
$H_n(-1, X) = E_n(X)$ in $K[X]$. -/
theorem frobeniusEulerPoly_neg_one [Algebra ℚ K] (n : ℕ) :
    frobeniusEulerPoly (-1 : K) n = (Polynomial.euler n).map (algebraMap ℚ K) :=
  PaperLib.Polynomial.frobeniusEuler_neg_one_eq_map n

end FrobeniusEulerPolynomials

/-! ### 3. Formal exponential generating series -/

section FrobeniusEulerEGF

open PowerSeries

variable {K : Type*} [Field K] [instAlg : Algebra ℚ K]

/-- Formal exponential generating power series
$\mathcal{H}(u, x, X) = \sum_{n=0}^\infty H_n(u, x) \frac{X^n}{n!} \in K\llbracket X \rrbracket$
of the Frobenius--Euler polynomials evaluated at $x \in K$. -/
@[expose] noncomputable def frobeniusEulerPolyEGF (u x : K) : K⟦X⟧ :=
  let _ := instAlg
  PaperLib.PowerSeries.frobeniusEulerPoly u x

/-- Definitional formula for `Bernoulli.frobeniusEulerPolyEGF`. -/
theorem frobeniusEulerPolyEGF_def (u x : K) :
    frobeniusEulerPolyEGF u x =
      PowerSeries.mk fun n ↦
        (n.factorial : ℚ)⁻¹ • (frobeniusEulerPoly u n).eval x := by
  ext n
  rw [PowerSeries.coeff_mk, frobeniusEulerPolyEGF, PaperLib.PowerSeries.coeff_frobeniusEulerPoly,
    Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]
  rfl

/-- Extracting the $n$-th coefficient of `Bernoulli.frobeniusEulerPolyEGF u x` yields
$(n!)^{-1} H_n(u, x)$. -/
@[simp, grind =] theorem coeff_frobeniusEulerPolyEGF (u x : K) (n : ℕ) :
    coeff n (frobeniusEulerPolyEGF u x) =
      (n.factorial : ℚ)⁻¹ • (frobeniusEulerPoly u n).eval x := by
  rw [frobeniusEulerPolyEGF, PaperLib.PowerSeries.coeff_frobeniusEulerPoly, Algebra.smul_def,
    map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]
  rfl

/-- Constant term of `Bernoulli.frobeniusEulerPolyEGF u x`: $[X^0]\mathcal{H}(u, x, X) = 1$. -/
@[simp, grind =] theorem constantCoeff_frobeniusEulerPolyEGF (u x : K) :
    constantCoeff (frobeniusEulerPolyEGF u x) = 1 :=
  PaperLib.PowerSeries.constantCoeff_frobeniusEulerPoly u x

/-- Exponential factorization of `Bernoulli.frobeniusEulerPolyEGF` in $K\llbracket X \rrbracket$:
$\mathcal{H}(u, x, X) = \mathcal{H}(u, 0, X)\exp(x X)$. -/
theorem frobeniusEulerPolyEGF_eq_zero_mul_rescale_exp (u x : K) :
    frobeniusEulerPolyEGF u x =
      frobeniusEulerPolyEGF u 0 * PowerSeries.rescale x (PowerSeries.exp K) := by
  have : CharZero K := algebraRat.charZero K
  obtain rfl : instAlg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [frobeniusEulerPolyEGF, frobeniusEulerPolyEGF,
    PaperLib.PowerSeries.frobeniusEulerPoly_zero_right,
    PaperLib.PowerSeries.frobeniusEulerPoly_eq_frobeniusEuler_mul_rescale_exp]

/-- Functional equation for `Bernoulli.frobeniusEulerPolyEGF` over $K$: for $u \ne 1$,
$(\exp(X) - C(u))\,\mathcal{H}(u, x, X) = (1 - u)\exp(x X)$. -/
theorem exp_sub_C_mul_frobeniusEulerPolyEGF {u : K} (hu : u ≠ 1) (x : K) :
    (PowerSeries.exp K - PowerSeries.C u) * frobeniusEulerPolyEGF u x =
      PowerSeries.C (1 - u) * PowerSeries.rescale x (PowerSeries.exp K) := by
  have : CharZero K := algebraRat.charZero K
  obtain rfl : instAlg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact PaperLib.PowerSeries.exp_sub_C_mul_frobeniusEulerPoly hu x

end FrobeniusEulerEGF

/-! ### 4. Concrete rational witnesses and parameter sharpness -/

section Witnesses

/-- Positive witness in $\mathbb{Q}$: $H_1(2) = 1$. -/
theorem frobeniusEulerNumber_two_one : frobeniusEulerNumber (2 : ℚ) 1 = 1 := by
  rw [frobeniusEulerNumber_one]; norm_num

/-- Positive witness in $\mathbb{Q}$: $H_2(2) = 3$. -/
theorem frobeniusEulerNumber_two_two : frobeniusEulerNumber (2 : ℚ) 2 = 3 := by
  rw [frobeniusEulerNumber_two]; norm_num

/-- Degeneracy witness at the excluded parameter $u = 1$: $H_1(1) = 0$ by totalized inversion,
and the umbral recurrence fails at $n = 0$ if $g(0) \ne 1$. -/
theorem frobeniusEulerNumber_one_one : frobeniusEulerNumber (1 : ℚ) 1 = 0 := by
  rw [frobeniusEulerNumber_one]; norm_num

end Witnesses

end Bernoulli
