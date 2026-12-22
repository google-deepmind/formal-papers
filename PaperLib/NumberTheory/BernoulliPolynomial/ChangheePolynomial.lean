module

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Changhee Polynomials, Generating Series, and Stirling Relations

This module develops the classical Changhee polynomials $Ch_n(X) \in \mathbb{Q}[X]$ and Changhee
numbers $Ch_n = Ch_n(0) \in \mathbb{Q}$, their formal exponential generating power series
`PowerSeries.changheePoly` over arbitrary commutative $\mathbb{Q}$-algebras, their formal iterated
derivatives, their compositional and Stirling-inversion bridges to the classical Euler polynomials
(`Polynomial.euler`, `PowerSeries.eulerPoly`), and their convergent real and complex analytic
generating functions on the open unit disk.

The polynomial `Polynomial.changhee n` is defined directly by the Cauchy-product falling-factorial
expansion $Ch_n(X) = \sum_{k=0}^n \binom{n}{k} (n - k)!\, (-1/2)^{n - k} X^{\underline{k}}$, so
that both the formal generating equation $(2 + X)\,\mathcal{C}(x, X) = 2(1 + X)^x$ and the
bidirectional Stirling relations $Ch_m(X) = \sum_{n=0}^m s(m, n) E_n(X)$ and
$E_n(X) = \sum_{m=0}^n \genfrac{\{}{\}}{0pt}{}{n}{m} Ch_m(X)$ are genuine non-circular theorems.

## Main declarations

- `Polynomial.changhee`, `Polynomial.changhee_def`, `changheeFun`, `changheeFun_def`,
  `changheeNumber`, `changheeNumber_def`, `Polynomial.aeval_changhee`, `Polynomial.eval_changhee`,
  `changheeFun_eq_sum`, `ofReal_changheeFun_eq_aeval`, `changheeNumber_eq`,
  `Polynomial.aeval_changhee_zero`, `Polynomial.changhee_zero`, `Polynomial.changhee_one`,
  `Polynomial.changhee_two`, `changheeFun_zero`, `changheeFun_one`, `changheeFun_two`,
  `changheeNumber_zero`, `changheeNumber_one`, `changheeNumber_two`,
  `Polynomial.changhee_comp_X_add_one_add`, `Polynomial.aeval_changhee_add_one_add`: Changhee
  polynomials, numbers, evaluations, closed form $Ch_n = (-1)^n n!/2^n$, and difference equation
- `PowerSeries.changheePoly`, `PowerSeries.changheePoly_def`, `PowerSeries.coeff_changheePoly`,
  `PowerSeries.constantCoeff_changheePoly`, `PowerSeries.map_changheePoly`,
  `PowerSeries.factorial_mul_coeff_changheePoly`,
  `PowerSeries.changheePoly_eq_rescale_mul_binomial`, `PowerSeries.two_add_X_mul_changheePoly`,
  `PowerSeries.coeff_iterate_derivative_changheePoly`,
  `PowerSeries.coeff_iterate_derivative_changheePoly_eq_descFactorial`,
  `PowerSeries.iterate_derivative_changheePoly`, `PowerSeries.changheePoly_ne_zero`,
  `PowerSeries.changheePoly_zero_ne_one`: formal EGF, functional equation, iterated derivatives,
  and non-vacuity witnesses
- `PowerSeries.subst_eulerPoly_log`, `PowerSeries.subst_changheePoly_exp_sub_one`,
  `Polynomial.changhee_eq_sum_signedStirlingFirst_euler`,
  `Polynomial.aeval_changhee_eq_sum_signedStirlingFirst_euler`,
  `changheeFun_eq_sum_signedStirlingFirst_eulerFun`,
  `Polynomial.euler_eq_sum_stirlingSecond_changhee`,
  `Polynomial.aeval_euler_eq_sum_stirlingSecond_changhee`,
  `eulerFun_eq_sum_stirlingSecond_changheeFun`: formal substitution and Stirling bridges
- `changheeGenKernel`, `changheeGenKernel_def`, `changheeGenKernel_zero`, `changheeGenFun`,
  `changheeGenFun_def`, `changheeGenFun_zero`, `hasSum_aeval_changhee_mul_pow_div_factorial`,
  `hasFPowerSeriesOnBall_changheeGenKernel_zero`, `hasSum_changheeFun_mul_pow_div_factorial`,
  `tsum_changheeFun_mul_pow_div_factorial`, `hasFPowerSeriesOnBall_changheeGenFun_zero`,
  `hasFPowerSeriesAt_changheeGenFun_zero`, `analyticAt_changheeGenFun_zero`,
  `iteratedDeriv_changheeGenFun_zero`, `changheeGenFun_eq_euler_log`,
  `hasSum_eulerFun_mul_log_pow_div_factorial`, `changheeGenFun_exp_sub_one`,
  `hasSum_changheeFun_mul_exp_sub_one_pow_div_factorial`,
  `hasSum_changheeFun_zero_half_div_factorial`: complex/real analytic generating functions,
  convergent Taylor series on the open unit disk, analytic substitution bridges, and active witness

## References

* Dae San Kim, Taekyun Kim, Jong Jin Seo, *A note on q-analogue of Boole polynomials*,
  arXiv:1403.4447 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset Polynomial

/-! ### Changhee polynomials and numbers -/

section ChangheePolynomials

/-- The $n$-th Changhee polynomial $Ch_n(X) \in \mathbb{Q}[X]$, defined by the falling-factorial
Cauchy-product expansion
$Ch_n(X) = \sum_{k=0}^{n} \binom{n}{k} (n - k)!\, (-1/2)^{n - k} X^{\underline{k}}$. -/
noncomputable def Polynomial.changhee (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n + 1),
    ((n.choose k : ℚ) * ((n - k).factorial : ℚ) * (-1 / 2 : ℚ) ^ (n - k)) • descPochhammer ℚ k

/-- Definitional falling-factorial expansion of `Polynomial.changhee`. -/
theorem Polynomial.changhee_def (n : ℕ) :
    Polynomial.changhee n =
      ∑ k ∈ range (n + 1),
        ((n.choose k : ℚ) * ((n - k).factorial : ℚ) * (-1 / 2 : ℚ) ^ (n - k)) •
          descPochhammer ℚ k := rfl

/-- Real evaluation $Ch_n(x) \in \mathbb{R}$ of the $n$-th Changhee polynomial at
$x \in \mathbb{R}$. -/
noncomputable def changheeFun (n : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.changhee n)

/-- Definitional formula for `changheeFun` via `Polynomial.aeval`. -/
theorem changheeFun_def (n : ℕ) (x : ℝ) :
    changheeFun n x = Polynomial.aeval x (Polynomial.changhee n) := rfl

/-- The $n$-th Changhee number $Ch_n = Ch_n(0) \in \mathbb{Q}$. -/
noncomputable def changheeNumber (n : ℕ) : ℚ := (Polynomial.changhee n).eval 0

/-- Definitional formula for `changheeNumber` as $Ch_n(0) \in \mathbb{Q}$. -/
theorem changheeNumber_def (n : ℕ) : changheeNumber n = (Polynomial.changhee n).eval 0 := rfl

private lemma aeval_descPochhammer_rat {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (x : R) :
    aeval x (descPochhammer ℚ k) = (descPochhammer R k).eval x := by
  rw [← eval_map_algebraMap, descPochhammer_map]

/-- Evaluation of `Polynomial.changhee n` in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem Polynomial.aeval_changhee {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval x (Polynomial.changhee n) =
      ∑ k ∈ range (n + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * ((n - k).factorial : ℚ) * (-1 / 2 : ℚ) ^ (n - k)) *
          (descPochhammer R k).eval x := by
  rw [Polynomial.changhee_def, map_sum]
  exact sum_congr rfl fun k _ ↦ by
    rw [Algebra.smul_def, map_mul, Polynomial.algebraMap_eq, aeval_C, aeval_descPochhammer_rat]

/-- Rational evaluation of `Polynomial.changhee n` at $x \in \mathbb{Q}$. -/
theorem Polynomial.eval_changhee (n : ℕ) (x : ℚ) :
    (Polynomial.changhee n).eval x =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℚ) * ((n - k).factorial : ℚ) * (-1 / 2 : ℚ) ^ (n - k) *
          (descPochhammer ℚ k).eval x := by
  simpa using Polynomial.aeval_changhee (R := ℚ) n x

/-- Falling-factorial expansion of `changheeFun n x` on $\mathbb{R}$. -/
theorem changheeFun_eq_sum (n : ℕ) (x : ℝ) :
    changheeFun n x =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * ((n - k).factorial : ℝ) * (-1 / 2 : ℝ) ^ (n - k) *
          (descPochhammer ℝ k).eval x := by
  rw [changheeFun_def, Polynomial.aeval_changhee]
  exact sum_congr rfl fun k _ ↦ by simp only [eq_ratCast]; push_cast; rfl

/-- Complex cast of `changheeFun n x` at $x \in \mathbb{R}$ agrees with the $\mathbb{C}$-algebra
evaluation of `Polynomial.changhee n` at $(x : \mathbb{C})$. -/
theorem ofReal_changheeFun_eq_aeval (n : ℕ) (x : ℝ) :
    (changheeFun n x : ℂ) = Polynomial.aeval (x : ℂ) (Polynomial.changhee n) := by
  rw [changheeFun_def]
  simpa using Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℚ) (ψ := Complex.ofRealHom)
    (Subsingleton.elim _ _) (Polynomial.changhee n) x

/-- Explicit closed form for the $n$-th Changhee number: $Ch_n = (-1)^n n! / 2^n$. -/
theorem changheeNumber_eq (n : ℕ) :
    changheeNumber n = (-1 : ℚ) ^ n * (n.factorial : ℚ) / (2 : ℚ) ^ n := by
  rw [changheeNumber_def, Polynomial.eval_changhee, sum_range_succ',
    sum_eq_zero (fun k _ ↦ by simp), zero_add]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, descPochhammer_zero,
    eval_one, mul_one, div_pow]; ring

/-- Endpoint value of `Polynomial.changhee n` at $0 \in R$ in any commutative $\mathbb{Q}$-algebra
$R$: $Ch_n(0) = Ch_n$. -/
@[simp, grind =]
theorem Polynomial.aeval_changhee_zero {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    aeval (0 : R) (Polynomial.changhee n) = algebraMap ℚ R (changheeNumber n) := by
  rw [← eval_map_algebraMap, Polynomial.eval_zero_map, changheeNumber_def]

/-- The $0$-th Changhee polynomial is $Ch_0(X) = 1$. -/
@[simp, grind =]
theorem Polynomial.changhee_zero : Polynomial.changhee 0 = 1 := by simp [Polynomial.changhee_def]

/-- The $1$-st Changhee polynomial is $Ch_1(X) = X - 1 / 2$. -/
@[simp, grind =]
theorem Polynomial.changhee_one : Polynomial.changhee 1 = X - C (1 / 2 : ℚ) := by
  rw [Polynomial.changhee_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.factorial_zero,
    Nat.factorial_one, pow_zero, pow_one, descPochhammer_zero, descPochhammer_one, smul_eq_C_mul]
  norm_num; ring

/-- The $2$-nd Changhee polynomial is $Ch_2(X) = X^2 - 2 X + 1 / 2$. -/
@[simp, grind =]
theorem Polynomial.changhee_two :
    Polynomial.changhee 2 = X ^ 2 - C (2 : ℚ) * X + C (1 / 2 : ℚ) := by
  rw [Polynomial.changhee_def, sum_range_succ, sum_range_succ, sum_range_one]
  have hdp2 : descPochhammer ℚ 2 = X ^ 2 - X := by
    rw [descPochhammer_succ_right, descPochhammer_one]; push_cast; ring
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.sub_zero,
    Nat.sub_self, Nat.factorial_zero, pow_zero, descPochhammer_zero, descPochhammer_one, hdp2,
    smul_eq_C_mul]
  rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.factorial_one, pow_one, Nat.factorial_two]
  norm_num; rw [map_ofNat]; ring

/-- Real evaluation of the $0$-th Changhee polynomial: $Ch_0(x) = 1$. -/
@[simp, grind =]
theorem changheeFun_zero (x : ℝ) : changheeFun 0 x = 1 := by simp [changheeFun_def]

/-- Real evaluation of the $1$-st Changhee polynomial: $Ch_1(x) = x - 1 / 2$. -/
@[simp, grind =]
theorem changheeFun_one (x : ℝ) : changheeFun 1 x = x - 1 / 2 := by simp [changheeFun_def]

/-- Real evaluation of the $2$-nd Changhee polynomial: $Ch_2(x) = x^2 - 2 x + 1 / 2$. -/
@[simp, grind =]
theorem changheeFun_two (x : ℝ) : changheeFun 2 x = x ^ 2 - 2 * x + 1 / 2 := by
  simp [changheeFun_def]

/-- The $0$-th Changhee number is $Ch_0 = 1$. -/
@[simp, grind =]
theorem changheeNumber_zero : changheeNumber 0 = 1 := by simp [changheeNumber_eq]

/-- The $1$-st Changhee number is $Ch_1 = -1 / 2$. -/
@[simp, grind =]
theorem changheeNumber_one : changheeNumber 1 = -1 / 2 := by simp [changheeNumber_eq]

/-- The $2$-nd Changhee number is $Ch_2 = 1 / 2$. -/
@[simp, grind =]
theorem changheeNumber_two : changheeNumber 2 = 1 / 2 := by rw [changheeNumber_eq]; norm_num

end ChangheePolynomials

/-! ### Formal exponential generating series and iterated derivatives -/

namespace PowerSeries

section Map

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Formal exponential generating power series
$\mathcal{C}(x, X) = \sum_{n=0}^{\infty} Ch_n(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$
of the Changhee polynomials evaluated at $x \in R$. -/
noncomputable def changheePoly (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.changhee n)

/-- Definitional formula for `PowerSeries.changheePoly`. -/
theorem changheePoly_def (x : R) :
    changheePoly x =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.changhee n) := rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.changheePoly x` yields $(n!)^{-1} Ch_n(x)$. -/
@[simp, grind =]
theorem coeff_changheePoly (x : R) (n : ℕ) :
    coeff n (changheePoly x) = (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.changhee n) :=
  coeff_mk n _

/-- Constant term of `PowerSeries.changheePoly x`: $[X^0]\mathcal{C}(x, X) = 1$. -/
@[simp, grind =]
theorem constantCoeff_changheePoly (x : R) : constantCoeff (changheePoly x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_changheePoly, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, Polynomial.changhee_zero, map_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.changheePoly`. -/
@[simp, grind =]
theorem map_changheePoly (f : R →+* S) (x : R) :
    map f (changheePoly x) = changheePoly (f x) := by
  ext n
  have hcomp : f.comp (algebraMap ℚ R) = algebraMap ℚ S :=
    RingHom.ext (RingHom.map_rat_algebraMap f)
  rw [coeff_map, coeff_changheePoly, coeff_changheePoly, Algebra.smul_def, Algebra.smul_def,
    map_mul, RingHom.map_rat_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.hom_eval₂, hcomp]

end Map

section FormalEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Factorial-cleared coefficient identity $n!\, [X^n]\mathcal{C}(x, X) = Ch_n(x)$. -/
theorem factorial_mul_coeff_changheePoly (x : R) (n : ℕ) :
    (n.factorial : R) * coeff n (changheePoly x) = Polynomial.aeval x (Polynomial.changhee n) := by
  rw [coeff_changheePoly, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Formal factorization
$\mathcal{C}(x, X) = \frac{2}{2 + X} (1 + X)^x
= \mathrm{rescale}(-1/2)((1 - X)^{-1}) \cdot (1 + X)^x$
in $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra binomial ring $R$. -/
theorem changheePoly_eq_rescale_mul_binomial [BinomialRing R] (x : R) :
    changheePoly x =
      rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (invOneSubPow R 1).val * binomialSeries R x := by
  ext n
  rw [coeff_changheePoly, Polynomial.aeval_changhee, Algebra.smul_def, Finset.mul_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect (fun k ↦
      coeff k (rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (invOneSubPow R 1).val) *
        coeff (n - k) (binomialSeries R x)) (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, coeff_rescale,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.choose_zero_right, Nat.cast_one, mul_one,
    coeff_binomialSeries_eq_descPochhammer]
  have hfac :
      ((n.factorial : ℚ)⁻¹ *
          ((n.choose k : ℚ) * ((n - k).factorial : ℚ) * (-1 / 2 : ℚ) ^ (n - k))) =
        (-1 / 2 : ℚ) ^ (n - k) * (1 / (k.factorial : ℚ)) := by
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [← hch]; ring
  rw [← mul_assoc, ← map_mul, hfac, map_mul, map_pow, mul_assoc]

private lemma two_add_X_mul_rescale_invOneSubPow :
    (2 + X : R⟦X⟧) * rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (invOneSubPow R 1).val = 2 := by
  have h1 : rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (1 - X : R⟦X⟧) =
      1 + C (algebraMap ℚ R (1 / 2 : ℚ)) * X := by
    rw [map_sub, map_one, rescale_X, sub_eq_add_neg, ← neg_mul, ← map_neg, ← map_neg]
    norm_num
  have h2 : (2 + X : R⟦X⟧) = 2 * (1 + C (algebraMap ℚ R (1 / 2 : ℚ)) * X) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_ofNat C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2,
      ← map_mul]; norm_num
  have hmul : rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (1 - X : R⟦X⟧) *
      rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (invOneSubPow R 1).val = 1 := by
    rw [← map_mul, mul_comm]
    have hinv : (invOneSubPow R 1).val * (1 - X : R⟦X⟧) = 1 := by
      have := (invOneSubPow R 1).val_inv
      rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at this
    rw [hinv, map_one]
  rw [h2, ← h1, mul_assoc, hmul, mul_one]

/-- Defining formal generating functional equation for `PowerSeries.changheePoly`:
$(2 + X)\,\mathcal{C}(x, X) = 2(1 + X)^x$ over any commutative $\mathbb{Q}$-algebra binomial
ring $R$. -/
theorem two_add_X_mul_changheePoly [BinomialRing R] (x : R) :
    (2 + X : R⟦X⟧) * changheePoly x = (2 : R⟦X⟧) * binomialSeries R x := by
  rw [changheePoly_eq_rescale_mul_binomial, ← mul_assoc, two_add_X_mul_rescale_invOneSubPow]

/-- Coefficient formula for the $N$-th formal derivative of `PowerSeries.changheePoly x`:
$[X^k]\, \frac{\mathrm{d}^N}{\mathrm{d}X^N}\mathcal{C}(x, X) = \frac{Ch_{N + k}(x)}{k!}$. -/
theorem coeff_iterate_derivative_changheePoly (x : R) (N k : ℕ) :
    coeff k ((d⁄dX^[N]) (changheePoly x)) =
      (k.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.changhee (N + k)) := by
  rw [coeff_iterate_derivative, coeff_changheePoly, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul, add_comm k N]
  congr 2
  have hfac : ((k + 1).ascFactorial N : ℚ) * (k.factorial : ℚ) = ((N + k).factorial : ℚ) := by
    rw [add_comm N k, mul_comm]; exact_mod_cast Nat.factorial_mul_ascFactorial k N
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + k))]; linarith

/-- Falling-factorial coefficient form for the $N$-th formal derivative of
`PowerSeries.changheePoly x`:
$[X^k]\, \frac{\mathrm{d}^N}{\mathrm{d}X^N}\mathcal{C}(x, X) =
Ch_{k + N}(x) \frac{(k + N)^{\underline{N}}}{(k + N)!}$. -/
theorem coeff_iterate_derivative_changheePoly_eq_descFactorial (x : R) (N k : ℕ) :
    coeff k ((d⁄dX^[N]) (changheePoly x)) =
      Polynomial.aeval x (Polynomial.changhee (k + N)) *
        ((k + N).descFactorial N : R) * algebraMap ℚ R (1 / ((k + N).factorial : ℚ)) := by
  rw [coeff_iterate_derivative_changheePoly, add_comm N k, Algebra.smul_def, mul_comm, mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 2
  have hdf : ((k + N).descFactorial N : ℚ) * (k.factorial : ℚ) = ((k + N).factorial : ℚ) := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left N k)
    rw [Nat.add_sub_cancel] at h; rw [mul_comm]; exact_mod_cast h
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + N))]; linarith

/-- Series representation of the $N$-th formal derivative of `PowerSeries.changheePoly x`. -/
theorem iterate_derivative_changheePoly (x : R) (N : ℕ) :
    (d⁄dX^[N]) (changheePoly x) =
      PowerSeries.mk fun k ↦
        (k.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.changhee (N + k)) :=
  PowerSeries.ext fun k ↦ by rw [coeff_iterate_derivative_changheePoly, coeff_mk]

/-- In any nontrivial commutative $\mathbb{Q}$-algebra, `PowerSeries.changheePoly x` is nonzero. -/
theorem changheePoly_ne_zero [Nontrivial R] (x : R) : changheePoly x ≠ 0 := fun h ↦ by
  have h0 := congr_arg constantCoeff h
  rw [constantCoeff_changheePoly, map_zero] at h0; exact one_ne_zero h0

/-- In any nontrivial commutative $\mathbb{Q}$-algebra, `PowerSeries.changheePoly 0` differs from
`PowerSeries.changheePoly 1`. -/
theorem changheePoly_zero_ne_one [Nontrivial R] :
    changheePoly (0 : R) ≠ changheePoly (1 : R) := fun h ↦ by
  have h1 := congr_arg (coeff 1) h
  simp only [coeff_changheePoly, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    Polynomial.changhee_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h1
  exact one_ne_zero (by linear_combination -h1 : (1 : R) = 0)

/-- Substituting $X \mapsto \log(1 + X)$ into `PowerSeries.eulerPoly x` yields
`PowerSeries.changheePoly x` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_eulerPoly_log (x : R) : (eulerPoly x).subst (log R) = changheePoly x := by
  have : Module ℚ≥0 R := Module.compHom R (NNRat.castHom ℚ)
  have : BinomialRing R := inferInstance
  have hsub : HasSubst (log R) := HasSubst.log
  have hunit : IsUnit (2 + X : R⟦X⟧) := by
    rw [isUnit_iff_constantCoeff, map_add, map_ofNat, constantCoeff_X, add_zero]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ R)
  apply hunit.mul_right_injective; dsimp only
  have hlhs := congr_arg (subst (log R)) (exp_add_one_mul_eulerPoly x)
  rw [subst_mul hsub, subst_add hsub, subst_exp_log R, ← coe_substAlgHom hsub (R := R), map_one,
    coe_substAlgHom hsub, show (1 + X + 1 : R⟦X⟧) = 2 + X by ring] at hlhs
  rw [hlhs, two_add_X_mul_changheePoly, subst_mul hsub, ← coe_substAlgHom hsub (R := R),
    map_ofNat, coe_substAlgHom hsub, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X' x) hsub, subst_smul hsub, subst_X hsub,
    smul_eq_C_mul, subst_exp_C_mul_log x]

/-- Substituting $X \mapsto e^X - 1$ into `PowerSeries.changheePoly x` recovers
`PowerSeries.eulerPoly x` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_changheePoly_exp_sub_one (x : R) :
    (changheePoly x).subst (exp R - 1) = eulerPoly x := by
  rw [← subst_eulerPoly_log x, subst_comp_subst_apply HasSubst.log HasSubst.exp_sub_one,
    subst_log_exp_sub_one R, X_subst]

end FormalEGF

end PowerSeries

/-! ### Difference equation and Stirling bridges between Changhee and Euler polynomials -/

section PolynomialBridges

/-- Polynomial difference equation for Changhee polynomials in $\mathbb{Q}[X]$:
$Ch_n(X + 1) + Ch_n(X) = 2 X^{\underline{n}}$. -/
theorem Polynomial.changhee_comp_X_add_one_add (n : ℕ) :
    (Polynomial.changhee n).comp (X + 1) + Polynomial.changhee n = 2 * descPochhammer ℚ n := by
  apply Polynomial.funext; intro q
  have hps :
      PowerSeries.changheePoly (q + 1) + PowerSeries.changheePoly q =
        (2 : PowerSeries ℚ) * PowerSeries.binomialSeries ℚ q := by
    have hunit : IsUnit (2 + PowerSeries.X : PowerSeries ℚ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_ofNat, PowerSeries.constantCoeff_X,
        add_zero]; norm_num
    apply hunit.mul_right_injective; dsimp only
    have hb1 : PowerSeries.binomialSeries ℚ (1 : ℚ) = 1 + PowerSeries.X := by
      simp
    rw [mul_add, PowerSeries.two_add_X_mul_changheePoly, PowerSeries.two_add_X_mul_changheePoly,
      PowerSeries.binomialSeries_add, hb1]; ring
  have hcoeff := congr_arg (PowerSeries.coeff n) hps
  rw [map_add, PowerSeries.coeff_changheePoly, PowerSeries.coeff_changheePoly,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_binomialSeries_eq_descPochhammer] at hcoeff
  have hmul := congr_arg ((n.factorial : ℚ) * ·) hcoeff
  simp only [smul_eq_mul, aeval_def, Algebra.algebraMap_self, eval₂_id, RingHom.id_apply] at hmul
  have hsimp : (Polynomial.changhee n).eval (q + 1) + (Polynomial.changhee n).eval q =
      2 * (descPochhammer ℚ n).eval q := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)] at hmul; linarith
  simpa [eval_comp] using hsimp

/-- Difference equation for Changhee polynomials over any commutative $\mathbb{Q}$-algebra $R$:
$Ch_n(x + 1) + Ch_n(x) = 2 x^{\underline{n}}$. -/
theorem Polynomial.aeval_changhee_add_one_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    aeval (x + 1) (Polynomial.changhee n) + aeval x (Polynomial.changhee n) =
      2 * (descPochhammer R n).eval x := by
  simpa [aeval_comp, map_ofNat, aeval_descPochhammer_rat] using
    congr_arg (aeval x) (Polynomial.changhee_comp_X_add_one_add n)

/-- Stirling expansion of Changhee polynomials in terms of Euler polynomials over any commutative
$\mathbb{Q}$-algebra $R$: $Ch_m(x) = \sum_{n=0}^{m} s(m, n)\, E_n(x)$. -/
theorem Polynomial.aeval_changhee_eq_sum_signedStirlingFirst_euler {R : Type*} [CommRing R]
    [Algebra ℚ R] (m : ℕ) (x : R) :
    aeval x (Polynomial.changhee m) =
      ∑ n ∈ range (m + 1), (Nat.signedStirlingFirst m n : R) * aeval x (Polynomial.euler n) := by
  have hcoeff := congr_arg (PowerSeries.coeff m) (PowerSeries.subst_eulerPoly_log x)
  rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.log] at hcoeff
  have hsupp : Function.support
      (fun n ↦ PowerSeries.coeff n (PowerSeries.eulerPoly x) •
        PowerSeries.coeff m ((PowerSeries.log R) ^ n)) ⊆ (range (m + 1) : Set ℕ) := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, mem_range, Nat.lt_succ_iff]
    by_contra hlt; push Not at hlt; apply hn
    rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingFirstPow, Nat.signedStirlingFirst_eq_zero_of_lt hlt,
      Int.cast_zero, zero_div, map_zero, smul_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hcoeff
  rw [← PowerSeries.factorial_mul_coeff_changheePoly x m, ← hcoeff, Finset.mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingFirstPow, PowerSeries.coeff_eulerPoly, smul_eq_mul, smul_eq_mul,
    Algebra.smul_def]
  have hscalar :
      (m.factorial : R) * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ((n.factorial : R) *
        algebraMap ℚ R ((Nat.signedStirlingFirst m n : ℚ) / (m.factorial : ℚ)))) =
      (Nat.signedStirlingFirst m n : R) := by
    rw [← map_natCast (algebraMap ℚ R) m.factorial, ← map_natCast (algebraMap ℚ R) n.factorial,
      ← map_mul, ← map_mul, ← map_mul, ← map_intCast (algebraMap ℚ R)]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  rw [← hscalar]; ring

/-- Polynomial Stirling expansion $Ch_m(X) = \sum_{n=0}^{m} s(m, n)\, E_n(X)$ in $\mathbb{Q}[X]$. -/
theorem Polynomial.changhee_eq_sum_signedStirlingFirst_euler (m : ℕ) :
    Polynomial.changhee m =
      ∑ n ∈ range (m + 1), (Nat.signedStirlingFirst m n : ℚ) • Polynomial.euler n := by
  apply Polynomial.funext; intro q
  simpa [eval_finsetSum, eval_smul] using
    Polynomial.aeval_changhee_eq_sum_signedStirlingFirst_euler (R := ℚ) m q

/-- Real Stirling expansion $Ch_m(x) = \sum_{n=0}^{m} s(m, n)\, E_n(x)$ for `changheeFun` and
`eulerFun`. -/
theorem changheeFun_eq_sum_signedStirlingFirst_eulerFun (m : ℕ) (x : ℝ) :
    changheeFun m x =
      ∑ n ∈ range (m + 1), (Nat.signedStirlingFirst m n : ℝ) * eulerFun n x := by
  simpa [changheeFun_def, eulerFun_def] using
    Polynomial.aeval_changhee_eq_sum_signedStirlingFirst_euler (R := ℝ) m x

/-- Inverse Stirling expansion of Euler polynomials in terms of Changhee polynomials in
$\mathbb{Q}[X]$: $E_n(X) = \sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{m} Ch_m(X)$. -/
theorem Polynomial.euler_eq_sum_stirlingSecond_changhee (n : ℕ) :
    Polynomial.euler n =
      ∑ m ∈ range (n + 1), (Nat.stirlingSecond n m : ℚ) • Polynomial.changhee m := by
  have hinv := (Nat.stirling_inversion_iff Polynomial.changhee Polynomial.euler).mpr fun m ↦ by
    rw [Polynomial.changhee_eq_sum_signedStirlingFirst_euler m]
    exact sum_congr rfl fun k _ ↦ by rw [← Int.cast_smul_eq_zsmul ℚ]
  simpa [natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ] using hinv n

/-- Inverse Stirling expansion of Euler polynomials over any commutative $\mathbb{Q}$-algebra $R$:
$E_n(x) = \sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{m} Ch_m(x)$. -/
theorem Polynomial.aeval_euler_eq_sum_stirlingSecond_changhee {R : Type*} [CommRing R]
    [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval x (Polynomial.euler n) =
      ∑ m ∈ range (n + 1), (Nat.stirlingSecond n m : R) * aeval x (Polynomial.changhee m) := by
  simpa [map_sum, Algebra.smul_def, map_natCast] using
    congr_arg (aeval x) (Polynomial.euler_eq_sum_stirlingSecond_changhee n)

/-- Real inverse Stirling expansion
$E_n(x) = \sum_{m=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{m} Ch_m(x)$ for `eulerFun` and `changheeFun`. -/
theorem eulerFun_eq_sum_stirlingSecond_changheeFun (n : ℕ) (x : ℝ) :
    eulerFun n x =
      ∑ m ∈ range (n + 1), (Nat.stirlingSecond n m : ℝ) * changheeFun m x := by
  simpa [eulerFun_def, changheeFun_def] using
    Polynomial.aeval_euler_eq_sum_stirlingSecond_changhee (R := ℝ) n x

end PolynomialBridges

/-! ### Convergent complex and real analytic generating functions -/

section AnalyticChanghee

open Complex Topology
open scoped ENNReal

/-- The complex exponential generating kernel of the Changhee polynomials,
$K_{Ch}(x, z) = \frac{2}{2 + z} (1 + z)^x$. -/
noncomputable def changheeGenKernel (x z : ℂ) : ℂ := 2 / (2 + z) * (1 + z) ^ x

/-- Definitional formula for `changheeGenKernel`. -/
theorem changheeGenKernel_def (x z : ℂ) :
    changheeGenKernel x z = 2 / (2 + z) * (1 + z) ^ x := rfl

/-- At $z = 0$, the complex Changhee generating kernel evaluates to $1$. -/
@[simp, grind =]
theorem changheeGenKernel_zero (x : ℂ) : changheeGenKernel x 0 = 1 := by
  rw [changheeGenKernel_def, add_zero, add_zero, div_self two_ne_zero, one_mul, Complex.one_cpow]

/-- The real exponential generating function of the Changhee polynomials,
$G_{Ch}(x, t) = \frac{2}{2 + t} (1 + t)^x$. -/
noncomputable def changheeGenFun (x t : ℝ) : ℝ := 2 / (2 + t) * (1 + t) ^ x

/-- Definitional formula for `changheeGenFun`. -/
theorem changheeGenFun_def (x t : ℝ) : changheeGenFun x t = 2 / (2 + t) * (1 + t) ^ x := rfl

/-- At $t = 0$, the real Changhee generating function evaluates to $1$. -/
@[simp, grind =]
theorem changheeGenFun_zero (x : ℝ) : changheeGenFun x 0 = 1 := by
  rw [changheeGenFun_def, add_zero, add_zero, div_self two_ne_zero, one_mul, Real.one_rpow]

private lemma two_div_two_add_hasFPowerSeriesOnBall_zero :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ (2 : ℂ) / (2 + z))
      (.ofScalars ℂ fun n ↦ (-1 / 2 : ℂ) ^ n) 0 1 := by
  have h := Complex.one_div_sub_hasFPowerSeriesOnBall_zero (z := (-2 : ℂ)) (by norm_num)
  have h1 : HasFPowerSeriesOnBall (fun z : ℂ ↦ (2 : ℂ) / (2 + z))
      ((-2 : ℂ) • FormalMultilinearSeries.ofScalars ℂ (fun n ↦ ((-2 : ℂ) ^ (n + 1))⁻¹))
      0 ‖(-2 : ℂ)‖ₑ := by
    refine (h.const_smul (c := (-2 : ℂ))).congr fun z _ ↦ ?_
    change (-2 : ℂ) * (1 / (-2 - z)) = 2 / (2 + z)
    by_cases hz : 2 + z = 0
    · have hzm : -2 - z = 0 := by linear_combination -hz
      simp [hz, hzm]
    · have hzm : -2 - z ≠ 0 := fun h0 ↦ hz (by linear_combination -h0)
      field_simp [hz, hzm]; ring
  have hnorm : (1 : ℝ≥0∞) ≤ ‖(-2 : ℂ)‖ₑ := by
    rw [eNorm_neg, ← ofReal_norm, Complex.norm_ofNat, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hser : (-2 : ℂ) • FormalMultilinearSeries.ofScalars ℂ (fun n ↦ ((-2 : ℂ) ^ (n + 1))⁻¹) =
      FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (-1 / 2 : ℂ) ^ n) := by
    rw [← FormalMultilinearSeries.ofScalars_smul]; congr 1; ext n
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0), one_mul,
      ← inv_pow]
    congr 1; norm_num
  rw [hser] at h1; exact h1.mono one_pos hnorm

private lemma taylorSeries_changheeGenKernel_zero (x : ℂ) :
    TauCeti.taylorSeries (changheeGenKernel x) 0 = PowerSeries.changheePoly x := by
  have h1 := two_div_two_add_hasFPowerSeriesOnBall_zero
  have h2 := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := x)
  change TauCeti.taylorSeries ((fun z : ℂ ↦ (2 : ℂ) / (2 + z)) * (fun z : ℂ ↦ (1 + z) ^ x)) 0 = _
  rw [TauCeti.taylorSeries_mul h1.analyticAt h2.analyticAt,
    PowerSeries.changheePoly_eq_rescale_mul_binomial]
  congr 1
  · ext n
    rw [h1.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      PowerSeries.coeff_rescale, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk, Nat.choose_zero_right, Nat.cast_one, mul_one, eq_ratCast]
    push_cast; rfl
  · ext n
    rw [h2.hasFPowerSeriesAt.coeff_taylorSeries, _root_.binomialSeries,
      FormalMultilinearSeries.coeff_ofScalars, PowerSeries.binomialSeries_coeff, smul_eq_mul,
      mul_one]

/-- Complex convergent Taylor series of `changheeGenKernel x` on the open unit disk
$\|z\| < 1$: $\sum_{n=0}^{\infty} Ch_n(x) \frac{z^n}{n!} = \frac{2}{2 + z}(1 + z)^x$. -/
theorem hasSum_aeval_changhee_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (Polynomial.changhee n) * z ^ n / (n.factorial : ℂ))
      (changheeGenKernel x z) := by
  have hdiff : DifferentiableOn ℂ (changheeGenKernel x) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw2 : (2 : ℂ) + w ≠ 0 := fun h0 ↦ by
      have hweq : w = -2 := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)
      rw [hweq, norm_neg, Complex.norm_ofNat] at hw_norm; linarith
    have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ (2 : ℂ) / (2 + u)) w :=
      (differentiableAt_const 2).fun_div ((differentiableAt_const 2).add differentiableAt_id) hw2
    have hd2 : DifferentiableAt ℂ (fun u : ℂ ↦ (1 + u) ^ x) w :=
      ((differentiableAt_const 1).add differentiableAt_id).cpow_const
        (Complex.mem_slitPlane_of_norm_lt_one hw_norm)
    exact (hd1.mul hd2).differentiableWithinAt
  have ha : AnalyticAt ℂ (changheeGenKernel x) 0 :=
    two_div_two_add_hasFPowerSeriesOnBall_zero.analyticAt.mul
      (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := x)).analyticAt
  refine (Complex.hasSum_taylorSeries_on_ball hdiff (mem_ball_zero_iff.mpr hz)).congr_fun
    fun n ↦ ?_
  have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n (changheeGenKernel x) 0 =
      PowerSeries.coeff n (TauCeti.taylorSeries (changheeGenKernel x) 0) := by
    rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff,
    taylorSeries_changheeGenKernel_zero x, PowerSeries.coeff_changheePoly, Algebra.smul_def,
    eq_ratCast]
  push_cast; ring

/-- Complex power-series representation of `changheeGenKernel x` on the open unit disk of radius
$1$ centered at $0$. -/
theorem hasFPowerSeriesOnBall_changheeGenKernel_zero (x : ℂ) :
    HasFPowerSeriesOnBall (changheeGenKernel x)
      (.ofScalars ℂ fun n ↦ Polynomial.aeval x (Polynomial.changhee n) / (n.factorial : ℂ))
      0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    fun n ↦ Polynomial.aeval x (Polynomial.changhee n) / (n.factorial : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]; exact_mod_cast hr
    have hnorm := (hasSum_aeval_changhee_mul_pow_div_factorial x
      hr_norm).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg, Complex.norm_natCast, norm_div,
      Complex.norm_natCast]; ring
  refine ⟨hrad, one_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : ‖y‖ < 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hy
  exact (hasSum_aeval_changhee_mul_pow_div_factorial x hy_lt).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_div_right_comm]

/-- Real convergent Taylor series of `changheeGenFun x` on $(-1, 1)$:
$\sum_{n=0}^{\infty} Ch_n(x) \frac{t^n}{n!} = \frac{2}{2 + t}(1 + t)^x$. -/
theorem hasSum_changheeFun_mul_pow_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ changheeFun n x * t ^ n / (n.factorial : ℝ)) (changheeGenFun x t) := by
  have hC := hasSum_aeval_changhee_mul_pow_div_factorial (x : ℂ) (z := (t : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht)
  have hpos : 0 ≤ 1 + t := by linarith [(abs_lt.mp ht).1]
  have hval : Complex.reCLM (changheeGenKernel (x : ℂ) (t : ℂ)) = changheeGenFun x t := by
    have hc : changheeGenKernel (x : ℂ) (t : ℂ) = ((changheeGenFun x t : ℝ) : ℂ) := by
      rw [changheeGenKernel_def, changheeGenFun_def, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_cpow hpos]; push_cast; rfl
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  rw [← hval]
  refine (Complex.reCLM.hasSum hC).congr_fun fun n ↦ ?_
  have hc : Polynomial.aeval (x : ℂ) (Polynomial.changhee n) * (t : ℂ) ^ n / (n.factorial : ℂ) =
      (((changheeFun n x * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
    rw [← ofReal_changheeFun_eq_aeval]; push_cast; rfl
  rw [hc, Complex.reCLM_apply, Complex.ofReal_re]

/-- `tsum` evaluation of the real Changhee polynomial exponential generating series on $(-1, 1)$:
$\sum_{n=0}^{\infty} Ch_n(x) \frac{t^n}{n!} = \frac{2}{2 + t}(1 + t)^x$. -/
theorem tsum_changheeFun_mul_pow_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, changheeFun n x * t ^ n / (n.factorial : ℝ)) = changheeGenFun x t :=
  (hasSum_changheeFun_mul_pow_div_factorial x ht).tsum_eq

/-- Real power-series expansion of `changheeGenFun x` on the open unit interval $(-1, 1)$. -/
theorem hasFPowerSeriesOnBall_changheeGenFun_zero (x : ℝ) :
    HasFPowerSeriesOnBall (changheeGenFun x)
      (.ofScalars ℝ fun n ↦ changheeFun n x / (n.factorial : ℝ)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun n ↦ changheeFun n x / (n.factorial : ℝ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_abs : |(r : ℝ)| < 1 := by rw [abs_of_nonneg r.coe_nonneg]; exact_mod_cast hr
    have hnorm := (hasSum_changheeFun_mul_pow_div_factorial x
      hr_abs).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow, norm_div,
      Real.norm_eq_abs (r : ℝ), abs_of_nonneg r.coe_nonneg]; ring
  refine ⟨hrad, one_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : |y| < 1 := by
    rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hy
  exact (hasSum_changheeFun_mul_pow_div_factorial x hy_lt).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_div_right_comm]

/-- Local real power-series expansion of `changheeGenFun x` at $0$. -/
theorem hasFPowerSeriesAt_changheeGenFun_zero (x : ℝ) :
    HasFPowerSeriesAt (changheeGenFun x)
      (.ofScalars ℝ fun n ↦ changheeFun n x / (n.factorial : ℝ)) 0 :=
  (hasFPowerSeriesOnBall_changheeGenFun_zero x).hasFPowerSeriesAt

/-- For every $x \in \mathbb{R}$, `changheeGenFun x` is real analytic at $0$. -/
theorem analyticAt_changheeGenFun_zero (x : ℝ) : AnalyticAt ℝ (changheeGenFun x) 0 :=
  (hasFPowerSeriesAt_changheeGenFun_zero x).analyticAt

/-- At $t = 0$, the $n$-th real derivative of `changheeGenFun x` equals `changheeFun n x`. -/
theorem iteratedDeriv_changheeGenFun_zero (n : ℕ) (x : ℝ) :
    iteratedDeriv n (changheeGenFun x) 0 = changheeFun n x := by
  have hfac := (hasFPowerSeriesOnBall_changheeGenFun_zero x).factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  rw [← hfac, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Real Euler--logarithmic identity
$\frac{2}{2 + t}(1 + t)^x = \frac{2}{e^{\log(1 + t)} + 1} e^{x \log(1 + t)}$ for $t > -1$. -/
theorem changheeGenFun_eq_euler_log (x : ℝ) {t : ℝ} (ht : -1 < t) :
    changheeGenFun x t =
      2 / (Real.exp (Real.log (1 + t)) + 1) * Real.exp (x * Real.log (1 + t)) := by
  have hpos : 0 < 1 + t := by linarith
  rw [changheeGenFun_def, Real.exp_log hpos, Real.rpow_def_of_pos hpos, mul_comm x]; ring

/-- Convergent real Euler--logarithmic substitution series on $t > -1$ with
$\lvert \log(1 + t) \rvert < \pi$:
$\sum_{n=0}^{\infty} E_n(x) \frac{(\log(1 + t))^n}{n!} = \frac{2}{2 + t}(1 + t)^x$. -/
theorem hasSum_eulerFun_mul_log_pow_div_factorial (x : ℝ) {t : ℝ} (ht : -1 < t)
    (hlog : |Real.log (1 + t)| < Real.pi) :
    HasSum (fun n : ℕ ↦ eulerFun n x * Real.log (1 + t) ^ n / (n.factorial : ℝ))
      (changheeGenFun x t) := by
  rw [changheeGenFun_eq_euler_log x ht]
  exact hasSum_eulerFun_mul_pow_div_factorial x hlog

/-- Real exponential substitution identity
$G_{Ch}(x, e^t - 1) = \frac{2}{e^t + 1} e^{x t}$ for every $x, t \in \mathbb{R}$. -/
theorem changheeGenFun_exp_sub_one (x t : ℝ) :
    changheeGenFun x (Real.exp t - 1) = 2 / (Real.exp t + 1) * Real.exp (x * t) := by
  rw [changheeGenFun_def, show 1 + (Real.exp t - 1) = Real.exp t by ring,
    show 2 + (Real.exp t - 1) = Real.exp t + 1 by ring, Real.rpow_def_of_pos (Real.exp_pos t),
    Real.log_exp, mul_comm t x]

/-- Convergent real Changhee exponential substitution series whenever $\lvert e^t - 1 \rvert < 1$:
$\sum_{m=0}^{\infty} Ch_m(x) \frac{(e^t - 1)^m}{m!} = \frac{2}{e^t + 1} e^{x t}$. -/
theorem hasSum_changheeFun_mul_exp_sub_one_pow_div_factorial (x : ℝ) {t : ℝ}
    (ht : |Real.exp t - 1| < 1) :
    HasSum (fun m : ℕ ↦ changheeFun m x * (Real.exp t - 1) ^ m / (m.factorial : ℝ))
      (2 / (Real.exp t + 1) * Real.exp (x * t)) := by
  rw [← changheeGenFun_exp_sub_one x t]
  exact hasSum_changheeFun_mul_pow_div_factorial x ht

/-- Active-domain witness for `hasSum_changheeFun_mul_pow_div_factorial` at $x = 0$ and $t = 1/2$
($\lvert 1/2 \rvert < 1$): $\sum_{n=0}^{\infty} \frac{Ch_n(0)}{2^n n!} = \frac{4}{5}$. -/
theorem hasSum_changheeFun_zero_half_div_factorial :
    HasSum (fun n : ℕ ↦ changheeFun n 0 * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) (4 / 5 : ℝ) := by
  have h := hasSum_changheeFun_mul_pow_div_factorial 0 (t := (1 / 2 : ℝ)) (by norm_num)
  have hval : changheeGenFun 0 (1 / 2 : ℝ) = 4 / 5 := by
    rw [changheeGenFun_def, Real.rpow_zero]; norm_num
  rwa [hval] at h

end AnalyticChanghee
