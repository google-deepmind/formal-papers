module

public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.NumberTheory.ZetaValues

/-!
# Euler Polynomials, Umbral Evaluation Functionals, and Power-Sum Identities

This module develops linear umbral evaluation functionals on polynomial rings over commutative
$\mathbb{Q}$-algebras, Gessel's umbral shift formula, generalized Faulhaber and Z.-H. Sun
arithmetic-progression power sums, Appell addition and duplication identities for Bernoulli
polynomials, and the algebraic and real theory of classical Euler polynomials and Euler numbers,
following:
* $R$-linear Bernoulli and uniform umbral evaluation functionals `Polynomial.bernoulliUmbralEval`
  ($X^n \mapsto B_n$) and `Polynomial.uniformUmbralEval` ($X^n \mapsto \frac{1}{n + 1}$), together
  with the unit-interval integral representation on $\mathbb{R}[X]$;
* Gessel's umbral shift identity, generalized Faulhaber power sums over commutative
  $\mathbb{Q}$-algebras, and Z.-H. Sun's arithmetic-progression power-sum formula
  `Bernoulli.sum_filter_modEq_pow`;
* Appell translation, monomial expansion, real/complex evaluation bridges, low-degree formulas, and
  duplication identities for `Polynomial.bernoulli` and `bernoulliFun`;
* classical Euler polynomials `Polynomial.euler`, real Euler polynomial functions `eulerFun`, and
  classical Euler numbers `eulerNumber`, including their difference equation, formal derivative,
  reflection symmetry, Appell addition formula, endpoint values, odd-index vanishing, and explicit
  low-degree evaluations.

## Main declarations

- `Polynomial.bernoulliUmbralEval`, `Polynomial.uniformUmbralEval`: $R$-linear Bernoulli and
  uniform umbral evaluation functionals on $R[X]$ over any commutative $\mathbb{Q}$-algebra $R$
- `Polynomial.bernoulliUmbralEval_comp_C_add_natCast_add_X`, `Polynomial.sum_range_add_pow`,
  `Bernoulli.sum_filter_modEq_pow`: Gessel's iterated umbral shift, generalized Faulhaber power
  sums, and Z.-H. Sun's arithmetic-progression power-sum formula
- `Polynomial.aeval_bernoulli_add`, `bernoulliFun_add`, `bernoulliFun_duplication`,
  `ofReal_bernoulliFun_eq_aeval`: Appell translation, duplication, and complex evaluation bridge
  for Bernoulli polynomials
- `Polynomial.euler`, `eulerFun`, `eulerNumber`: classical Euler polynomials $E_n(X) \in
  \mathbb{Q}[X]$, real evaluations $E_n(x)$, and classical Euler numbers $E_n = 2^n E_n(1/2)$
- `Polynomial.euler_comp_X_add_one_add`, `Polynomial.derivative_euler_add_one`,
  `Polynomial.euler_comp_one_sub_X`, `Polynomial.aeval_euler_add`,
  `eulerNumber_two_mul_add_one`: defining difference equation, formal derivative, reflection
  symmetry, Appell addition formula, and odd-index vanishing for Euler polynomials and numbers

## References

* Serkan Araci, Mehmet Acikgoz, Erdoğan Şen, *Some New Identities of Genocchi Numbers and
  Polynomials involving Bernoulli and Euler polynomials*, arXiv:1209.0628 (2012) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

namespace Polynomial

section UmbralEval

open Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $R$-linear Bernoulli umbral evaluation functional $\mathcal{L}_B : R[X] \to R$ over a
commutative $\mathbb{Q}$-algebra $R$, sending each basis monomial $X^n$ to $B_n$ in $R$. -/
noncomputable def bernoulliUmbralEval : R[X] →ₗ[R] R :=
  Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton R R (algebraMap ℚ R (_root_.bernoulli n))

/-- Definitional expansion of `Polynomial.bernoulliUmbralEval` via `Polynomial.lsum`. -/
theorem bernoulliUmbralEval_def :
    bernoulliUmbralEval (R := R) =
      Polynomial.lsum fun n : ℕ ↦
        LinearMap.toSpanSingleton R R (algebraMap ℚ R (_root_.bernoulli n)) := rfl

/-- Evaluating `Polynomial.bernoulliUmbralEval` on $c X^n$ yields $c B_n$ in $R$. -/
@[simp, grind =]
theorem bernoulliUmbralEval_monomial (n : ℕ) (c : R) :
    bernoulliUmbralEval (monomial n c) = c * algebraMap ℚ R (_root_.bernoulli n) := by
  simp [bernoulliUmbralEval, smul_eq_mul]

/-- Evaluating `Polynomial.bernoulliUmbralEval` on $X^n \in R[X]$ yields $B_n$ in $R$. -/
@[simp, grind =]
theorem bernoulliUmbralEval_X_pow (n : ℕ) :
    bernoulliUmbralEval (X ^ n : R[X]) = algebraMap ℚ R (_root_.bernoulli n) := by
  rw [← monomial_one_right_eq_X_pow, bernoulliUmbralEval_monomial, one_mul]

/-- Evaluating `Polynomial.bernoulliUmbralEval` on $X \in R[X]$ yields $B_1 = -1/2$ in $R$. -/
@[simp, grind =]
theorem bernoulliUmbralEval_X : bernoulliUmbralEval (X : R[X]) = algebraMap ℚ R (-1 / 2) := by
  simpa [neg_div] using bernoulliUmbralEval_X_pow (R := R) 1

/-- Evaluating `Polynomial.bernoulliUmbralEval` on a constant polynomial $C(c)$ returns $c$. -/
@[simp, grind =]
theorem bernoulliUmbralEval_C (c : R) : bernoulliUmbralEval (C c) = c := by
  rw [← monomial_zero_left, bernoulliUmbralEval_monomial, _root_.bernoulli_zero, map_one, mul_one]

/-- Evaluating `Polynomial.bernoulliUmbralEval` on $1 \in R[X]$ returns $1 \in R$. -/
@[simp, grind =]
theorem bernoulliUmbralEval_one : bernoulliUmbralEval (1 : R[X]) = 1 := bernoulliUmbralEval_C 1

/-- Evaluating `Polynomial.bernoulliUmbralEval` on $(z + X)^n \in R[X]$ yields $B_n(z)$ in $R$. -/
@[simp, grind =]
theorem bernoulliUmbralEval_C_add_X_pow (z : R) (n : ℕ) :
    bernoulliUmbralEval ((C z + X) ^ n) = aeval z (Polynomial.bernoulli n) := by
  rw [add_pow, map_sum, Polynomial.bernoulli_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_pow, ← C_eq_natCast, mul_right_comm, ← C_mul, C_mul_X_pow_eq_monomial,
    bernoulliUmbralEval_monomial, aeval_monomial]
  simp only [map_mul, map_natCast]; ring

/-- Evaluating `Polynomial.bernoulliUmbralEval` on $(X + z)^n \in R[X]$ yields $B_n(z)$ in $R$. -/
@[simp, grind =]
theorem bernoulliUmbralEval_X_add_C_pow (z : R) (n : ℕ) :
    bernoulliUmbralEval ((X + C z) ^ n) = aeval z (Polynomial.bernoulli n) := by
  rw [add_comm X (C z), bernoulliUmbralEval_C_add_X_pow]

/-- The $R$-linear uniform umbral evaluation functional $\mathcal{L}_U : R[X] \to R$ over a
commutative $\mathbb{Q}$-algebra $R$, sending each basis monomial $X^n$ to $\frac{1}{n + 1}$. -/
noncomputable def uniformUmbralEval : R[X] →ₗ[R] R :=
  Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton R R (algebraMap ℚ R (1 / (n + 1 : ℚ)))

/-- Definitional expansion of `Polynomial.uniformUmbralEval` via `Polynomial.lsum`. -/
theorem uniformUmbralEval_def :
    uniformUmbralEval (R := R) =
      Polynomial.lsum fun n : ℕ ↦
        LinearMap.toSpanSingleton R R (algebraMap ℚ R (1 / (n + 1 : ℚ))) := rfl

/-- Evaluating `Polynomial.uniformUmbralEval` on $c X^n$ yields $\frac{c}{n + 1}$ in $R$. -/
@[simp, grind =]
theorem uniformUmbralEval_monomial (n : ℕ) (c : R) :
    uniformUmbralEval (monomial n c) = c * algebraMap ℚ R (1 / (n + 1 : ℚ)) := by
  simp [uniformUmbralEval, smul_eq_mul]

/-- Evaluating `Polynomial.uniformUmbralEval` on $X^n \in R[X]$ yields $\frac{1}{n + 1}$ in $R$. -/
@[simp, grind =]
theorem uniformUmbralEval_X_pow (n : ℕ) :
    uniformUmbralEval (X ^ n : R[X]) = algebraMap ℚ R (1 / (n + 1 : ℚ)) := by
  rw [← monomial_one_right_eq_X_pow, uniformUmbralEval_monomial, one_mul]

/-- Evaluating `Polynomial.uniformUmbralEval` on $X \in R[X]$ yields $1 / 2$ in $R$. -/
@[simp, grind =]
theorem uniformUmbralEval_X : uniformUmbralEval (X : R[X]) = algebraMap ℚ R (1 / 2) := by
  simpa [one_add_one_eq_two] using uniformUmbralEval_X_pow (R := R) 1

/-- Evaluating `Polynomial.uniformUmbralEval` on a constant polynomial $C(c)$ returns $c$. -/
@[simp, grind =]
theorem uniformUmbralEval_C (c : R) : uniformUmbralEval (C c) = c := by
  rw [← monomial_zero_left, uniformUmbralEval_monomial]; simp

/-- Evaluating `Polynomial.uniformUmbralEval` on $1 \in R[X]$ returns $1 \in R$. -/
@[simp, grind =]
theorem uniformUmbralEval_one : uniformUmbralEval (1 : R[X]) = 1 := uniformUmbralEval_C 1

/-- Gessel's unit umbral shift identity: for any commutative $\mathbb{Q}$-algebra $R$, polynomial
$f \in R[X]$, and $z \in R$, $\mathcal{L}_B(f(z + 1 + X)) = \mathcal{L}_B(f(z + X)) + f'(z)$. -/
theorem bernoulliUmbralEval_comp_C_add_one_add_X (f : R[X]) (z : R) :
    bernoulliUmbralEval (f.comp (C z + 1 + X)) =
      bernoulliUmbralEval (f.comp (C z + X)) + f.derivative.eval z := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, map_add, eval_add, hp, hq]; ring
  | monomial n c =>
    simp only [monomial_comp, ← C_1, ← map_add, ← smul_eq_C_mul, LinearMap.map_smul,
      bernoulliUmbralEval_C_add_X_pow, derivative_monomial, eval_monomial, smul_eq_mul]
    have hshift := congr_arg (Polynomial.aeval z) (Polynomial.bernoulli_comp_one_add_X n)
    rw [Polynomial.aeval_comp] at hshift
    simp only [map_add, map_one, aeval_X, map_nsmul, map_pow, add_comm (1 : R) z] at hshift
    rw [hshift]; ring

/-- Iterated Gessel umbral shift identity: for any commutative $\mathbb{Q}$-algebra $R$,
$f \in R[X]$, $z \in R$, and $d \in \mathbb{N}$,
$\mathcal{L}_B(f(z + d + X)) = \mathcal{L}_B(f(z + X)) + \sum_{r=0}^{d-1} f'(z + r)$. -/
theorem bernoulliUmbralEval_comp_C_add_natCast_add_X (f : R[X]) (z : R) (d : ℕ) :
    bernoulliUmbralEval (f.comp (C z + (d : R[X]) + X)) =
      bernoulliUmbralEval (f.comp (C z + X)) + ∑ r ∈ range d, f.derivative.eval (z + r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hcast : (C z + ((d + 1 : ℕ) : R[X]) + X) = C (z + (d : R)) + 1 + X := by
      rw [map_add, C_eq_natCast, Nat.cast_add, Nat.cast_one]; ring
    have hcast' : C (z + (d : R)) + X = C z + (d : R[X]) + X := by rw [map_add, C_eq_natCast]
    rw [hcast, bernoulliUmbralEval_comp_C_add_one_add_X, hcast', ih, sum_range_succ, add_assoc]

/-- Generalized Faulhaber power-sum difference identity: for any commutative $\mathbb{Q}$-algebra
$R$, $d, p \in \mathbb{N}$, and $z \in R$,
$(p + 1) \sum_{r=0}^{d-1} (z + r)^p = B_{p+1}(d + z) - B_{p+1}(z)$. -/
theorem sum_range_add_pow_eq_bernoulli_sub (d p : ℕ) (z : R) :
    (p + 1 : R) * (∑ r ∈ range d, (z + (r : R)) ^ p) =
      aeval ((d : R) + z) (Polynomial.bernoulli (p + 1)) -
        aeval z (Polynomial.bernoulli (p + 1)) := by
  have h := bernoulliUmbralEval_comp_C_add_natCast_add_X (X ^ (p + 1) : R[X]) z d
  simp only [X_pow_comp, ← C_eq_natCast, ← map_add, bernoulliUmbralEval_C_add_X_pow,
    derivative_X_pow, eval_mul, eval_C, eval_X_pow, ← Finset.mul_sum] at h
  rw [add_comm (d : R) z, h]; push_cast; ring

/-- Generalized Faulhaber power-sum formula: for any commutative $\mathbb{Q}$-algebra $R$,
$d, p \in \mathbb{N}$, and $z \in R$,
$\sum_{r=0}^{d-1} (z + r)^p = \frac{1}{p + 1}\bigl(B_{p+1}(d + z) - B_{p+1}(z)\bigr)$. -/
theorem sum_range_add_pow (d p : ℕ) (z : R) :
    (∑ r ∈ range d, (z + (r : R)) ^ p) =
      algebraMap ℚ R (1 / (p + 1 : ℚ)) *
        (aeval ((d : R) + z) (Polynomial.bernoulli (p + 1)) -
          aeval z (Polynomial.bernoulli (p + 1))) := by
  rw [← sum_range_add_pow_eq_bernoulli_sub d p z, ← mul_assoc]
  have hp : (p + 1 : ℚ) ≠ 0 := by positivity
  have h1 : algebraMap ℚ R (1 / (p + 1 : ℚ)) * (p + 1 : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) p, ← map_one (algebraMap ℚ R), ← map_add, ← map_mul,
      one_div_mul_cancel hp, map_one]
  rw [h1, one_mul]

/-- Appell binomial addition formula for Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$: $B_n(x + y) = \sum_{j=0}^n \binom{n}{j} B_j(x) y^{n-j}$. -/
theorem aeval_bernoulli_add (n : ℕ) (x y : R) :
    aeval (x + y) (Polynomial.bernoulli n) =
      ∑ j ∈ range (n + 1), (n.choose j : R) * aeval x (Polynomial.bernoulli j) * y ^ (n - j) := by
  rw [← bernoulliUmbralEval_C_add_X_pow]
  have h : (C (x + y) + X : R[X]) = (C x + X) + C y := by rw [map_add]; ring
  rw [h, add_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : (C x + X : R[X]) ^ j * C y ^ (n - j) * (n.choose j : R[X]) =
      ((n.choose j : R) * y ^ (n - j)) • (C x + X : R[X]) ^ j := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, map_natCast, map_pow]; ring
  rw [hterm, LinearMap.map_smul, bernoulliUmbralEval_C_add_X_pow, smul_eq_mul]; ring

end UmbralEval

section UniformIntegral

/-- For every real polynomial $P \in \mathbb{R}[X]$, the uniform umbral evaluation agrees with the
unit-interval integral $\int_0^1 P(u)\,\mathrm{d}u$. -/
theorem uniformUmbralEval_eq_intervalIntegral (P : ℝ[X]) :
    uniformUmbralEval P = ∫ u in (0 : ℝ)..1, P.eval u := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← intervalIntegral.integral_add
      (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)]
    simp only [eval_add]
  | monomial n c =>
    rw [uniformUmbralEval_monomial]
    simp only [eval_monomial, intervalIntegral.integral_const_mul, integral_pow, eq_ratCast]
    push_cast; ring

/-- For every real polynomial $P \in \mathbb{R}[X]$ and $x \in \mathbb{R}$, the uniform umbral
evaluation of $P(x + X)$ equals $\int_0^1 P(x + u)\,\mathrm{d}u$. -/
theorem uniformUmbralEval_comp_C_add_X_eq_intervalIntegral (P : ℝ[X]) (x : ℝ) :
    uniformUmbralEval (P.comp (C x + X)) = ∫ u in (0 : ℝ)..1, P.eval (x + u) := by
  rw [uniformUmbralEval_eq_intervalIntegral]
  exact intervalIntegral.integral_congr fun u _ ↦ by simp [eval_comp]

end UniformIntegral

end Polynomial

section BernoulliRealAndComplex

open Finset Polynomial

/-- Real Bernoulli polynomial evaluation `bernoulliFun k t` agrees with the $\mathbb{R}$-algebra
evaluation of `Polynomial.bernoulli k` at $t \in \mathbb{R}$. -/
theorem bernoulliFun_eq_aeval (k : ℕ) (t : ℝ) :
    bernoulliFun k t = Polynomial.aeval t (Polynomial.bernoulli k) := by
  rw [bernoulliFun, Polynomial.eval_map_algebraMap]

/-- Complex cast of `bernoulliFun k x` at $x \in \mathbb{R}$ agrees with the $\mathbb{C}$-algebra
evaluation of `Polynomial.bernoulli k` at $(x : \mathbb{C})$. -/
theorem ofReal_bernoulliFun_eq_aeval (k : ℕ) (x : ℝ) :
    (bernoulliFun k x : ℂ) = Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k) := by
  rw [bernoulliFun_eq_aeval]
  simpa using Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℚ) (ψ := Complex.ofRealHom)
    (Subsingleton.elim _ _) (Polynomial.bernoulli k) x

/-- Explicit formula for the cubic real Bernoulli polynomial:
$B_3(t) = t^3 - \frac{3}{2} t^2 + \frac{1}{2} t$. -/
theorem bernoulliFun_three (t : ℝ) : bernoulliFun 3 t = t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t := by
  rw [bernoulliFun_eq_aeval, Polynomial.bernoulli_def]
  simp [sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one]
  ring

/-- Explicit formula for the quartic real Bernoulli polynomial:
$B_4(t) = t^4 - 2 t^3 + t^2 - \frac{1}{30}$. -/
theorem bernoulliFun_four (t : ℝ) : bernoulliFun 4 t = t ^ 4 - 2 * t ^ 3 + t ^ 2 - 1 / 30 := by
  rw [bernoulliFun_eq_aeval, Polynomial.bernoulli_def]
  simp [sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one, Nat.choose_succ_succ]
  ring

/-- Appell binomial shift identity for `bernoulliFun` on $\mathbb{R}$: for all $k \in \mathbb{N}$
and $t, s \in \mathbb{R}$, $B_k(t + s) = \sum_{j=0}^k \binom{k}{j} s^{k-j} B_j(t)$. -/
theorem bernoulliFun_add (k : ℕ) (t s : ℝ) :
    bernoulliFun k (t + s) =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * s ^ (k - j) * bernoulliFun j t := by
  rw [bernoulliFun_eq_aeval, Polynomial.aeval_bernoulli_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← bernoulliFun_eq_aeval]; ring

/-- Monomial expansion of `bernoulliFun` on $\mathbb{R}$: for all $k \in \mathbb{N}$ and
$t \in \mathbb{R}$, $B_k(t) = \sum_{j=0}^k \binom{k}{j} B_j t^{k-j}$. -/
theorem bernoulliFun_eq_sum_bernoulli (k : ℕ) (t : ℝ) :
    bernoulliFun k t =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (_root_.bernoulli j : ℝ) * t ^ (k - j) := by
  have h := bernoulliFun_add k 0 t
  rw [zero_add] at h; rw [h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [bernoulliFun_eval_zero]; ring

/-- Forward difference identity for `bernoulliFun`: for all $k \in \mathbb{N}$ and
$t \in \mathbb{R}$, $B_k(t + 1) = B_k(t) + k t^{k-1}$. -/
theorem bernoulliFun_add_one (k : ℕ) (t : ℝ) :
    bernoulliFun k (t + 1) = bernoulliFun k t + (k : ℝ) * t ^ (k - 1) := by
  have h := congr_arg (Polynomial.aeval t) (Polynomial.bernoulli_comp_one_add_X k)
  simpa [← bernoulliFun_eq_aeval, aeval_comp, nsmul_eq_mul, add_comm (1 : ℝ) t] using h

/-- Duplication identity for `bernoulliFun`: for all $k \in \mathbb{N}$ and $x \in \mathbb{R}$,
$2^k \bigl(B_k(x / 2) + B_k((x + 1) / 2)\bigr) = 2 B_k(x)$. -/
theorem bernoulliFun_duplication (k : ℕ) (x : ℝ) :
    2 ^ k * (bernoulliFun k (x / 2) + bernoulliFun k ((x + 1) / 2)) = 2 * bernoulliFun k x := by
  have h := bernoulliFun_mul k two_ne_zero (x / 2)
  rw [Nat.cast_ofNat] at h
  have h2x : (2 : ℝ) * (x / 2) = x := by ring
  have hsum : (∑ i ∈ range 2, bernoulliFun k (x / 2 + (i : ℝ) / (2 : ℝ))) =
      bernoulliFun k (x / 2) + bernoulliFun k ((x + 1) / 2) := by
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one]
    congr 2; ring
  rw [h2x, hsum] at h; linarith

end BernoulliRealAndComplex

section ArithmeticProgressionPowerSum

open Finset Polynomial

/-- For every integer $a \in \mathbb{Z}$ and positive modulus $m > 0$, the fractional part of
$a / m$ in $\mathbb{Q}$ equals $(a \bmod m) / m$, where $a \bmod m \in \{0, \dots, m - 1\}$ is the
Euclidean remainder. -/
theorem Rat.fract_intCast_div_natCast (a : ℤ) {m : ℕ} (hm : 0 < m) :
    Int.fract ((a : ℚ) / (m : ℚ)) = (((a % (m : ℤ)).toNat : ℕ) : ℚ) / (m : ℚ) := by
  rw [Int.fract_div_intCast_eq_div_intCast_mod]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg a (Int.natCast_ne_zero.mpr hm.ne'))).symm

namespace Bernoulli

/-- Z.-H. Sun's arithmetic-progression power-sum formula: for all $k, p, m \in \mathbb{N}$ with
$m > 0$ and every $r \in \mathbb{Z}$,
$\sum_{0 \le x < p,\, x \equiv r \pmod m} x^k = \frac{m^k}{k + 1}\bigl(
B_{k+1}(\frac{p}{m} + \{\frac{r - p}{m}\}) - B_{k+1}(\{\frac{r}{m}\})\bigr)$. -/
theorem sum_filter_modEq_pow (k p : ℕ) {m : ℕ} (hm : 0 < m) (r : ℤ) :
    (∑ x ∈ (Finset.range p).filter (fun x : ℕ ↦ (x : ℤ) ≡ r [ZMOD (m : ℤ)]), (x : ℚ) ^ k) =
      (m : ℚ) ^ k / ((k : ℚ) + 1) *
        ((Polynomial.bernoulli (k + 1)).eval
            ((p : ℚ) / (m : ℚ) + Int.fract (((r - (p : ℤ) : ℤ) : ℚ) / (m : ℚ))) -
          (Polynomial.bernoulli (k + 1)).eval (Int.fract ((r : ℚ) / (m : ℚ)))) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  set r0 : ℕ := (r % (m : ℤ)).toNat
  set r1 : ℕ := ((r - (p : ℤ)) % (m : ℤ)).toNat
  have hr0_Z : (r0 : ℤ) = r % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r (ne_of_gt hmZ))
  have hr0_lt : r0 < m := Nat.cast_lt.mp (hr0_Z ▸ Int.emod_lt_of_pos r hmZ)
  have hr1_Z : (r1 : ℤ) = (r - (p : ℤ)) % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hmZ))
  have hr1_lt : r1 < m := Nat.cast_lt.mp (hr1_Z ▸ Int.emod_lt_of_pos _ hmZ)
  have h1 := Int.mul_ediv_add_emod r (m : ℤ)
  have h2 := Int.mul_ediv_add_emod (r - (p : ℤ)) (m : ℤ)
  set dZ : ℤ := r / (m : ℤ) - (r - (p : ℤ)) / (m : ℤ)
  have hdZ_eq : (p : ℤ) + (r1 : ℤ) = (m : ℤ) * dZ + (r0 : ℤ) := by dsimp [dZ]; linarith
  set d : ℕ := dZ.toNat
  have hd_Z : (d : ℤ) = dZ := Int.toNat_of_nonneg (by nlinarith)
  have hd_eq : p + r1 = m * d + r0 := by exact_mod_cast (hd_Z.symm ▸ hdZ_eq)
  have hbij : (∑ x ∈ (range p).filter (fun x : ℕ ↦ (x : ℤ) ≡ r [ZMOD (m : ℤ)]), (x : ℚ) ^ k) =
      ∑ j ∈ range d, ((m * j + r0 : ℕ) : ℚ) ^ k := by
    symm
    refine Finset.sum_bij (fun j _ ↦ m * j + r0) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by nlinarith)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_filter, mem_range, Int.ModEq]
      rw [mem_range] at hj
      refine ⟨by nlinarith, ?_⟩
      have hmj : ((m * j + r0 : ℕ) : ℤ) = (r0 : ℤ) + (m : ℤ) * (j : ℤ) := by push_cast; ring
      rw [hmj, Int.add_mul_emod_self_left, hr0_Z, Int.emod_emod]
    · rw [mem_filter, mem_range, Int.ModEq] at hx
      have hx_eq : m * (x / m) + r0 = x := by
        rw [← Nat.cast_injective (by rw [Int.natCast_emod, hx.2, hr0_Z] : ((x % m : ℕ) : ℤ) = r0)]
        exact Nat.div_add_mod x m
      exact ⟨x / m, mem_range.mpr (by nlinarith [hx_eq]), hx_eq⟩
  rw [hbij]
  have hterm : ∀ j : ℕ, ((m * j + r0 : ℕ) : ℚ) ^ k =
      (m : ℚ) ^ k * (Int.fract ((r : ℚ) / (m : ℚ)) + (j : ℚ)) ^ k := fun j ↦ by
    rw [Rat.fract_intCast_div_natCast r hm, ← mul_pow]; congr 1; push_cast
    rw [mul_add, mul_div_cancel₀ (r0 : ℚ) hmQ, add_comm]
  simp_rw [hterm, ← Finset.mul_sum,
    Polynomial.sum_range_add_pow d k (Int.fract ((r : ℚ) / (m : ℚ)))]
  have harg : (d : ℚ) + Int.fract ((r : ℚ) / (m : ℚ)) =
      (p : ℚ) / (m : ℚ) + Int.fract (((r - (p : ℤ) : ℤ) : ℚ) / (m : ℚ)) := by
    rw [Rat.fract_intCast_div_natCast r hm, Rat.fract_intCast_div_natCast (r - (p : ℤ)) hm]
    have hd_Q : (p : ℚ) + (r1 : ℚ) = (m : ℚ) * (d : ℚ) + (r0 : ℚ) := by exact_mod_cast hd_eq
    calc (d : ℚ) + (r0 : ℚ) / (m : ℚ)
      _ = ((m : ℚ) * (d : ℚ) + (r0 : ℚ)) / (m : ℚ) := by rw [add_div, mul_div_cancel_left₀ _ hmQ]
      _ = (p : ℚ) / (m : ℚ) + (r1 : ℚ) / (m : ℚ) := by rw [← hd_Q, add_div]
  rw [harg, aeval_def, aeval_def, Algebra.algebraMap_self, eval₂_id, eval₂_id, RingHom.id_apply]
  ring

end Bernoulli

end ArithmeticProgressionPowerSum

section EulerPolynomialAndNumber

open Finset Polynomial

/-- The $n$-th classical Euler polynomial $E_n(X) \in \mathbb{Q}[X]$, defined via the $(n + 1)$-th
Bernoulli polynomial by
$E_n(X) = \frac{2}{n + 1}\left(B_{n+1}(X) - 2^{n+1} B_{n+1}\!\left(\frac{X}{2}\right)\right)$. -/
noncomputable def Polynomial.euler (n : ℕ) : ℚ[X] :=
  ((2 : ℚ) / (n + 1 : ℚ)) •
    (Polynomial.bernoulli (n + 1) -
      (2 ^ (n + 1) : ℚ) • (Polynomial.bernoulli (n + 1)).comp (C (1 / 2 : ℚ) * X))

/-- Definitional formula for `Polynomial.euler` in terms of `Polynomial.bernoulli`. -/
theorem Polynomial.euler_def (n : ℕ) :
    Polynomial.euler n =
      ((2 : ℚ) / (n + 1 : ℚ)) •
        (Polynomial.bernoulli (n + 1) -
          (2 ^ (n + 1) : ℚ) • (Polynomial.bernoulli (n + 1)).comp (C (1 / 2 : ℚ) * X)) := rfl

/-- Real evaluation $E_n(x) \in \mathbb{R}$ of the $n$-th Euler polynomial at $x \in \mathbb{R}$. -/
noncomputable def eulerFun (n : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.euler n)

/-- Definitional formula for `eulerFun` via `Polynomial.aeval` of `Polynomial.euler`. -/
theorem eulerFun_def (n : ℕ) (x : ℝ) : eulerFun n x = Polynomial.aeval x (Polynomial.euler n) := rfl

/-- The $n$-th classical Euler number $E_n = 2^n E_n(1 / 2) \in \mathbb{Q}$. -/
noncomputable def eulerNumber (n : ℕ) : ℚ := 2 ^ n * (Polynomial.euler n).eval (1 / 2)

/-- Definitional formula for `eulerNumber` as $2^n E_n(1 / 2)$ in $\mathbb{Q}$. -/
theorem eulerNumber_def (n : ℕ) : eulerNumber n = 2 ^ n * (Polynomial.euler n).eval (1 / 2) := rfl

/-- Evaluation of `Polynomial.euler` in any commutative $\mathbb{Q}$-algebra $R$ in terms of
`Polynomial.bernoulli`. -/
theorem Polynomial.aeval_euler {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval x (Polynomial.euler n) =
      algebraMap ℚ R (2 / (n + 1 : ℚ)) *
        (aeval x (Polynomial.bernoulli (n + 1)) -
          (2 : R) ^ (n + 1) *
            aeval (algebraMap ℚ R (1 / 2 : ℚ) * x) (Polynomial.bernoulli (n + 1))) := by
  simp [Polynomial.euler, Algebra.smul_def, aeval_comp, map_ofNat]

/-- Rational evaluation of `Polynomial.euler` in terms of `Polynomial.bernoulli`. -/
theorem Polynomial.eval_euler (n : ℕ) (x : ℚ) :
    (Polynomial.euler n).eval x =
      2 / (n + 1 : ℚ) *
        ((Polynomial.bernoulli (n + 1)).eval x -
          (2 : ℚ) ^ (n + 1) * (Polynomial.bernoulli (n + 1)).eval (x / 2)) := by
  simpa [div_eq_inv_mul] using Polynomial.aeval_euler (R := ℚ) n x

/-- Expression of `eulerFun` on $\mathbb{R}$ in terms of `bernoulliFun`. -/
theorem eulerFun_eq_bernoulliFun (n : ℕ) (x : ℝ) :
    eulerFun n x =
      2 / (n + 1 : ℝ) *
        (bernoulliFun (n + 1) x - 2 ^ (n + 1) * bernoulliFun (n + 1) (x / 2)) := by
  rw [eulerFun, Polynomial.aeval_euler]; simp [bernoulliFun, eval_map_algebraMap, div_eq_inv_mul]

/-- The real cast of `eulerNumber n` equals $2^n E_n(1 / 2)$ evaluated via `eulerFun`. -/
theorem eulerNumber_cast_real (n : ℕ) : (eulerNumber n : ℝ) = 2 ^ n * eulerFun n (1 / 2) := by
  rw [eulerNumber, Polynomial.eval_euler, eulerFun_eq_bernoulliFun]
  have h1 := TauCeti.bernoulliFun_ratCast (n + 1) (1 / 2)
  have h2 := TauCeti.bernoulliFun_ratCast (n + 1) ((1 / 2 : ℚ) / 2)
  push_cast at h1 h2 ⊢; rw [h1, h2]

private lemma eq_of_real_aeval_eq {P Q : ℚ[X]} (h : ∀ x : ℝ, aeval x P = aeval x Q) : P = Q :=
  Polynomial.funext fun q ↦ FaithfulSMul.algebraMap_injective ℚ ℝ <| by
    simpa only [aeval_algebraMap_apply_eq_algebraMap_eval] using h (algebraMap ℚ ℝ q)

/-- Defining difference equation for Euler polynomials on $\mathbb{R}$:
$E_n(x + 1) + E_n(x) = 2 x^n$. -/
theorem eulerFun_add_one_add (n : ℕ) (x : ℝ) : eulerFun n (x + 1) + eulerFun n x = 2 * x ^ n := by
  rw [eulerFun_eq_bernoulliFun, eulerFun_eq_bernoulliFun]
  have hdup1 := bernoulliFun_duplication (n + 1) x
  have hdup2 := bernoulliFun_duplication (n + 1) (x + 1)
  have hshift := bernoulliFun_add_one (n + 1) (x / 2)
  rw [(by ring : (x + 1 + 1) / 2 = x / 2 + 1), hshift] at hdup2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * (x / 2) ^ (n + 1 - 1) =
      2 * ((n : ℝ) + 1) * x ^ n := by
    rw [Nat.add_sub_cancel, div_pow, Nat.cast_add, Nat.cast_one, pow_succ' (2 : ℝ) n]
    field_simp [h2n]
  have hcomb :
      (bernoulliFun (n + 1) (x + 1) - 2 ^ (n + 1) * bernoulliFun (n + 1) ((x + 1) / 2)) +
        (bernoulliFun (n + 1) x - 2 ^ (n + 1) * bernoulliFun (n + 1) (x / 2)) =
      ((n : ℝ) + 1) * x ^ n := by linarith [hdup1, hdup2, hpow]
  rw [← mul_add, hcomb]; field_simp [hn1]

/-- Defining difference equation for Euler polynomials in $\mathbb{Q}[X]$:
$E_n(X + 1) + E_n(X) = 2 X^n$. -/
theorem Polynomial.euler_comp_X_add_one_add (n : ℕ) :
    (Polynomial.euler n).comp (X + 1) + Polynomial.euler n = 2 * X ^ n :=
  eq_of_real_aeval_eq fun x ↦ by
    simpa [eulerFun, aeval_comp, map_ofNat] using eulerFun_add_one_add n x

/-- Defining difference equation for Euler polynomials over any commutative
$\mathbb{Q}$-algebra $R$: $E_n(x + 1) + E_n(x) = 2 x^n$. -/
theorem Polynomial.aeval_euler_add_one_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    aeval (x + 1) (Polynomial.euler n) + aeval x (Polynomial.euler n) = 2 * x ^ n := by
  simpa [aeval_comp, map_ofNat] using
    congr_arg (aeval x) (Polynomial.euler_comp_X_add_one_add n)

/-- Formal derivative identity for Euler polynomials in $\mathbb{Q}[X]$:
$E_{n+1}'(X) = (n + 1) E_n(X)$. -/
theorem Polynomial.derivative_euler_add_one (n : ℕ) :
    (Polynomial.euler (n + 1)).derivative = (n + 1 : ℚ[X]) * Polynomial.euler n := by
  simp only [Polynomial.euler, smul_eq_C_mul]
  rw [derivative_C_mul, derivative_sub, derivative_C_mul, derivative_comp, derivative_C_mul,
    derivative_X, mul_one, Polynomial.derivative_bernoulli_add_one (n + 1), mul_comp, add_comp,
    natCast_comp, one_comp]
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
  have hpow : C ((2 : ℚ) ^ (n + 1 + 1)) * C (1 / 2 : ℚ) = C ((2 : ℚ) ^ (n + 1)) := by
    rw [← C_mul, pow_succ (2 : ℚ) (n + 1)]; congr 1; ring
  have hconst : C (2 / ((n + 1 : ℕ) + 1 : ℚ)) * ((n + 1 : ℕ) + 1 : ℚ[X]) =
      (n + 1 : ℚ[X]) * C (2 / (n + 1 : ℚ)) := by
    rw [(by simp : ((n + 1 : ℕ) + 1 : ℚ[X]) = C ((n : ℚ) + 1 + 1)),
      (by simp : (n + 1 : ℚ[X]) = C ((n : ℚ) + 1)), ← C_mul, ← C_mul, Nat.cast_add, Nat.cast_one]
    congr 1; field_simp [hn1, hn2]
  linear_combination
    (Polynomial.bernoulli (n + 1) -
      C ((2 : ℚ) ^ (n + 1)) * (Polynomial.bernoulli (n + 1)).comp (C (1 / 2 : ℚ) * X)) * hconst -
    C (2 / ((n + 1 : ℕ) + 1 : ℚ)) * ((n + 1 : ℕ) + 1 : ℚ[X]) *
      (Polynomial.bernoulli (n + 1)).comp (C (1 / 2 : ℚ) * X) * hpow

/-- Reflection symmetry of Euler polynomials on $\mathbb{R}$: $E_n(1 - x) = (-1)^n E_n(x)$. -/
theorem eulerFun_one_sub (n : ℕ) (x : ℝ) : eulerFun n (1 - x) = (-1) ^ n * eulerFun n x := by
  rw [eulerFun_eq_bernoulliFun, eulerFun_eq_bernoulliFun]
  have hrefl1 := bernoulliFun_eval_one_sub (k := n + 1) (x := x)
  have hrefl2 := bernoulliFun_eval_one_sub (k := n + 1) (x := x / 2)
  have hdup := bernoulliFun_duplication (n + 1) (1 - x)
  rw [(by ring : (1 - x + 1) / 2 = 1 - x / 2), hrefl2, hrefl1] at hdup
  rw [hrefl1]
  have hpow : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ (-1 : ℝ)]; ring
  rw [hpow] at hdup ⊢
  linear_combination -(2 / (n + 1 : ℝ)) * hdup

/-- Reflection symmetry of Euler polynomials in $\mathbb{Q}[X]$: $E_n(1 - X) = (-1)^n E_n(X)$. -/
theorem Polynomial.euler_comp_one_sub_X (n : ℕ) :
    (Polynomial.euler n).comp (1 - X) = (-1) ^ n * Polynomial.euler n :=
  eq_of_real_aeval_eq fun x ↦ by simpa [eulerFun, aeval_comp] using eulerFun_one_sub n x

/-- Reflection symmetry of Euler polynomials over any commutative $\mathbb{Q}$-algebra $R$:
$E_n(1 - x) = (-1)^n E_n(x)$. -/
theorem Polynomial.aeval_euler_one_sub {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval (1 - x) (Polynomial.euler n) = (-1) ^ n * aeval x (Polynomial.euler n) := by
  simpa [aeval_comp] using congr_arg (aeval x) (Polynomial.euler_comp_one_sub_X n)

/-- Appell binomial addition formula for Euler polynomials over any commutative
$\mathbb{Q}$-algebra $R$: $E_n(x + y) = \sum_{k=0}^n \binom{n}{k} E_k(x) y^{n-k}$. -/
theorem Polynomial.aeval_euler_add {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x y : R) :
    aeval (x + y) (Polynomial.euler n) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * aeval x (Polynomial.euler k) * y ^ (n - k) := by
  have h1 := Polynomial.aeval_euler n (x + y)
  have hb1 := Polynomial.aeval_bernoulli_add (n + 1) x y
  have half_add : algebraMap ℚ R (1 / 2 : ℚ) * (x + y) =
      algebraMap ℚ R (1 / 2 : ℚ) * x + algebraMap ℚ R (1 / 2 : ℚ) * y := mul_add _ _ _
  have hb2 := Polynomial.aeval_bernoulli_add (n + 1) (algebraMap ℚ R (1 / 2 : ℚ) * x)
    (algebraMap ℚ R (1 / 2 : ℚ) * y)
  rw [h1, hb1, half_add, hb2, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, sum_range_succ' _ (n + 1)]
  have hzero : algebraMap ℚ R (2 / (n + 1 : ℚ)) *
      (((n + 1).choose 0 : R) * aeval x (Polynomial.bernoulli 0) * y ^ (n + 1 - 0) -
        (2 : R) ^ (n + 1) * (((n + 1).choose 0 : R) *
          aeval (algebraMap ℚ R (1 / 2) * x) (Polynomial.bernoulli 0) *
          (algebraMap ℚ R (1 / 2) * y) ^ (n + 1 - 0))) = 0 := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Polynomial.bernoulli_zero, map_one,
      Nat.sub_zero, mul_pow, ← mul_assoc]
    have h2 : (2 : R) ^ (n + 1) * algebraMap ℚ R (1 / 2) ^ (n + 1) = 1 := by
      rw [← mul_pow, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    rw [h2, one_mul, sub_self, mul_zero]
  rw [hzero, add_zero]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [Nat.succ_sub_succ_eq_sub, Polynomial.aeval_euler]
  have hpow : (2 : R) ^ (n + 1) * (algebraMap ℚ R (1 / 2) * y) ^ (n - m) =
      (2 : R) ^ (m + 1) * y ^ (n - m) := by
    rw [mul_pow, (by omega : n + 1 = (m + 1) + (n - m)), pow_add (2 : R) (m + 1) (n - m), mul_assoc]
    have h2 : (2 : R) ^ (n - m) * (algebraMap ℚ R (1 / 2) ^ (n - m) * y ^ (n - m)) =
        y ^ (n - m) := by
      rw [← mul_assoc, ← mul_pow, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    rw [h2]
  have hch : algebraMap ℚ R (2 / (n + 1 : ℚ)) * ((n + 1).choose (m + 1) : R) =
      (n.choose m : R) * algebraMap ℚ R (2 / (m + 1 : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R) ((n + 1).choose (m + 1)),
      ← map_natCast (algebraMap ℚ R) (n.choose m), ← map_mul, ← map_mul]
    congr 1
    have hc : ((n + 1).choose (m + 1) : ℚ) * (m + 1 : ℚ) = (n + 1 : ℚ) * (n.choose m : ℚ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n m).symm
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hn1, hm1]; linarith
  linear_combination
    (aeval x (Polynomial.bernoulli (m + 1)) * y ^ (n - m) -
      (2 : R) ^ (m + 1) *
        aeval (algebraMap ℚ R (1 / 2) * x) (Polynomial.bernoulli (m + 1)) * y ^ (n - m)) * hch -
    algebraMap ℚ R (2 / (n + 1 : ℚ)) * ((n + 1).choose (m + 1) : R) *
      aeval (algebraMap ℚ R (1 / 2) * x) (Polynomial.bernoulli (m + 1)) * hpow

/-- Appell translation identity for Euler polynomials in $\mathbb{Q}[X]$: for all $n \in \mathbb{N}$
and $y \in \mathbb{Q}$, $E_n(X + y) = \sum_{k=0}^n \binom{n}{k} y^{n-k} E_k(X)$. -/
theorem Polynomial.euler_comp_X_add_C (n : ℕ) (y : ℚ) :
    (Polynomial.euler n).comp (X + C y) =
      ∑ k ∈ range (n + 1), C ((n.choose k : ℚ) * y ^ (n - k)) * Polynomial.euler k := by
  apply Polynomial.funext; intro x
  have h := Polynomial.aeval_euler_add (R := ℚ) n x y
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, eval_comp, eval_add, eval_X, eval_C,
    eval_finsetSum, eval_mul] at h ⊢
  rw [h]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Appell binomial shift identity for `eulerFun` on $\mathbb{R}$:
$E_n(x + y) = \sum_{k=0}^n \binom{n}{k} E_k(x) y^{n-k}$. -/
theorem eulerFun_add (n : ℕ) (x y : ℝ) :
    eulerFun n (x + y) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * eulerFun k x * y ^ (n - k) :=
  Polynomial.aeval_euler_add n x y

/-- The $0$-th Euler polynomial is identically $1$: $E_0(X) = 1$. -/
@[simp, grind =]
theorem Polynomial.euler_zero : Polynomial.euler 0 = 1 := by
  refine eq_of_real_aeval_eq fun x ↦ ?_
  rw [← eulerFun, eulerFun_eq_bernoulliFun, bernoulliFun_one, bernoulliFun_one]; norm_num; ring

/-- The $1$-st Euler polynomial is $E_1(X) = X - 1 / 2$. -/
@[simp, grind =]
theorem Polynomial.euler_one : Polynomial.euler 1 = X - C (1 / 2 : ℚ) := by
  refine eq_of_real_aeval_eq fun x ↦ ?_
  rw [← eulerFun, eulerFun_eq_bernoulliFun, bernoulliFun_two, bernoulliFun_two]
  simp only [map_sub, aeval_X, aeval_C, eq_ratCast]; norm_num; ring

/-- The $2$-nd Euler polynomial is $E_2(X) = X^2 - X$. -/
@[simp, grind =]
theorem Polynomial.euler_two : Polynomial.euler 2 = X ^ 2 - X := by
  refine eq_of_real_aeval_eq fun x ↦ ?_
  rw [← eulerFun, eulerFun_eq_bernoulliFun, bernoulliFun_three, bernoulliFun_three]
  simp only [map_sub, map_pow, aeval_X]; norm_num; ring

/-- The $3$-rd Euler polynomial is $E_3(X) = X^3 - \frac{3}{2} X^2 + \frac{1}{4}$. -/
@[simp, grind =]
theorem Polynomial.euler_three :
    Polynomial.euler 3 = X ^ 3 - C (3 / 2 : ℚ) * X ^ 2 + C (1 / 4 : ℚ) := by
  refine eq_of_real_aeval_eq fun x ↦ ?_
  rw [← eulerFun, eulerFun_eq_bernoulliFun, bernoulliFun_four, bernoulliFun_four]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]; norm_num; ring

/-- Real evaluation of the $0$-th Euler polynomial: $E_0(x) = 1$. -/
@[simp, grind =]
theorem eulerFun_zero (x : ℝ) : eulerFun 0 x = 1 := by simp [eulerFun]

/-- Real evaluation of the $1$-st Euler polynomial: $E_1(x) = x - 1 / 2$. -/
@[simp, grind =]
theorem eulerFun_one (x : ℝ) : eulerFun 1 x = x - 1 / 2 := by simp [eulerFun]

/-- Real evaluation of the $2$-nd Euler polynomial: $E_2(x) = x^2 - x$. -/
@[simp, grind =]
theorem eulerFun_two (x : ℝ) : eulerFun 2 x = x ^ 2 - x := by simp [eulerFun]

/-- Real evaluation of the $3$-rd Euler polynomial:
$E_3(x) = x^3 - \frac{3}{2} x^2 + \frac{1}{4}$. -/
@[simp, grind =]
theorem eulerFun_three (x : ℝ) : eulerFun 3 x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 4 := by simp [eulerFun]

/-- Endpoint value of `Polynomial.euler` at $0 \in R$ in any commutative $\mathbb{Q}$-algebra $R$:
$E_n(0) = -\frac{2(2^{n+1} - 1)}{n + 1} B_{n+1}$. -/
theorem Polynomial.aeval_euler_zero {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    aeval (0 : R) (Polynomial.euler n) =
      algebraMap ℚ R
        (-(2 * ((2 : ℚ) ^ (n + 1) - 1) / (n + 1 : ℚ)) * _root_.bernoulli (n + 1)) := by
  have hb0 : aeval (0 : R) (Polynomial.bernoulli (n + 1)) =
      algebraMap ℚ R (_root_.bernoulli (n + 1)) := by
    rw [← eval_map_algebraMap, Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero]
  rw [Polynomial.aeval_euler, mul_zero, hb0, ← map_ofNat (algebraMap ℚ R) 2,
    ← map_pow, ← map_mul, ← map_sub, ← map_mul]
  congr 1; ring

/-- Endpoint value of `Polynomial.euler` at $1 \in R$ in any commutative $\mathbb{Q}$-algebra $R$
for $n \ge 1$: $E_n(1) = \frac{2(2^{n+1} - 1)}{n + 1} B_{n+1}$. -/
theorem Polynomial.aeval_euler_one {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    aeval (1 : R) (Polynomial.euler n) =
      algebraMap ℚ R
        ((2 * ((2 : ℚ) ^ (n + 1) - 1) / (n + 1 : ℚ)) * _root_.bernoulli (n + 1)) := by
  have hdiff := Polynomial.aeval_euler_add_one_add n (0 : R)
  rw [zero_add, zero_pow (by omega), mul_zero, add_eq_zero_iff_eq_neg] at hdiff
  rw [hdiff, Polynomial.aeval_euler_zero, ← map_neg]; congr 1; ring

/-- The $0$-th classical Euler number is $E_0 = 1$. -/
@[simp, grind =]
theorem eulerNumber_zero : eulerNumber 0 = 1 := by simp [eulerNumber]

/-- Every odd-indexed classical Euler number vanishes: $E_{2m+1} = 0$. -/
@[simp, grind =]
theorem eulerNumber_two_mul_add_one (m : ℕ) : eulerNumber (2 * m + 1) = 0 := by
  have href := Polynomial.aeval_euler_one_sub (2 * m + 1) (1 / 2 : ℚ)
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul,
    aeval_def, Algebra.algebraMap_self, eval₂_id] at href
  have h0 : (Polynomial.euler (2 * m + 1)).eval (1 / 2 : ℚ) = 0 := by linarith
  rw [eulerNumber, h0, mul_zero]

/-- If $n$ is odd, then the $n$-th classical Euler number vanishes: $E_n = 0$. -/
theorem eulerNumber_eq_zero_of_odd {n : ℕ} (hn : Odd n) : eulerNumber n = 0 := by
  rcases hn with ⟨m, rfl⟩; exact eulerNumber_two_mul_add_one m

/-- The $1$-st classical Euler number is $E_1 = 0$. -/
@[simp, grind =]
theorem eulerNumber_one : eulerNumber 1 = 0 := eulerNumber_two_mul_add_one 0

/-- The $2$-nd classical Euler number is $E_2 = -1$. -/
@[simp, grind =]
theorem eulerNumber_two : eulerNumber 2 = -1 := by rw [eulerNumber, Polynomial.euler_two]; norm_num

/-- The $3$-rd classical Euler number is $E_3 = 0$. -/
@[simp, grind =]
theorem eulerNumber_three : eulerNumber 3 = 0 := eulerNumber_two_mul_add_one 1

/-- The $4$-th classical Euler number is $E_4 = 5$. -/
@[simp, grind =]
theorem eulerNumber_four : eulerNumber 4 = 5 := by
  have hb5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  rw [eulerNumber, Polynomial.eval_euler, Polynomial.bernoulli_def]
  simp [sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one, hb5, Nat.choose_succ_succ]
  norm_num

end EulerPolynomialAndNumber
