module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial

/-!
# Euler and Dilcher Binomial Convolutions for Bernoulli and Euler Polynomials

This module develops Euler's quadratic differential identity and binomial convolution for classical
Bernoulli numbers, together with Dilcher's binomial convolution identities for Bernoulli and Euler
polynomials over arbitrary commutative $\mathbb{Q}$-algebras and over $\mathbb{R}$, following:
* the differential-algebraic identity $B(X)^2 = (1 - X) B(X) - X B'(X)$ for
  `bernoulliPowerSeries` in $R\llbracket X \rrbracket$ and Euler's Bernoulli number convolution
  $\sum_{j=0}^n \binom{n}{j} B_j B_{n-j} = -n B_{n-1} - (n - 1) B_n$;
* the Bernoulli polynomial exponential generating power series `PowerSeries.bernoulliPoly`, its
  factorization $B(X) \exp(z X)$, and Dilcher's Bernoulli polynomial convolution
  $\sum_{j=0}^n \binom{n}{j} B_j(v) B_{n-j}(w) = n(v + w - 1) B_{n-1}(v + w) - (n - 1) B_n(v + w)$
  for $n \ge 1$;
* the shifted Euler polynomial `Polynomial.eulerShift` in $R[X]$ and Dilcher's Euler polynomial
  convolution $\sum_{j=0}^n \binom{n}{j} E_j(v) E_{n-j}(w) = 2(1 - w - v) E_n(v + w) +
  2 E_{n+1}(v + w)$ for all $n \in \mathbb{N}$.

## Main declarations

- `PowerSeries.bernoulliPowerSeries_sq`, `Bernoulli.sum_choose_bernoulli_mul_bernoulli`: quadratic
  differential relation for `bernoulliPowerSeries` and Euler's Bernoulli number convolution
- `PowerSeries.bernoulliPoly`, `PowerSeries.bernoulliPoly_eq_mul_exp`: exponential generating
  power series of Bernoulli polynomials and exponential factorization in $R\llbracket X \rrbracket$
- `Polynomial.sum_choose_aeval_bernoulli_mul_eq_sum_conv`, `Polynomial.dilcher_bernoulli_at_zero`,
  `Polynomial.aeval_dilcher_bernoulli_convolution`, `bernoulliFun_dilcher_convolution`: Dilcher's
  Bernoulli polynomial convolution over commutative $\mathbb{Q}$-algebras and on $\mathbb{R}$
- `Polynomial.eulerShift`, `Polynomial.dilcher_euler_poly_eq`,
  `Polynomial.aeval_dilcher_euler_convolution`, `eulerFun_dilcher_convolution`: shifted Euler
  polynomials and Dilcher's Euler polynomial convolution over commutative $\mathbb{Q}$-algebras
  and on $\mathbb{R}$

## References

* Bibekananda Maji, Tithi Sarkar, *Zeros of Ramanujan-type Polynomials*, arXiv:2306.10283 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section BernoulliPowerSeriesAndNumberConvolution

open Finset Nat

/-- In $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$, the Bernoulli
exponential generating power series satisfies
$B(X)^2 = (1 - X) B(X) - X B'(X)$. -/
theorem PowerSeries.bernoulliPowerSeries_sq (R : Type*) [CommRing R] [Algebra ℚ R] :
    bernoulliPowerSeries R * bernoulliPowerSeries R =
      (1 - PowerSeries.X) * bernoulliPowerSeries R -
        PowerSeries.X * PowerSeries.derivative (bernoulliPowerSeries R) := by
  have h1 := bernoulliPowerSeries_mul_exp_sub_one R
  have hderiv := congr_arg (PowerSeries.derivative (R := R)) h1
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_exp, Derivation.map_one_eq_zero,
    sub_zero, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul] at hderiv
  linear_combination (norm := ring)
    bernoulliPowerSeries R * hderiv -
    (PowerSeries.derivative (bernoulliPowerSeries R) + bernoulliPowerSeries R) * h1

/-- Euler's Bernoulli number convolution: for every $n \in \mathbb{N}$,
$\sum_{j=0}^n \binom{n}{j} B_j B_{n-j} = -n B_{n-1} - (n - 1) B_n$. -/
theorem Bernoulli.sum_choose_bernoulli_mul_bernoulli (n : ℕ) :
    (∑ j ∈ range (n + 1), (n.choose j : ℚ) * bernoulli j * bernoulli (n - j)) =
      -(n : ℚ) * bernoulli (n - 1) - ((n : ℚ) - 1) * bernoulli n := by
  have hcoeff := congr_arg (PowerSeries.coeff n) (PowerSeries.bernoulliPowerSeries_sq ℚ)
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, bernoulliPowerSeries, PowerSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
    have hfacn : (n ! : ℚ) ≠ 0 := mod_cast n.factorial_ne_zero
    have h_lhs : (∑ j ∈ range (n + 2), ((n + 1).choose j : ℚ) * bernoulli j *
        bernoulli (n + 1 - j)) = ((n + 1)! : ℚ) * ∑ j ∈ range (n + 1).succ,
        bernoulli j / (j ! : ℚ) * (bernoulli (n + 1 - j) / ((n + 1 - j)! : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_choose ℚ (mem_range_succ_iff.mp hj)]
      ring
    have hfac_succ : ((n + 1)! : ℚ) = ((n + 1 : ℕ) : ℚ) * (n ! : ℚ) := by
      exact_mod_cast Nat.factorial_succ n
    rw [h_lhs, hcoeff, Nat.add_sub_cancel, hfac_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hfacn]; ring

end BernoulliPowerSeriesAndNumberConvolution

section DilcherBernoulliConvolution

open Finset Nat Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace PowerSeries

/-- The exponential generating power series $\sum_{n=0}^\infty B_n(z) \frac{X^n}{n!} \in
R\llbracket X \rrbracket$ of the Bernoulli polynomials evaluated at $z \in R$. -/
noncomputable def bernoulliPoly (z : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n ! : ℚ)) * Polynomial.aeval z (Polynomial.bernoulli n)

/-- Definitional formula for `PowerSeries.bernoulliPoly`. -/
theorem bernoulliPoly_def (z : R) :
    bernoulliPoly z =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n ! : ℚ)) * Polynomial.aeval z (Polynomial.bernoulli n) := rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.bernoulliPoly z` yields $B_n(z) / n!$. -/
@[simp, grind =]
theorem coeff_bernoulliPoly (z : R) (n : ℕ) :
    PowerSeries.coeff n (bernoulliPoly z) =
      algebraMap ℚ R (1 / (n ! : ℚ)) * Polynomial.aeval z (Polynomial.bernoulli n) :=
  PowerSeries.coeff_mk _ _

/-- Exponential factorization of `PowerSeries.bernoulliPoly` in $R\llbracket X \rrbracket$:
$\sum_{n=0}^\infty B_n(z) \frac{X^n}{n!} = B(X) \exp(z X)$. -/
theorem bernoulliPoly_eq_mul_exp (z : R) :
    bernoulliPoly z = bernoulliPowerSeries R * PowerSeries.rescale z (PowerSeries.exp R) := by
  have hgen : bernoulliPoly z * (PowerSeries.exp R - 1) =
      PowerSeries.X * PowerSeries.rescale z (PowerSeries.exp R) := by
    convert Polynomial.bernoulli_generating_function z using 2
    ext n
    simp [Algebra.smul_def]
  rw [← PowerSeries.X_mul_inj]
  linear_combination bernoulliPowerSeries R * hgen -
    bernoulliPoly z * bernoulliPowerSeries_mul_exp_sub_one R

end PowerSeries

namespace Polynomial

/-- Expansion of the binomial convolution of Bernoulli polynomials in terms of the Bernoulli number
convolutions over any commutative $\mathbb{Q}$-algebra $R$:
$\sum_{j=0}^n \binom{n}{j} B_j(v) B_{n-j}(w) =
\sum_{k=0}^n \binom{n}{k} \bigl(\sum_{j=0}^k \binom{k}{j} B_j B_{k-j}\bigr) (v + w)^{n-k}$. -/
theorem sum_choose_aeval_bernoulli_mul_eq_sum_conv (n : ℕ) (v w : R) :
    ∑ j ∈ range (n + 1),
        (n.choose j : R) * aeval v (Polynomial.bernoulli j) *
          aeval w (Polynomial.bernoulli (n - j)) =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) *
          (∑ j ∈ range (k + 1),
            (k.choose j : R) * algebraMap ℚ R (_root_.bernoulli j) *
              algebraMap ℚ R (_root_.bernoulli (k - j))) *
          (v + w) ^ (n - k) := by
  have hps : PowerSeries.bernoulliPoly v * PowerSeries.bernoulliPoly w =
      (bernoulliPowerSeries R * bernoulliPowerSeries R) *
        PowerSeries.rescale (v + w) (PowerSeries.exp R) := by
    rw [PowerSeries.bernoulliPoly_eq_mul_exp, PowerSeries.bernoulliPoly_eq_mul_exp,
      mul_mul_mul_comm, PowerSeries.exp_mul_exp_eq_exp_add]
  have hc := congrArg (fun f ↦ algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n f) hps
  have hch {a b : ℕ} (h : b ≤ a) :
      (a.choose b : R) = algebraMap ℚ R (a ! : ℚ) *
        algebraMap ℚ R (1 / (b ! : ℚ)) * algebraMap ℚ R (1 / ((a - b)! : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, Nat.cast_choose ℚ h]
    congr 1; ring
  have hLHS : algebraMap ℚ R (n ! : ℚ) *
      PowerSeries.coeff n (PowerSeries.bernoulliPoly v * PowerSeries.bernoulliPoly w) =
      ∑ j ∈ range (n + 1), (n.choose j : R) * aeval v (Polynomial.bernoulli j) *
        aeval w (Polynomial.bernoulli (n - j)) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    dsimp only
    rw [PowerSeries.coeff_bernoulliPoly, PowerSeries.coeff_bernoulliPoly,
      hch (mem_range_succ_iff.mp hj)]
    ring
  have hRHS : algebraMap ℚ R (n ! : ℚ) * PowerSeries.coeff n
      ((bernoulliPowerSeries R * bernoulliPowerSeries R) *
        PowerSeries.rescale (v + w) (PowerSeries.exp R)) =
      ∑ k ∈ range (n + 1), (n.choose k : R) *
        (∑ j ∈ range (k + 1), (k.choose j : R) * algebraMap ℚ R (_root_.bernoulli j) *
          algebraMap ℚ R (_root_.bernoulli (k - j))) * (v + w) ^ (n - k) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hch (mem_range_succ_iff.mp hk)]
    have hinner : algebraMap ℚ R (1 / (k ! : ℚ)) *
        (∑ j ∈ range (k + 1), (k.choose j : R) * algebraMap ℚ R (_root_.bernoulli j) *
          algebraMap ℚ R (_root_.bernoulli (k - j))) =
        ∑ j ∈ range (k + 1), PowerSeries.coeff j (bernoulliPowerSeries R) *
          PowerSeries.coeff (k - j) (bernoulliPowerSeries R) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [bernoulliPowerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      rw [Nat.cast_choose ℚ (mem_range_succ_iff.mp hj)]
      field_simp
    rw [← hinner]; ring
  rw [← hLHS, ← hRHS, hc]

/-- Closed-form evaluation of the weighted Bernoulli-number convolution sum over any commutative
$\mathbb{Q}$-algebra $R$: for $n \ge 1$ and $s \in R$,
$\sum_{k=0}^n \binom{n}{k} \bigl(\sum_{j=0}^k \binom{k}{j} B_j B_{k-j}\bigr) s^{n-k} =
n(s - 1) B_{n-1}(s) - (n - 1) B_n(s)$. -/
theorem dilcher_bernoulli_at_zero {n : ℕ} (hn : 1 ≤ n) (s : R) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) *
          (∑ j ∈ range (k + 1),
            (k.choose j : R) * algebraMap ℚ R (_root_.bernoulli j) *
              algebraMap ℚ R (_root_.bernoulli (k - j))) *
          s ^ (n - k) =
      (n : R) * (s - 1) * aeval s (Polynomial.bernoulli (n - 1)) -
        ((n : R) - 1) * aeval s (Polynomial.bernoulli n) := by
  have hconv : ∀ k : ℕ, (n.choose k : R) *
      (∑ j ∈ range (k + 1),
        (k.choose j : R) * algebraMap ℚ R (_root_.bernoulli j) *
          algebraMap ℚ R (_root_.bernoulli (k - j))) * s ^ (n - k) =
      (n.choose k : R) * (1 - (k : R)) * algebraMap ℚ R (_root_.bernoulli k) * s ^ (n - k) -
        (n.choose k : R) * (k : R) * algebraMap ℚ R (_root_.bernoulli (k - 1)) * s ^ (n - k) := by
    intro k
    have hk := congr_arg (algebraMap ℚ R) (Bernoulli.sum_choose_bernoulli_mul_bernoulli k)
    simp only [map_sum, map_mul, map_sub, map_neg, map_natCast, map_one] at hk
    rw [hk]; ring
  simp_rw [hconv, sum_sub_distrib]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel]
  have hBs : ∀ d : ℕ, aeval s (Polynomial.bernoulli d) =
      ∑ k ∈ range (d + 1),
        (d.choose k : R) * algebraMap ℚ R (_root_.bernoulli k) * s ^ (d - k) := fun d ↦ by
    rw [Polynomial.bernoulli, map_sum]
    exact sum_congr rfl fun k _ ↦ by rw [aeval_monomial, map_mul, map_natCast]; ring
  have h1 : ∑ k ∈ range (m + 1 + 1),
      ((m + 1).choose k : R) * (1 - (k : R)) * algebraMap ℚ R (_root_.bernoulli k) *
        s ^ (m + 1 - k) =
      ((m + 1 : ℕ) : R) * s * aeval s (Polynomial.bernoulli m) -
        (((m + 1 : ℕ) : R) - 1) * aeval s (Polynomial.bernoulli (m + 1)) := by
    have hsplit : ∀ k ∈ range (m + 1 + 1),
        ((m + 1).choose k : R) * (1 - (k : R)) * algebraMap ℚ R (_root_.bernoulli k) *
          s ^ (m + 1 - k) =
        ((m + 1).choose k : R) * (((m + 1 : ℕ) : R) - (k : R)) *
          algebraMap ℚ R (_root_.bernoulli k) * s ^ (m + 1 - k) -
        (((m + 1 : ℕ) : R) - 1) *
          (((m + 1).choose k : R) * algebraMap ℚ R (_root_.bernoulli k) *
            s ^ (m + 1 - k)) := fun _ _ ↦ by push_cast; ring
    rw [sum_congr rfl hsplit, sum_sub_distrib, ← Finset.mul_sum, ← hBs (m + 1)]
    congr 1
    rw [sum_range_succ]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    rw [hBs m, Finset.mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch : ((m + 1).choose k : R) * (((m + 1 : ℕ) : R) - (k : R)) =
        ((m + 1 : ℕ) : R) * (m.choose k : R) := by
      have hcast := congr_arg (Nat.cast (R := R))
        ((Nat.choose_mul_succ_eq m k).symm.trans (mul_comm _ _))
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ m + 1)] at hcast
    rw [hch, (by omega : m + 1 - k = (m - k) + 1), pow_succ]; ring
  have h2 : ∑ k ∈ range (m + 1 + 1),
      ((m + 1).choose k : R) * (k : R) * algebraMap ℚ R (_root_.bernoulli (k - 1)) *
        s ^ (m + 1 - k) =
      ((m + 1 : ℕ) : R) * aeval s (Polynomial.bernoulli m) := by
    rw [sum_range_succ' _ (m + 1)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [hBs m, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hch : ((m + 1).choose (k + 1) : R) * ((k + 1 : ℕ) : R) =
        ((m + 1 : ℕ) : R) * (m.choose k : R) := by
      have hcast := congr_arg (Nat.cast (R := R)) (Nat.add_one_mul_choose_eq m k).symm
      rwa [Nat.cast_mul, Nat.cast_mul] at hcast
    rw [Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, hch]; ring
  rw [h1, h2]; ring

/-- Dilcher's Bernoulli polynomial convolution over any commutative $\mathbb{Q}$-algebra $R$:
for $n \ge 1$ and $v, w \in R$,
$\sum_{j=0}^n \binom{n}{j} B_j(v) B_{n-j}(w) =
n(v + w - 1) B_{n-1}(v + w) - (n - 1) B_n(v + w)$. -/
theorem aeval_dilcher_bernoulli_convolution {n : ℕ} (hn : 1 ≤ n) (v w : R) :
    ∑ j ∈ range (n + 1),
        (n.choose j : R) * aeval v (Polynomial.bernoulli j) *
          aeval w (Polynomial.bernoulli (n - j)) =
      (n : R) * (v + w - 1) * aeval (v + w) (Polynomial.bernoulli (n - 1)) -
        ((n : R) - 1) * aeval (v + w) (Polynomial.bernoulli n) := by
  rw [sum_choose_aeval_bernoulli_mul_eq_sum_conv, dilcher_bernoulli_at_zero hn]

end Polynomial

/-- Dilcher's Bernoulli polynomial convolution on $\mathbb{R}$ (`bernoulliFun`): for $n \ge 1$ and
$v, w \in \mathbb{R}$,
$\sum_{j=0}^n \binom{n}{j} B_j(v) B_{n-j}(w) =
n(v + w - 1) B_{n-1}(v + w) - (n - 1) B_n(v + w)$. -/
theorem bernoulliFun_dilcher_convolution {n : ℕ} (hn : 1 ≤ n) (v w : ℝ) :
    ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * bernoulliFun j v * bernoulliFun (n - j) w =
      (n : ℝ) * (v + w - 1) * bernoulliFun (n - 1) (v + w) -
        ((n : ℝ) - 1) * bernoulliFun n (v + w) := by
  simp_rw [bernoulliFun_eq_aeval]
  exact Polynomial.aeval_dilcher_bernoulli_convolution hn v w

end DilcherBernoulliConvolution

section DilcherEulerConvolution

open Finset Nat Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The shifted Euler polynomial $E_n(X + w) \in R[X]$ of degree $n \in \mathbb{N}$ and shift
parameter $w \in R$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def eulerShift (n : ℕ) (w : R) : R[X] :=
  ((Polynomial.euler n).map (algebraMap ℚ R)).comp (X + C w)

/-- Definitional formula for `Polynomial.eulerShift`. -/
theorem eulerShift_def (n : ℕ) (w : R) :
    eulerShift n w = ((Polynomial.euler n).map (algebraMap ℚ R)).comp (X + C w) := rfl

/-- Evaluating `Polynomial.eulerShift n w` at $v \in R$ yields $E_n(v + w)$ in $R$. -/
@[simp, grind =]
theorem eval_eulerShift (n : ℕ) (w v : R) :
    (eulerShift n w).eval v = aeval (v + w) (Polynomial.euler n) := by
  simp [eulerShift, eval_comp, eval_map_algebraMap]

/-- At degree $0$, `Polynomial.eulerShift 0 w` is identically $1$ in $R[X]$. -/
@[simp, grind =]
theorem eulerShift_zero (w : R) : eulerShift 0 w = 1 := by
  simp [eulerShift, Polynomial.euler_zero]

/-- Formal derivative of `Polynomial.eulerShift`:
$\frac{\mathrm{d}}{\mathrm{d}X} E_{n+1}(X + w) = (n + 1) E_n(X + w)$ in $R[X]$. -/
theorem derivative_eulerShift_add_one (n : ℕ) (w : R) :
    (eulerShift (n + 1) w).derivative = C ((n + 1 : ℕ) : R) * eulerShift n w := by
  rw [eulerShift_def, eulerShift_def, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, derivative_map, Polynomial.derivative_euler_add_one, ← Nat.cast_add_one,
    Polynomial.map_mul, Polynomial.map_natCast, mul_comp, natCast_comp, C_eq_natCast]

/-- Endpoint sum identity for `Polynomial.eulerShift`:
$E_n(1 + w) + E_n(w) = 2 w^n$ in $R$. -/
theorem eval_one_add_eval_zero_eulerShift (n : ℕ) (w : R) :
    (eulerShift n w).eval 1 + (eulerShift n w).eval 0 = 2 * w ^ n := by
  rw [eval_eulerShift, eval_eulerShift, zero_add, add_comm 1 w]
  exact Polynomial.aeval_euler_add_one_add n w

/-- Dilcher's polynomial Euler convolution identity in $R[X]$ over any commutative
$\mathbb{Q}$-algebra $R$: for all $n \in \mathbb{N}$ and $w \in R$,
$\sum_{j=0}^n \binom{n}{j} E_{n-j}(w) E_j(X) =
\bigl(2(1 - w) - 2 X\bigr) E_n(X + w) + 2 E_{n+1}(X + w)$. -/
theorem dilcher_euler_poly_eq (n : ℕ) (w : R) :
    ∑ j ∈ range (n + 1),
        C ((n.choose j : R) * aeval w (Polynomial.euler (n - j))) * eulerShift j 0 =
      (C (2 * (1 - w)) - C 2 * X) * eulerShift n w + C 2 * eulerShift (n + 1) w := by
  induction n with
  | zero =>
    have hE1 : eulerShift 1 w = X + C w - C (algebraMap ℚ R (1 / 2 : ℚ)) := by
      rw [eulerShift_def, Polynomial.euler_one, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, sub_comp, X_comp, C_comp]
    rw [range_one, sum_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Polynomial.euler_zero, map_one,
      mul_one, eulerShift_zero, zero_add, hE1, C_mul, C_sub, C_ofNat]
    have h2 : (2 : R[X]) * C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
      rw [← C_ofNat, ← C_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    linear_combination h2
  | succ n ih =>
    have h_uniq {P Q : R[X]} (hd : P.derivative = Q.derivative)
        (h10 : P.eval 1 + P.eval 0 = Q.eval 1 + Q.eval 0) : P = Q := by
      rw [← sub_eq_zero]
      have hC : P - Q = C ((P - Q).coeff 0) := by
        ext k; cases k with
        | zero => simp
        | succ m =>
          have hdm : (P - Q).coeff (m + 1) * ((m : R) + 1) = 0 := by
            rw [← coeff_derivative, derivative_sub, hd, sub_self, coeff_zero]
          have hinv : ((m : R) + 1) * algebraMap ℚ R (1 / ((m : ℚ) + 1)) = 1 := by
            rw [← map_natCast (algebraMap ℚ R) m, ← map_one (algebraMap ℚ R), ← map_add, ← map_mul,
              mul_one_div_cancel (by positivity : (m : ℚ) + 1 ≠ 0), map_one]
          rw [coeff_C_succ, ← mul_one ((P - Q).coeff (m + 1)), ← hinv, ← mul_assoc, hdm, zero_mul]
      have hev : (P - Q).eval 1 + (P - Q).eval 0 = 0 := by
        simp only [eval_sub]; linear_combination h10
      rw [hC, eval_C, eval_C] at hev
      have h2 : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
        rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
      have hc0 : (P - Q).coeff 0 = 0 := by
        calc (P - Q).coeff 0
          _ = (algebraMap ℚ R (1 / 2 : ℚ) * (2 : R)) * (P - Q).coeff 0 := by rw [h2, one_mul]
          _ = algebraMap ℚ R (1 / 2 : ℚ) * ((P - Q).coeff 0 + (P - Q).coeff 0) := by ring
          _ = 0 := by rw [hev, mul_zero]
      rw [hC, hc0, map_zero]
    apply h_uniq
    · rw [derivative_sum, sum_range_succ' _ (n + 1), eulerShift_zero, mul_one,
        derivative_C, add_zero, derivative_add, derivative_mul, derivative_sub, derivative_C,
        derivative_C_mul, derivative_X, mul_one, zero_sub, derivative_C_mul,
        derivative_eulerShift_add_one (n + 1) w, derivative_eulerShift_add_one n w]
      trans C ((n + 1 : ℕ) : R) * ∑ j ∈ range (n + 1),
          C ((n.choose j : R) * aeval w (Polynomial.euler (n - j))) * eulerShift j 0
      · rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [derivative_C_mul, derivative_eulerShift_add_one, Nat.succ_sub_succ_eq_sub,
          ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
        congr 2
        have hch : ((n + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R) =
            ((n + 1 : ℕ) : R) * (n.choose j : R) := by
          have hcast := congr_arg (Nat.cast (R := R)) (Nat.add_one_mul_choose_eq n j).symm
          rwa [Nat.cast_mul, Nat.cast_mul] at hcast
        linear_combination aeval w (Polynomial.euler (n - j)) * hch
      · rw [ih]; simp only [Nat.cast_add, Nat.cast_one, C_add, C_1]; ring
    · rw [eval_finsetSum, eval_finsetSum, ← sum_add_distrib, sum_range_succ' _ (n + 1)]
      have htail : ∑ k ∈ range (n + 1),
          ((C (((n + 1).choose (k + 1) : R) * aeval w (Polynomial.euler (n + 1 - (k + 1)))) *
            eulerShift (k + 1) 0).eval 1 +
          (C (((n + 1).choose (k + 1) : R) * aeval w (Polynomial.euler (n + 1 - (k + 1)))) *
            eulerShift (k + 1) 0).eval 0) = 0 :=
        sum_eq_zero fun k _ ↦ by
          rw [eval_mul, eval_C, eval_mul, eval_C, ← mul_add,
            eval_one_add_eval_zero_eulerShift (k + 1) 0, zero_pow (Nat.succ_ne_zero k),
            mul_zero, mul_zero]
      rw [htail, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        eval_mul, eval_C, eval_mul, eval_C, ← mul_add,
        eval_one_add_eval_zero_eulerShift 0 0, pow_zero, mul_one]
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, mul_one, mul_zero, sub_zero]
      have hd1 := eval_one_add_eval_zero_eulerShift (n + 1) w
      have hd2 := eval_one_add_eval_zero_eulerShift (n + 1 + 1) w
      have heval0 : (eulerShift (n + 1) w).eval 0 =
          aeval w (Polynomial.euler (n + 1)) := by simp [eval_eulerShift]
      rw [pow_succ w (n + 1)] at hd2
      linear_combination (2 * w) * hd1 - 2 * hd2 - 2 * heval0

/-- Dilcher's Euler polynomial convolution over any commutative $\mathbb{Q}$-algebra $R$:
for all $n \in \mathbb{N}$ and $v, w \in R$,
$\sum_{j=0}^n \binom{n}{j} E_j(v) E_{n-j}(w) =
2(1 - w - v) E_n(v + w) + 2 E_{n+1}(v + w)$. -/
theorem aeval_dilcher_euler_convolution (n : ℕ) (v w : R) :
    ∑ j ∈ range (n + 1),
        (n.choose j : R) * aeval v (Polynomial.euler j) *
          aeval w (Polynomial.euler (n - j)) =
      2 * (1 - w - v) * aeval (v + w) (Polynomial.euler n) +
        2 * aeval (v + w) (Polynomial.euler (n + 1)) := by
  have h := congr_arg (fun P : R[X] ↦ P.eval v) (dilcher_euler_poly_eq n w)
  simp only [eval_finsetSum, eval_mul, eval_add, eval_sub, eval_C, eval_X,
    eval_eulerShift, add_zero] at h
  trans ∑ j ∈ range (n + 1),
      ((n.choose j : R) * aeval w (Polynomial.euler (n - j))) * aeval v (Polynomial.euler j)
  · exact sum_congr rfl fun _ _ ↦ by ring
  · rw [h]; ring

end Polynomial

/-- Dilcher's Euler polynomial convolution on $\mathbb{R}$ (`eulerFun`): for all $n \in \mathbb{N}$
and $v, w \in \mathbb{R}$,
$\sum_{j=0}^n \binom{n}{j} E_j(v) E_{n-j}(w) =
2(1 - w - v) E_n(v + w) + 2 E_{n+1}(v + w)$. -/
theorem eulerFun_dilcher_convolution (n : ℕ) (v w : ℝ) :
    ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * eulerFun j v * eulerFun (n - j) w =
      2 * (1 - w - v) * eulerFun n (v + w) + 2 * eulerFun (n + 1) (v + w) := by
  simp_rw [eulerFun_def]
  exact Polynomial.aeval_dilcher_euler_convolution n v w

end DilcherEulerConvolution
