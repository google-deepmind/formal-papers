module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Poly-Bernoulli Numbers and Polynomials

This module develops the algebraic theory of Kaneko's poly-Bernoulli numbers, Arakawa–Kaneko
companion poly-Bernoulli numbers, and their associated polynomial sequences via Stirling numbers
of the second kind and exponential generating power series, establishing boundary evaluations,
reciprocal binomial conversion identities, and the specialization at index $k = 1$ to classical
Bernoulli numbers and Bernoulli polynomials.

## Main declarations

- `Bernoulli.polyBernoulli`: the poly-Bernoulli number $B_n^{(k)} \in \mathbb{Q}$.
- `Bernoulli.polyBernoulliC`: the companion poly-Bernoulli number $C_n^{(k)} \in \mathbb{Q}$.
- `Polynomial.polyBernoulli`: the poly-Bernoulli polynomial $B_n^{(k)}(X) \in \mathbb{Q}[X]$.
- `Polynomial.polyBernoulliC`: the companion poly-Bernoulli polynomial
  $C_n^{(k)}(X) \in \mathbb{Q}[X]$.
- `Bernoulli.polyBernoulliC_eq_sum_polyBernoulli`,
  `Bernoulli.polyBernoulliC_eq_eval_polyBernoulli_neg_one`,
  `Bernoulli.polyBernoulli_eq_sum_polyBernoulliC`,
  `Bernoulli.polyBernoulli_eq_eval_polyBernoulliC_one`: reciprocal binomial conversion identities.
- `Bernoulli.polyBernoulliC_one_left`, `Bernoulli.polyBernoulli_one_left`,
  `Polynomial.polyBernoulliC_one_left`, `Polynomial.polyBernoulli_one_left`: specializations at
  $k = 1$ to `_root_.bernoulli`, `bernoulli'`, and `Polynomial.bernoulli`.
-/

@[expose] public section

open Finset Nat PowerSeries
open scoped Polynomial

namespace Bernoulli

/-- The poly-Bernoulli number
$B_n^{(k)} = \sum_{m=0}^n (-1)^{n-m} \frac{m!\,S(n,m)}{(m+1)^k} \in \mathbb{Q}$. -/
def polyBernoulli (k n : ℕ) : ℚ :=
  ∑ m ∈ range (n + 1),
    (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) / ((m + 1 : ℚ) ^ k)

/-- Definitional unfolding of `Bernoulli.polyBernoulli`. -/
theorem polyBernoulli_def (k n : ℕ) :
    polyBernoulli k n = ∑ m ∈ range (n + 1),
      (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) /
        ((m + 1 : ℚ) ^ k) :=
  rfl

/-- The companion poly-Bernoulli number
$C_n^{(k)} = \sum_{m=0}^n (-1)^{n-m} \frac{m!\,S(n+1,m+1)}{(m+1)^k} \in \mathbb{Q}$. -/
def polyBernoulliC (k n : ℕ) : ℚ :=
  ∑ m ∈ range (n + 1),
    (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) *
      (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) / ((m + 1 : ℚ) ^ k)

/-- Definitional unfolding of `Bernoulli.polyBernoulliC`. -/
theorem polyBernoulliC_def (k n : ℕ) :
    polyBernoulliC k n = ∑ m ∈ range (n + 1),
      (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) *
        (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) / ((m + 1 : ℚ) ^ k) :=
  rfl

/-- For every $k \in \mathbb{N}$, the zeroth poly-Bernoulli number is $B_0^{(k)} = 1$. -/
@[simp, grind =]
theorem polyBernoulli_zero_right (k : ℕ) : polyBernoulli k 0 = 1 := by
  simp [polyBernoulli]

/-- For every $k \in \mathbb{N}$, the zeroth companion poly-Bernoulli number is $C_0^{(k)} = 1$. -/
@[simp, grind =]
theorem polyBernoulliC_zero_right (k : ℕ) : polyBernoulliC k 0 = 1 := by
  simp [polyBernoulliC, Nat.stirlingSecond_self]

/-- At index $k = 0$, the companion poly-Bernoulli number is $C_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem polyBernoulliC_zero_left (n : ℕ) :
    polyBernoulliC 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, polyBernoulliC, pow_zero, div_one]
    have hrec : ∀ m, (-1 : ℚ) ^ (n + 1 - m) * (m.factorial : ℚ) *
        (Nat.stirlingSecond (n + 2) (m + 1) : ℚ) =
        (-1 : ℚ) ^ (n + 1 - m) * ((m + 1).factorial : ℚ) *
          (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) +
        (-1 : ℚ) ^ (n + 1 - m) * (m.factorial : ℚ) *
          (Nat.stirlingSecond (n + 1) m : ℚ) := fun m ↦ by
      rw [Nat.stirlingSecond_succ_succ (n + 1) m, factorial_succ]; push_cast; ring
    simp_rw [hrec, sum_add_distrib]
    rw [sum_range_succ _ (n + 1),
      Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (n + 1)), Nat.cast_zero, mul_zero,
      add_zero, sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_zero, Nat.cast_zero,
      mul_zero, add_zero, ← sum_add_distrib]
    refine sum_eq_zero fun m hm ↦ ?_
    have hsub : n + 1 - m = (n + 1 - (m + 1)) + 1 := by rw [mem_range] at hm; omega
    rw [hsub, pow_succ]; ring

end Bernoulli

namespace Polynomial

/-- The poly-Bernoulli polynomial
$B_n^{(k)}(X) = \sum_{m=0}^n \binom{n}{m} B_m^{(k)} X^{n-m} \in \mathbb{Q}[X]$. -/
noncomputable def polyBernoulli (k n : ℕ) : ℚ[X] :=
  ∑ m ∈ range (n + 1), Polynomial.monomial (n - m) ((n.choose m : ℚ) * Bernoulli.polyBernoulli k m)

/-- Definitional unfolding of `Polynomial.polyBernoulli`. -/
theorem polyBernoulli_def (k n : ℕ) :
    Polynomial.polyBernoulli k n =
      ∑ m ∈ range (n + 1),
        Polynomial.monomial (n - m) ((n.choose m : ℚ) * Bernoulli.polyBernoulli k m) :=
  rfl

/-- The companion poly-Bernoulli polynomial
$C_n^{(k)}(X) = \sum_{m=0}^n \binom{n}{m} C_m^{(k)} X^{n-m} \in \mathbb{Q}[X]$. -/
noncomputable def polyBernoulliC (k n : ℕ) : ℚ[X] :=
  ∑ m ∈ range (n + 1),
    Polynomial.monomial (n - m) ((n.choose m : ℚ) * Bernoulli.polyBernoulliC k m)

/-- Definitional unfolding of `Polynomial.polyBernoulliC`. -/
theorem polyBernoulliC_def (k n : ℕ) :
    Polynomial.polyBernoulliC k n =
      ∑ m ∈ range (n + 1),
        Polynomial.monomial (n - m) ((n.choose m : ℚ) * Bernoulli.polyBernoulliC k m) :=
  rfl

/-- For every $k \in \mathbb{N}$, the zeroth poly-Bernoulli polynomial is $B_0^{(k)}(X) = 1$. -/
@[simp, grind =]
theorem polyBernoulli_zero_right (k : ℕ) : Polynomial.polyBernoulli k 0 = 1 := by
  simp [Polynomial.polyBernoulli]

/-- For every $k \in \mathbb{N}$, the zeroth companion poly-Bernoulli polynomial is
$C_0^{(k)}(X) = 1$. -/
@[simp, grind =]
theorem polyBernoulliC_zero_right (k : ℕ) : Polynomial.polyBernoulliC k 0 = 1 := by
  simp [Polynomial.polyBernoulliC]

private lemma eval_appellSum_zero (f : ℕ → ℚ) (n : ℕ) :
    (∑ m ∈ range (n + 1),
      Polynomial.monomial (n - m) ((n.choose m : ℚ) * f m)).eval 0 = f n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.finsetSum_coeff, sum_range_succ,
    sum_eq_zero fun m hm ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right (Nat.sub_ne_zero_of_lt (mem_range.mp hm)).symm]]
  simp

/-- Evaluating the poly-Bernoulli polynomial $B_n^{(k)}(X)$ at $0 \in \mathbb{Q}$ yields the
poly-Bernoulli number $B_n^{(k)}$. -/
@[simp, grind =]
theorem eval_polyBernoulli_zero (k n : ℕ) :
    (Polynomial.polyBernoulli k n).eval 0 = Bernoulli.polyBernoulli k n :=
  eval_appellSum_zero (Bernoulli.polyBernoulli k) n

/-- Evaluating the companion poly-Bernoulli polynomial $C_n^{(k)}(X)$ at $0 \in \mathbb{Q}$ yields
the companion poly-Bernoulli number $C_n^{(k)}$. -/
@[simp, grind =]
theorem eval_polyBernoulliC_zero (k n : ℕ) :
    (Polynomial.polyBernoulliC k n).eval 0 = Bernoulli.polyBernoulliC k n :=
  eval_appellSum_zero (Bernoulli.polyBernoulliC k) n

section Aeval

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, evaluating $B_n^{(k)}(X)$ at $z \in R$ gives
$\sum_{m=0}^n \binom{n}{m} B_m^{(k)} z^{n-m}$. -/
@[simp, grind =]
theorem aeval_polyBernoulli (k n : ℕ) (z : R) :
    Polynomial.aeval z (Polynomial.polyBernoulli k n) =
      ∑ m ∈ range (n + 1),
        (n.choose m : R) * algebraMap ℚ R (Bernoulli.polyBernoulli k m) * z ^ (n - m) := by
  simp [Polynomial.polyBernoulli, mul_assoc]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, evaluating $C_n^{(k)}(X)$ at $z \in R$ gives
$\sum_{m=0}^n \binom{n}{m} C_m^{(k)} z^{n-m}$. -/
@[simp, grind =]
theorem aeval_polyBernoulliC (k n : ℕ) (z : R) :
    Polynomial.aeval z (Polynomial.polyBernoulliC k n) =
      ∑ m ∈ range (n + 1),
        (n.choose m : R) * algebraMap ℚ R (Bernoulli.polyBernoulliC k m) * z ^ (n - m) := by
  simp [Polynomial.polyBernoulliC, mul_assoc]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, evaluating $B_n^{(k)}(X)$ at $0 \in R$ yields
the image of $B_n^{(k)}$ in $R$. -/
theorem aeval_polyBernoulli_zero (k n : ℕ) :
    Polynomial.aeval (0 : R) (Polynomial.polyBernoulli k n) =
      algebraMap ℚ R (Bernoulli.polyBernoulli k n) := by
  rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map, eval_polyBernoulli_zero]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, evaluating $C_n^{(k)}(X)$ at $0 \in R$ yields
the image of $C_n^{(k)}$ in $R$. -/
theorem aeval_polyBernoulliC_zero (k n : ℕ) :
    Polynomial.aeval (0 : R) (Polynomial.polyBernoulliC k n) =
      algebraMap ℚ R (Bernoulli.polyBernoulliC k n) := by
  rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map, eval_polyBernoulliC_zero]

end Aeval

end Polynomial

namespace Bernoulli

private lemma derivative_one_sub_exp_neg_pow_rat (m : ℕ) :
    d⁄dX ((1 - evalNegHom (exp ℚ)) ^ (m + 1)) =
      PowerSeries.C (m + 1 : ℚ) * (evalNegHom (exp ℚ) * (1 - evalNegHom (exp ℚ)) ^ m) := by
  have hneg : d⁄dX (evalNegHom (exp ℚ)) = -evalNegHom (exp ℚ) := by
    ext n
    rw [coeff_derivative, map_neg, evalNegHom, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp,
      factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add_one]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
  rw [derivative_pow, Nat.add_sub_cancel, map_sub, derivative_one,
    hneg, zero_sub, neg_neg, map_add, map_natCast, map_one]
  push_cast
  ring

private lemma coeff_one_sub_exp_neg_pow_rat (m n : ℕ) :
    coeff n ((1 - evalNegHom (exp ℚ)) ^ m) =
      (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) /
        (n.factorial : ℚ) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      have hc0 : constantCoeff (1 - evalNegHom (exp ℚ)) = 0 := by
        rw [map_sub, constantCoeff_one, evalNegHom, ← coeff_zero_eq_constantCoeff_apply,
          coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff, constantCoeff_exp,
          sub_self]
      rw [coeff_zero_eq_constantCoeff, map_pow, hc0,
        zero_pow (Nat.succ_ne_zero m), Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero,
        zero_div]
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hderiv := congrArg (coeff n) (derivative_one_sub_exp_neg_pow_rat m)
      have hsplit : evalNegHom (exp ℚ) * (1 - evalNegHom (exp ℚ)) ^ m =
          (1 - evalNegHom (exp ℚ)) ^ m - (1 - evalNegHom (exp ℚ)) ^ (m + 1) := by
        rw [_root_.pow_succ', sub_mul, one_mul, sub_sub_cancel]
      rw [hsplit, coeff_derivative, coeff_C_mul, map_sub, ih m, ih (m + 1)] at hderiv
      have hn1 : (n + 1 : ℚ) ≠ 0 := mod_cast Nat.succ_ne_zero n
      rw [← mul_left_inj' hn1, hderiv]
      have hfac_n : ((n + 1).factorial : ℚ) = (n + 1 : ℚ) * (n.factorial : ℚ) := by
        rw [factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      have hfac_m : ((m + 1).factorial : ℚ) = (m + 1 : ℚ) * (m.factorial : ℚ) := by
        rw [factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      rcases lt_or_ge n m with hlt | hge
      · have h1 : Nat.stirlingSecond n m = 0 := Nat.stirlingSecond_eq_zero_of_lt hlt
        have h2 : Nat.stirlingSecond n (m + 1) = 0 :=
          Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)
        have h3 : Nat.stirlingSecond (n + 1) (m + 1) = 0 :=
          Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ hlt)
        simp [h1, h2, h3]
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · have h1 : Nat.stirlingSecond m (m + 1) = 0 :=
            Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)
          simp only [Nat.sub_self, pow_zero, one_mul, Nat.stirlingSecond_self, Nat.cast_one,
            mul_one, h1, Nat.cast_zero, mul_zero, zero_div, sub_zero, hfac_n]
          field_simp
        · have hsub : n - m = (n - (m + 1)) + 1 := by omega
          rw [Nat.add_sub_add_right, Nat.stirlingSecond_succ_succ, hfac_n, hfac_m, hsub, pow_succ]
          push_cast
          field_simp
          ring

private lemma coeff_exp_neg_mul_one_sub_exp_neg_pow_rat (m n : ℕ) :
    coeff n (evalNegHom (exp ℚ) * (1 - evalNegHom (exp ℚ)) ^ m) =
      (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) *
        (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) / (n.factorial : ℚ) := by
  have hderiv := congrArg (coeff n) (derivative_one_sub_exp_neg_pow_rat m)
  rw [coeff_derivative, coeff_C_mul, coeff_one_sub_exp_neg_pow_rat] at hderiv
  have hm1 : (m + 1 : ℚ) ≠ 0 := mod_cast Nat.succ_ne_zero m
  rw [← mul_right_inj' hm1, ← hderiv, Nat.add_sub_add_right, factorial_succ n, factorial_succ m,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_add_one, Nat.cast_add_one]
  field_simp

private lemma eq_sum_choose_pow_mul_of_powerSeries_mul (F : ℕ → PowerSeries ℚ)
    (hvanish : ∀ m l, l < m → coeff l (F m) = 0) (c : ℚ) (k : ℕ) (a b : ℕ → ℚ)
    (ha : ∀ n, a n / (n.factorial : ℚ) =
      ∑ m ∈ range (n + 1), (1 / (m + 1 : ℚ) ^ k) * coeff n (F m * rescale c (exp ℚ)))
    (hb : ∀ l, b l = ∑ m ∈ range (l + 1),
      (l.factorial : ℚ) * coeff l (F m) / ((m + 1 : ℚ) ^ k)) (n : ℕ) :
    a n = ∑ l ∈ range (n + 1), (n.choose l : ℚ) * c ^ (n - l) * b l := by
  have hfn : (n.factorial : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero n
  rw [← div_left_inj₀ hfn, ha n]
  have hrow : ∀ m ∈ range (n + 1),
      (1 / (m + 1 : ℚ) ^ k) * coeff n (F m * rescale c (exp ℚ)) =
        ∑ l ∈ range (n + 1), (1 / (m + 1 : ℚ) ^ k) *
          (coeff l (F m) * coeff (n - l) (rescale c (exp ℚ))) := fun m _ ↦ by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  rw [sum_congr rfl hrow, sum_comm, sum_div]
  refine sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := mem_range_succ_iff.mp hl
  have htrim : (∑ m ∈ range (n + 1), (1 / (m + 1 : ℚ) ^ k) *
      (coeff l (F m) * coeff (n - l) (rescale c (exp ℚ)))) =
      ∑ m ∈ range (l + 1), (1 / (m + 1 : ℚ) ^ k) *
        (coeff l (F m) * coeff (n - l) (rescale c (exp ℚ))) := by
    refine (sum_subset (range_mono (by omega)) fun m hm hml ↦ ?_).symm
    rw [hvanish m l (by rw [mem_range] at hm hml; omega)]
    simp
  rw [htrim, choose_eq_factorial_div_factorial hln,
    cast_div_charZero (factorial_mul_factorial_dvd_factorial hln), hb l, mul_sum, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [coeff_rescale, coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  push_cast; field_simp

/-- Binomial conversion identity $C_n^{(k)} = \sum_{l=0}^n \binom{n}{l} (-1)^{n-l} B_l^{(k)}$. -/
theorem polyBernoulliC_eq_sum_polyBernoulli (k n : ℕ) :
    polyBernoulliC k n =
      ∑ l ∈ range (n + 1), (n.choose l : ℚ) * (-1 : ℚ) ^ (n - l) * polyBernoulli k l :=
  eq_sum_choose_pow_mul_of_powerSeries_mul (fun m ↦ (1 - evalNegHom (exp ℚ)) ^ m)
    (fun m l hlm ↦ by
      rw [coeff_one_sub_exp_neg_pow_rat, Nat.stirlingSecond_eq_zero_of_lt hlm]; simp)
    (-1) k (polyBernoulliC k) (polyBernoulli k)
    (fun r ↦ by
      rw [polyBernoulliC_def, sum_div]
      refine sum_congr rfl fun m _ ↦ ?_
      have heval : rescale (-1 : ℚ) (exp ℚ) = evalNegHom (exp ℚ) := rfl
      rw [heval, mul_comm ((1 - evalNegHom (exp ℚ)) ^ m),
        coeff_exp_neg_mul_one_sub_exp_neg_pow_rat]
      ring)
    (fun l ↦ by
      rw [polyBernoulli_def]
      refine sum_congr rfl fun m _ ↦ ?_
      have hfl : (l.factorial : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero l
      rw [coeff_one_sub_exp_neg_pow_rat]; field_simp)
    n

/-- For all $k, n \in \mathbb{N}$, the companion poly-Bernoulli number $C_n^{(k)}$ equals the
evaluation $B_n^{(k)}(-1)$ of `Polynomial.polyBernoulli` at $-1 \in \mathbb{Q}$. -/
theorem polyBernoulliC_eq_eval_polyBernoulli_neg_one (k n : ℕ) :
    polyBernoulliC k n = (Polynomial.polyBernoulli k n).eval (-1) := by
  rw [polyBernoulliC_eq_sum_polyBernoulli, Polynomial.polyBernoulli_def, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [Polynomial.eval_monomial]
  ring

/-- Binomial conversion identity $B_n^{(k)} = \sum_{l=0}^n \binom{n}{l} C_l^{(k)}$. -/
theorem polyBernoulli_eq_sum_polyBernoulliC (k n : ℕ) :
    polyBernoulli k n = ∑ l ∈ range (n + 1), (n.choose l : ℚ) * polyBernoulliC k l := by
  simpa only [one_pow, mul_one] using
    eq_sum_choose_pow_mul_of_powerSeries_mul
      (fun m ↦ evalNegHom (exp ℚ) * (1 - evalNegHom (exp ℚ)) ^ m)
      (fun m l hlm ↦ by
        rw [coeff_exp_neg_mul_one_sub_exp_neg_pow_rat,
          Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ hlm)]; simp)
      1 k (polyBernoulli k) (polyBernoulliC k)
      (fun r ↦ by
        rw [polyBernoulli_def, sum_div]
        refine sum_congr rfl fun m _ ↦ ?_
        have hinv : (evalNegHom (exp ℚ) * (1 - evalNegHom (exp ℚ)) ^ m) *
            rescale (1 : ℚ) (exp ℚ) = (1 - evalNegHom (exp ℚ)) ^ m := by
          rw [rescale_one, RingHom.id_apply, mul_right_comm, mul_comm (evalNegHom (exp ℚ)) (exp ℚ),
            exp_mul_exp_neg_eq_one, one_mul]
        rw [hinv, coeff_one_sub_exp_neg_pow_rat]
        ring)
      (fun l ↦ by
        rw [polyBernoulliC_def]
        refine sum_congr rfl fun m _ ↦ ?_
        have hfl : (l.factorial : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero l
        rw [coeff_exp_neg_mul_one_sub_exp_neg_pow_rat]; field_simp)
      n

/-- For all $k, n \in \mathbb{N}$, the poly-Bernoulli number $B_n^{(k)}$ equals the evaluation
$C_n^{(k)}(1)$ of `Polynomial.polyBernoulliC` at $1 \in \mathbb{Q}$. -/
theorem polyBernoulli_eq_eval_polyBernoulliC_one (k n : ℕ) :
    polyBernoulli k n = (Polynomial.polyBernoulliC k n).eval 1 := by
  rw [polyBernoulli_eq_sum_polyBernoulliC, Polynomial.polyBernoulliC_def, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun l _ ↦ by simp

/-- At index $k = 0$, every poly-Bernoulli number is $B_n^{(0)} = 1$. -/
@[simp, grind =]
theorem polyBernoulli_zero_left (n : ℕ) : polyBernoulli 0 n = 1 := by
  rw [polyBernoulli_eq_sum_polyBernoulliC, sum_range_succ']
  simp

/-- At index $k = 1$, the companion poly-Bernoulli number $C_n^{(1)}$ equals the classical
Bernoulli number `_root_.bernoulli` at $n$ (with $B_1 = -1/2$). -/
@[simp, grind =]
theorem polyBernoulliC_one_left (n : ℕ) : polyBernoulliC 1 n = _root_.bernoulli n := by
  let U : PowerSeries ℚ := 1 - evalNegHom (exp ℚ)
  let G : PowerSeries ℚ := mk fun j ↦ polyBernoulliC 1 j / (j.factorial : ℚ)
  have hG : G * (exp ℚ - 1) = PowerSeries.X := by
    ext r
    let Gm : PowerSeries ℚ :=
      ∑ m ∈ range (r + 1), (1 / (m + 1 : ℚ)) • (evalNegHom (exp ℚ) * U ^ m)
    let Pm : PowerSeries ℚ := ∑ m ∈ range (r + 1), (1 / (m + 1 : ℚ)) • U ^ (m + 1)
    have hGm_coeff : ∀ j ≤ r, coeff j G = coeff j Gm := by
      intro j hj
      have hGm_j : coeff j Gm =
          ∑ m ∈ range (r + 1),
            coeff (R := ℚ) j ((1 / (m + 1 : ℚ)) • (evalNegHom (exp ℚ) * U ^ m)) :=
        map_sum (coeff (R := ℚ) j) _ _
      rw [hGm_j]
      dsimp only [G]
      rw [coeff_mk, polyBernoulliC, sum_div]
      symm
      trans ∑ m ∈ range (j + 1),
          coeff (R := ℚ) j ((1 / (m + 1 : ℚ)) • (evalNegHom (exp ℚ) * U ^ m))
      · refine (sum_subset (range_mono (Nat.succ_le_succ hj)) fun m _ hmj ↦ ?_).symm
        rw [map_smul, smul_eq_mul, coeff_exp_neg_mul_one_sub_exp_neg_pow_rat,
          Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ (by rw [mem_range] at hmj; omega))]
        simp
      · refine sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, smul_eq_mul, coeff_exp_neg_mul_one_sub_exp_neg_pow_rat, pow_one]
        ring
    have hmul_eq : coeff r (G * (exp ℚ - 1)) = coeff r (Gm * (exp ℚ - 1)) := by
      rw [coeff_mul, coeff_mul]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [hGm_coeff p.1 (Nat.le_of_add_right_le (mem_antidiagonal.mp hp).le)]
    have hPm_eq : Gm * (exp ℚ - 1) = Pm := by
      rw [sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      have hU : evalNegHom (exp ℚ) * (exp ℚ - 1) = U := by
        dsimp only [U]
        rw [mul_sub, mul_one, mul_comm (evalNegHom (exp ℚ)) (exp ℚ), exp_mul_exp_neg_eq_one]
      rw [smul_mul_assoc, mul_right_comm (evalNegHom (exp ℚ)), hU, _root_.pow_succ']
    have hderiv_Pm : d⁄dX Pm = 1 - U ^ (r + 1) := by
      dsimp only [Pm]
      rw [map_sum]
      have hstep : ∀ M : ℕ,
          (∑ m ∈ range M, d⁄dX ((1 / (m + 1 : ℚ)) • U ^ (m + 1))) = 1 - U ^ M := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [sum_range_succ, ih, Derivation.map_smul, derivative_one_sub_exp_neg_pow_rat,
            Algebra.smul_def, ← mul_assoc, ← PowerSeries.C_eq_algebraMap, ← map_mul,
            one_div_mul_cancel (mod_cast Nat.succ_ne_zero M), map_one, one_mul]
          dsimp only [U]
          rw [_root_.pow_succ']; ring
      exact hstep (r + 1)
    rw [hmul_eq, hPm_eq]
    cases r with
    | zero =>
      simp only [Pm, map_sum, map_smul, smul_eq_mul, PowerSeries.coeff_X]
      rw [ite_eq_right zero_ne_one]
      refine sum_eq_zero fun m _ ↦ ?_
      rw [coeff_one_sub_exp_neg_pow_rat, Nat.stirlingSecond_zero_succ]
      simp
    | succ k =>
      have hk1 : (k + 1 : ℚ) ≠ 0 := mod_cast Nat.succ_ne_zero k
      apply mul_right_cancel₀ hk1
      have hc := congrArg (coeff k) hderiv_Pm
      rw [coeff_derivative] at hc
      rw [hc, map_sub, coeff_one_sub_exp_neg_pow_rat,
        Nat.stirlingSecond_eq_zero_of_lt (by omega : k < k + 2),
        Nat.cast_zero, mul_zero, zero_div, sub_zero, coeff_one, PowerSeries.coeff_X]
      cases k with
      | zero => simp
      | succ k => simp
  have hexp_ne : exp ℚ - 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff 1) h0
    simp [coeff_exp] at h1
  have hG_eq : G = bernoulliPowerSeries ℚ :=
    mul_right_cancel₀ hexp_ne (hG.trans (bernoulliPowerSeries_mul_exp_sub_one ℚ).symm)
  have hcn := congrArg (coeff n) hG_eq
  simp only [G, bernoulliPowerSeries, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply] at hcn
  have hfn : (n.factorial : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero n
  exact (div_left_inj₀ hfn).mp hcn

/-- At index $k = 1$, Kaneko's poly-Bernoulli number $B_n^{(1)}$ equals the positive Bernoulli
number `bernoulli'` at $n$ (with $B_1^+ = 1/2$). -/
@[simp, grind =]
theorem polyBernoulli_one_left (n : ℕ) : polyBernoulli 1 n = bernoulli' n := by
  rw [← Polynomial.bernoulli_eval_one, polyBernoulli_eq_sum_polyBernoulliC, Polynomial.bernoulli,
    Polynomial.eval_finsetSum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [polyBernoulliC_one_left, Polynomial.eval_monomial, one_pow, mul_one, mul_comm]

end Bernoulli

namespace Polynomial

/-- At index $k = 1$, the companion poly-Bernoulli polynomial $C_n^{(1)}(X)$ equals the classical
Bernoulli polynomial `Polynomial.bernoulli` at $n$. -/
@[simp, grind =]
theorem polyBernoulliC_one_left (n : ℕ) :
    Polynomial.polyBernoulliC 1 n = Polynomial.bernoulli n := by
  simp only [Polynomial.polyBernoulliC, Polynomial.bernoulli, Bernoulli.polyBernoulliC_one_left]
  exact sum_congr rfl fun m _ ↦ by rw [mul_comm]

/-- At index $k = 1$, the poly-Bernoulli polynomial $B_n^{(1)}(X)$ equals the shifted classical
Bernoulli polynomial $B_n(X + 1)$. -/
@[simp, grind =]
theorem polyBernoulli_one_left (n : ℕ) :
    Polynomial.polyBernoulli 1 n = (Polynomial.bernoulli n).comp (Polynomial.X + 1) := by
  rw [add_comm Polynomial.X 1, Polynomial.bernoulli_comp_one_add_X]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, ← cast_smul_eq_nsmul ℚ, Polynomial.smul_X_eq_monomial,
      Polynomial.polyBernoulli_def, Polynomial.bernoulli]
    have hmem : 1 ∈ range (n + 2) := mem_range.mpr (by omega)
    rw [← add_sum_erase _ _ hmem,
      ← add_sum_erase _ (fun i ↦ Polynomial.monomial (n + 1 - i)
        (_root_.bernoulli i * ((n + 1).choose i : ℚ))) hmem]
    have hrest : (∑ x ∈ (range (n + 2)).erase 1,
        Polynomial.monomial (n + 1 - x) (((n + 1).choose x : ℚ) * Bernoulli.polyBernoulli 1 x)) =
      ∑ x ∈ (range (n + 2)).erase 1,
        Polynomial.monomial (n + 1 - x) (_root_.bernoulli x * ((n + 1).choose x : ℚ)) := by
      refine sum_congr rfl fun x hx ↦ ?_
      have hx1 : x ≠ 1 := ne_of_mem_erase hx
      rw [Bernoulli.polyBernoulli_one_left, ← bernoulli_eq_bernoulli'_of_ne_one hx1, mul_comm]
    rw [hrest, add_right_comm]
    congr 1
    rw [Nat.add_sub_cancel, Nat.choose_one_right, Bernoulli.polyBernoulli_one_left, bernoulli'_one,
      _root_.bernoulli_one, ← map_add (Polynomial.monomial n)]
    congr 1
    push_cast; ring

end Polynomial
