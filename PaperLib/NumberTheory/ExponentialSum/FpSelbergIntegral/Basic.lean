module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.ZMod.Factorial
import Mathlib.NumberTheory.Wilson

import Mathlib.Algebra.BigOperators.Finsupp.Fin
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-!
# Factorial Cancellation Modulo $p$ and $\mathbb{F}_p$-Integrals

This module develops foundational arithmetic in $\mathbb{F}_p = \mathrm{ZMod}\;p$ and polynomial
coefficient extraction over characteristic-$p$ rings needed for $\mathbb{F}_p$-Selberg integrals:

1. **Factorial cancellation and shifted binomial congruences modulo $p$**:
   - `PaperLib.ZMod.factorial_cast_ne_zero_of_lt`: $(a! : \mathrm{ZMod}\;p) \neq 0$ for $a < p$;
   - `PaperLib.ZMod.factorial_mul_factorial_eq_neg_one_pow`: $a!\,b! = (-1)^{a+1}$ in
     $\mathrm{ZMod}\;p$
     whenever $a + b = p - 1$;
   - `PaperLib.ZMod.factorial_sub_eq_neg_one_pow_div_factorial`: $(p - 1 - a)! = (-1)^{a+1} / a!$ in
     $\mathrm{ZMod}\;p$ for $a < p$;
   - `PaperLib.ZMod.mul_choose_eq_factorial_div`: $b \binom{b - 1}{a + b - p} = b \binom{b - 1}{p -
     a - 1}
     = (-1)^{a+1} a!\,b! / (a + b - p)!$ in $\mathrm{ZMod}\;p$ for $1 \le a, b < p$ and
     $p \le a + b$;
   - `PaperLib.ZMod.neg_one_pow_mul_choose_beta`: $(-1)^{p-1-a} \binom{b}{p-1-a} =
     -a!\,b! / (a + b - p + 1)!$ in $\mathrm{ZMod}\;p$ for $0 \le a, b < p$ and $p - 1 \le a + b$;
   - `PaperLib.ZMod.factorial_div_prime_eq_neg_factorial_sub`: $(m! / p : \mathrm{ZMod}\;p) = -(m -
     p)!$
     for $p \le m < 2p$, giving exact Wilson cancellation for factorials in $[p, 2p)$.
2. **$\mathbb{F}_p$-integrals and Stokes vanishing**:
   - `PaperLib.Polynomial.fpIntegral`: the univariate $\mathbb{F}_p$-integral $\int_{[l]_p}
     P(x)\,dx$
     extracting the coefficient of $x^{l p - 1}$ in $P \in R[X]$;
   - `PaperLib.Polynomial.fpIntegral_derivative_eq_zero`: Stokes vanishing $\int_{[l]_p}
     P'(x)\,dx = 0$
     when `CharP R p`, $1 \le p$, and $1 \le l$;
   - `PaperLib.Finsupp.fpIntegral`, `PaperLib.Finsupp.polyPDeriv`: module-valued multivariate
     $\mathbb{F}_p$-integral and partial derivative on finitely supported exponent-to-coefficient
     maps `(σ →₀ ℕ) →₀ M` for an arbitrary `AddCommMonoid M`;
   - `PaperLib.Finsupp.fpIntegral_polyPDeriv_eq_zero`: Stokes vanishing over any `ZMod p`-module
     `M`;
   - `PaperLib.MvPolynomial.fpIntegral`: the multivariate $\mathbb{F}_p$-integral
     $\int_{[l_1, \dots, l_k]_p} P\,dx_1 \cdots dx_k$ extracting the coefficient of
     $\prod_{i \in \sigma} x_i^{l_i p - 1}$ in $P \in R[\sigma]$;
   - `PaperLib.MvPolynomial.fpIntegral_pderiv_eq_zero`: Stokes vanishing
     $\int_{[l_1, \dots, l_k]_p} \frac{\partial P}{\partial x_i}\,dx_1 \cdots dx_k = 0$ when
     `CharP R p`, $1 \le p$, and $1 \le l_i$.

## Main declarations

* `PaperLib.ZMod.factorial_cast_ne_zero_of_lt`
* `PaperLib.ZMod.factorial_mul_factorial_eq_neg_one_pow`
* `PaperLib.ZMod.factorial_sub_eq_neg_one_pow_div_factorial`
* `PaperLib.ZMod.mul_choose_eq_factorial_div`, `PaperLib.ZMod.mul_choose_sub_eq_factorial_div`
* `PaperLib.ZMod.neg_one_pow_mul_choose_beta`
* `PaperLib.ZMod.factorial_div_prime_eq_neg_factorial_sub`,
  `PaperLib.ZMod.factorial_div_factorial_shift`
* `PaperLib.ZMod.prod_Ioc_cast_eq_factorial_div`,
  `PaperLib.ZMod.prod_Icc_cast_add_eq_factorial_div`,
  `PaperLib.ZMod.prod_Icc_cast_add_eq_zero_of_le`, `PaperLib.ZMod.prod_Icc_cast_add_sub_prime`,
  `PaperLib.ZMod.prod_Icc_cast_sub_eq_factorial_div`
* `PaperLib.ZMod.choose_prime_mul_add_modEq`
* `PaperLib.Polynomial.fpIntegral`, `PaperLib.Polynomial.fpIntegral_def`,
  `PaperLib.Polynomial.fpIntegral_X_pow_mul`,
  `PaperLib.Polynomial.fpIntegral_two_X_pow_prime_mul`,
  `PaperLib.Polynomial.fpIntegral_derivative_eq_zero`
* `PaperLib.Finsupp.fpIntegral`, `PaperLib.Finsupp.fpIntegral_def`, `PaperLib.Finsupp.polyPDeriv`,
  `PaperLib.Finsupp.polyPDeriv_def`,
  `PaperLib.Finsupp.polyPDeriv_apply`, `PaperLib.Finsupp.fpIntegral_polyPDeriv_eq_zero`,
  `PaperLib.MvPolynomial.fpIntegral_eq_finsupp`, `PaperLib.MvPolynomial.coeff_pderiv_eq_polyPDeriv`
* `PaperLib.MvPolynomial.fpIntegral`, `PaperLib.MvPolynomial.fpIntegral_def`,
  `PaperLib.MvPolynomial.fpIntegral_pderiv_eq_zero`,
  `PaperLib.MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt`,
  `PaperLib.MvPolynomial.fpIntegral_eq_zero_of_totalDegree_lt`,
  `PaperLib.MvPolynomial.map_fpIntegral`,
  `PaperLib.MvPolynomial.fpIntegral_renameEquiv`, `PaperLib.MvPolynomial.fpIntegral_finTwo_swap`,
  `PaperLib.MvPolynomial.fpIntegral_finTwo_mul_eval_X`,
  `PaperLib.MvPolynomial.fpIntegral_finTwo_mul_eval_X_self`

## References

* Alexander Varchenko, *Notes on $2D$ $\mathbb F_p$-Selberg integrals*, arXiv:2409.08442 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ZMod

section FactorialCancellation

open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- For a prime `p` and `a < p`, the factorial `(a ! : ZMod p)` is nonzero. -/
theorem factorial_cast_ne_zero_of_lt {a : ℕ} (ha : a < p) : ((a ! : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, _root_.ZMod.natCast_eq_zero_iff]
  exact mt hp.out.dvd_factorial.mp (not_le_of_gt ha)

/-- Wilson-type factorial complement identity: if `p` is prime and `a + b = p - 1`, then
`a ! * b ! = (-1) ^ (a + 1)` in `ZMod p`. -/
theorem factorial_mul_factorial_eq_neg_one_pow {a b : ℕ} (hab : a + b = p - 1) :
    ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) = (-1 : ZMod p) ^ (a + 1) := by
  have ha_le : a ≤ p - 1 := by omega
  have hba : p - 1 - a = b := by omega
  have hdesc := _root_.ZMod.cast_descFactorial (n := a) (p := p) (by omega)
  have hmul := congrArg (fun n : ℕ ↦ (n : ZMod p))
    (Nat.factorial_mul_descFactorial ha_le)
  rw [hba, Nat.cast_mul, hdesc, _root_.ZMod.wilsons_lemma p] at hmul
  have h1 : ((-1 : ZMod p) ^ a) * (((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)) = -1 := by
    linear_combination hmul
  have hsq : (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)
      = ((-1 : ZMod p) ^ a * (-1 : ZMod p) ^ a) *
          (((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)) := by rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ a *
          (((-1 : ZMod p) ^ a) * (((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p))) := by ring
    _ = (-1 : ZMod p) ^ a * (-1 : ZMod p) := by rw [h1]
    _ = (-1 : ZMod p) ^ (a + 1) := by rw [pow_succ]

/-- Complementary form of `PaperLib.ZMod.factorial_mul_factorial_eq_neg_one_pow`: for `a < p`,
`((p - 1 - a)! : ZMod p) = (-1) ^ (a + 1) / (a ! : ZMod p)` in `ZMod p`. -/
theorem factorial_sub_eq_neg_one_pow_div_factorial {a : ℕ} (ha : a < p) :
    (((p - 1 - a)! : ℕ) : ZMod p) = (-1 : ZMod p) ^ (a + 1) / ((a ! : ℕ) : ZMod p) := by
  have ha0 : ((a ! : ℕ) : ZMod p) ≠ 0 := factorial_cast_ne_zero_of_lt ha
  rw [eq_div_iff ha0, mul_comm]
  exact factorial_mul_factorial_eq_neg_one_pow (by omega)

/-- Factorial-binomial identity modulo a prime `p`: for `1 ≤ a < p`, `1 ≤ b < p`, and
`p ≤ a + b`, we have in `ZMod p`:
`b * (b - 1).choose (a + b - p) = (-1) ^ (a + 1) * a ! * b ! / (a + b - p)!`. -/
theorem mul_choose_eq_factorial_div {a b : ℕ} (ha0 : 1 ≤ a) (ha : a < p) (hb0 : 1 ≤ b)
    (hb : b < p) (hab : p ≤ a + b) :
    (b : ZMod p) * (((b - 1).choose (a + b - p) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (a + 1) * ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) /
        (((a + b - p)! : ℕ) : ZMod p) := by
  have hle : p - 1 - a ≤ b - 1 := by omega
  have hsub : b - 1 - (p - 1 - a) = a + b - p := by omega
  have hsymm : (b - 1).choose (a + b - p) = (b - 1).choose (p - 1 - a) := by
    rw [← hsub, Nat.choose_symm hle]
  rw [hsymm]
  have hnat : b * ((b - 1).choose (p - 1 - a)) * ((p - 1 - a)! * (a + b - p)!) = b ! := by
    have hmul := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at hmul
    calc
      b * (b - 1).choose (p - 1 - a) * ((p - 1 - a)! * (a + b - p)!)
        = b * ((b - 1).choose (p - 1 - a) * (p - 1 - a)! * (a + b - p)!) := by ring
      _ = b * (b - 1)! := by rw [hmul]
      _ = b ! := Nat.mul_factorial_pred (by omega)
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hnat
  push_cast at hcast
  have hcancel := factorial_mul_factorial_eq_neg_one_pow (p := p) (a := a) (b := p - 1 - a)
    (by omega)
  have h_abp_ne : (((a + b - p)! : ℕ) : ZMod p) ≠ 0 :=
    factorial_cast_ne_zero_of_lt (by omega)
  have h_pa_ne : (((p - 1 - a)! : ℕ) : ZMod p) ≠ 0 :=
    factorial_cast_ne_zero_of_lt (by omega)
  rw [eq_div_iff h_abp_ne]
  apply mul_right_cancel₀ h_pa_ne
  calc
    (b : ZMod p) * (((b - 1).choose (p - 1 - a) : ℕ) : ZMod p) *
        (((a + b - p)! : ℕ) : ZMod p) * (((p - 1 - a)! : ℕ) : ZMod p)
      = (b : ZMod p) * (((b - 1).choose (p - 1 - a) : ℕ) : ZMod p) *
          ((((p - 1 - a)! : ℕ) : ZMod p) * (((a + b - p)! : ℕ) : ZMod p)) := by ring
    _ = ((b ! : ℕ) : ZMod p) := hcast
    _ = ((b ! : ℕ) : ZMod p) *
          ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + 1)) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : ZMod p) ^ (a + 1) * ((b ! : ℕ) : ZMod p) *
          (((a ! : ℕ) : ZMod p) * (((p - 1 - a)! : ℕ) : ZMod p)) := by
        rw [hcancel]; ring
    _ = (-1 : ZMod p) ^ (a + 1) * ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) *
          (((p - 1 - a)! : ℕ) : ZMod p) := by ring

/-- Symmetric version of `PaperLib.ZMod.mul_choose_eq_factorial_div` with `(b - 1).choose (p - 1 -
a)`. -/
theorem mul_choose_sub_eq_factorial_div {a b : ℕ} (ha0 : 1 ≤ a) (ha : a < p) (hb0 : 1 ≤ b)
    (hb : b < p) (hab : p ≤ a + b) :
    (b : ZMod p) * (((b - 1).choose (p - 1 - a) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (a + 1) * ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) /
        (((a + b - p)! : ℕ) : ZMod p) := by
  have hle : p - 1 - a ≤ b - 1 := by omega
  have hsub : b - 1 - (p - 1 - a) = a + b - p := by omega
  rw [← Nat.choose_symm hle, hsub]
  exact mul_choose_eq_factorial_div ha0 ha hb0 hb hab

/-- Binomial identity for the $\mathbb{F}_p$-Beta integral: for `0 ≤ a, b < p` and `p - 1 ≤ a + b`,
`(-1) ^ (p - 1 - a) * b.choose (p - 1 - a) = - (a ! * b !) / (a + b - p + 1)!` in `ZMod p`. -/
theorem neg_one_pow_mul_choose_beta {a b : ℕ} (ha : a < p) (hb : b < p) (hab : p - 1 ≤ a + b) :
    (-1 : ZMod p) ^ (p - 1 - a) * ((b.choose (p - 1 - a) : ℕ) : ZMod p) =
      -(((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)) /
        (((a + b - (p - 1))! : ℕ) : ZMod p) := by
  have hle : p - 1 - a ≤ b := by omega
  have hsub : b - (p - 1 - a) = a + b - (p - 1) := by omega
  have hnat : b.choose (p - 1 - a) * (p - 1 - a)! * (a + b - (p - 1))! = b ! := by
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial hle
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hnat
  push_cast at hcast
  have hcancel := factorial_mul_factorial_eq_neg_one_pow (p := p) (a := a) (b := p - 1 - a)
    (by omega)
  have h_abp_ne : (((a + b - (p - 1))! : ℕ) : ZMod p) ≠ 0 :=
    factorial_cast_ne_zero_of_lt (by omega)
  have h_pa_ne : (((p - 1 - a)! : ℕ) : ZMod p) ≠ 0 :=
    factorial_cast_ne_zero_of_lt (by omega)
  have h_exp : a + 1 + (p - 1 - a) = p := by omega
  have h_neg_p : (-1 : ZMod p) ^ p = -1 := by
    rcases hp.out.eq_two_or_odd' with rfl | hodd
    · rw [neg_one_sq, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
      exact _root_.ZMod.natCast_self 2
    · exact hodd.neg_one_pow
  rw [eq_div_iff h_abp_ne]
  apply mul_right_cancel₀ h_pa_ne
  calc
    (-1 : ZMod p) ^ (p - 1 - a) * ((b.choose (p - 1 - a) : ℕ) : ZMod p) *
        (((a + b - (p - 1))! : ℕ) : ZMod p) * (((p - 1 - a)! : ℕ) : ZMod p)
      = (-1 : ZMod p) ^ (p - 1 - a) *
          (((b.choose (p - 1 - a) : ℕ) : ZMod p) * (((p - 1 - a)! : ℕ) : ZMod p) *
            (((a + b - (p - 1))! : ℕ) : ZMod p)) := by ring
    _ = (-1 : ZMod p) ^ (p - 1 - a) * ((b ! : ℕ) : ZMod p) := by rw [hcast]
    _ = (-1 : ZMod p) ^ (p - 1 - a) * ((b ! : ℕ) : ZMod p) *
          ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + 1)) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : ZMod p) ^ (a + 1 + (p - 1 - a)) * ((b ! : ℕ) : ZMod p) *
          (((a ! : ℕ) : ZMod p) * (((p - 1 - a)! : ℕ) : ZMod p)) := by
        rw [hcancel, pow_add]; ring
    _ = -(((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)) *
          (((p - 1 - a)! : ℕ) : ZMod p) := by
        rw [h_exp, h_neg_p]; ring

private lemma factorial_mul_prod_Ioc (a b : ℕ) (hab : a ≤ b) :
    a ! * ∏ i ∈ Finset.Ioc a b, i = b ! := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.prod_insert (by simp [Finset.mem_Ioc]), Nat.factorial_succ,
        ← mul_left_comm, ih (by omega)]

/-- Prime-shift factorial reduction: for a prime `p` and `p ≤ m`,
`((m ! / p : ℕ) : ZMod p) = -(((m - p)! : ℕ) : ZMod p)`. -/
theorem factorial_div_prime_eq_neg_factorial_sub {m : ℕ} (hm1 : p ≤ m) :
    ((m ! / p : ℕ) : ZMod p) = -(((m - p)! : ℕ) : ZMod p) := by
  have hp_pos : 0 < p := hp.out.pos
  have hprod : p ! * ∏ i ∈ Finset.Ioc p m, i = m ! := factorial_mul_prod_Ioc p m hm1
  have hfac_p : p * (p - 1)! = p ! := Nat.mul_factorial_pred hp_pos.ne'
  have hdiv : m ! / p = (p - 1)! * ∏ i ∈ Finset.Ioc p m, i := by
    rw [← hprod, ← hfac_p, mul_assoc, Nat.mul_div_right _ hp_pos]
  have hIoc_cast : (∏ i ∈ Finset.Ioc p m, (i : ZMod p)) = (((m - p)! : ℕ) : ZMod p) := by
    have hbij : (∏ i ∈ Finset.Ioc p m, (i : ZMod p)) =
        ∏ j ∈ Finset.Ioc 0 (m - p), (j : ZMod p) := by
      refine Finset.prod_bij (fun i _ ↦ i - p) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ioc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Ioc] at hi₁ hi₂; omega
      · intro j hj; simp only [Finset.mem_Ioc] at hj
        exact ⟨p + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        have hsum : p + (i - p) = i := by omega
        calc
          (i : ZMod p) = ((p + (i - p) : ℕ) : ZMod p) := by rw [hsum]
          _ = (p : ZMod p) + ((i - p : ℕ) : ZMod p) := by push_cast; rfl
          _ = ((i - p : ℕ) : ZMod p) := by rw [_root_.ZMod.natCast_self, zero_add]
    have h0 := congrArg (fun n : ℕ ↦ (n : ZMod p))
      (factorial_mul_prod_Ioc 0 (m - p) (Nat.zero_le _))
    rw [Nat.factorial_zero, one_mul, Nat.cast_prod] at h0
    rw [hbij, h0]
  rw [hdiv, Nat.cast_mul, Nat.cast_prod, hIoc_cast, _root_.ZMod.wilsons_lemma p, neg_one_mul]

/-- Cancellation of a single prime factor across a ratio of factorials `≥ p`:
if `p ≤ m` and `p ≤ n`, then in `ZMod p` we have
`((m ! / p : ℕ) : ZMod p) / ((n ! / p : ℕ) : ZMod p) = ((m - p)! : ZMod p) / ((n - p)! : ZMod p)`.
-/
theorem factorial_div_factorial_shift {m n : ℕ} (hm1 : p ≤ m) (hn1 : p ≤ n) :
    ((m ! / p : ℕ) : ZMod p) / ((n ! / p : ℕ) : ZMod p) =
      (((m - p)! : ℕ) : ZMod p) / (((n - p)! : ℕ) : ZMod p) := by
  rw [factorial_div_prime_eq_neg_factorial_sub hm1,
    factorial_div_prime_eq_neg_factorial_sub hn1, neg_div_neg_eq]

/-- Product of consecutive residues in `Ioc a b` modulo `p` as a factorial ratio when `b < p`:
`∏ i ∈ Finset.Ioc a b, (i : ZMod p) = (b ! : ZMod p) / (a ! : ZMod p)`. -/
theorem prod_Ioc_cast_eq_factorial_div {a b : ℕ} (hab : a ≤ b) (hb : b < p) :
    (∏ i ∈ Finset.Ioc a b, (i : ZMod p)) =
      ((b ! : ℕ) : ZMod p) / ((a ! : ℕ) : ZMod p) := by
  have ha0 : ((a ! : ℕ) : ZMod p) ≠ 0 := factorial_cast_ne_zero_of_lt (lt_of_le_of_lt hab hb)
  rw [eq_div_iff ha0, mul_comm]
  simpa only [Nat.cast_mul, Nat.cast_prod] using
    congrArg (fun n : ℕ ↦ (n : ZMod p)) (factorial_mul_prod_Ioc a b hab)

/-- Product of `a + 1, ..., a + k` modulo `p` when `a + k < p`. -/
theorem prod_Icc_cast_add_eq_factorial_div {a k : ℕ} (hak : a + k < p) :
    (∏ i ∈ Finset.Icc 1 k, ((a + i : ℕ) : ZMod p)) =
      (((a + k)! : ℕ) : ZMod p) / ((a ! : ℕ) : ZMod p) := by
  have hbij : (∏ i ∈ Finset.Icc 1 k, ((a + i : ℕ) : ZMod p)) =
      ∏ j ∈ Finset.Ioc a (a + k), (j : ZMod p) := by
    refine Finset.prod_bij (fun i _ ↦ a + i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢; omega
    · intro i₁ _ i₂ _ heq; omega
    · intro j hj; simp only [Finset.mem_Ioc] at hj
      exact ⟨j - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  exact prod_Ioc_cast_eq_factorial_div (Nat.le_add_right a k) hak

/-- Product of `k` consecutive residues crossing `p` (`1`-shifted): if `a < p` and `p ≤ a + k < 2p`,
then `∏ i ∈ Finset.Icc 1 k, (a + i : ZMod p) = 0`. -/
theorem prod_Icc_cast_add_eq_zero_of_le {a k : ℕ} (ha : a < p) (hak : p ≤ a + k) :
    (∏ i ∈ Finset.Icc 1 k, ((a + i : ℕ) : ZMod p)) = 0 := by
  have hp_mem : p - a ∈ Finset.Icc 1 k := by
    rw [Finset.mem_Icc]
    omega
  refine Finset.prod_eq_zero hp_mem ?_
  have hsum : a + (p - a) = p := Nat.add_sub_cancel' ha.le
  rw [hsum, _root_.ZMod.natCast_self]

/-- Product of `k` consecutive residues strictly above `p`: if `p ≤ a` and `a + k < 2p`, then
`∏ i ∈ Finset.Icc 1 k, ((a + i : ℕ) : ZMod p) =
  (((a + k - p)! : ℕ) : ZMod p) / ((a - p)! : ZMod p)`. -/
theorem prod_Icc_cast_add_sub_prime {a k : ℕ} (ha : p ≤ a) (hak : a + k < 2 * p) :
    (∏ i ∈ Finset.Icc 1 k, ((a + i : ℕ) : ZMod p)) =
      (((a + k - p)! : ℕ) : ZMod p) / (((a - p)! : ℕ) : ZMod p) := by
  have hshift : (∏ i ∈ Finset.Icc 1 k, ((a + i : ℕ) : ZMod p)) =
      ∏ i ∈ Finset.Icc 1 k, (((a - p) + i : ℕ) : ZMod p) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsum : a + i = p + ((a - p) + i) := by omega
    rw [hsum, Nat.cast_add, _root_.ZMod.natCast_self, zero_add]
  rw [hshift]
  have hsub : (a - p) + k = a + k - p := by omega
  have hres := prod_Icc_cast_add_eq_factorial_div (p := p) (a := a - p) (k := k) (by omega)
  rwa [hsub] at hres

/-- Descending product `∏ i ∈ Finset.Icc 1 k, (a + 1 - i)` modulo `p` as a factorial ratio
`a ! / (a - k)!` when `k ≤ a < p`. -/
theorem prod_Icc_cast_sub_eq_factorial_div {a k : ℕ} (hk : k ≤ a) (ha : a < p) :
    (∏ i ∈ Finset.Icc 1 k, ((a + 1 - i : ℕ) : ZMod p)) =
      ((a ! : ℕ) : ZMod p) / (((a - k)! : ℕ) : ZMod p) := by
  have hbij : (∏ i ∈ Finset.Icc 1 k, ((a + 1 - i : ℕ) : ZMod p)) =
      ∏ j ∈ Finset.Ioc (a - k) a, (j : ZMod p) := by
    refine Finset.prod_bij (fun i _ ↦ a + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_Ioc] at hj
      exact ⟨a + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  exact prod_Ioc_cast_eq_factorial_div (Nat.sub_le a k) ha

end FactorialCancellation

/-- Lucas congruence specialized to adding a multiple of `p`:
`(a * p + b).choose c ≡ b.choose c [MOD p]` whenever `c < p` and `b < p`. -/
theorem choose_prime_mul_add_modEq (p a b c : ℕ) [Fact p.Prime] (hb : b < p) (hc : c < p) :
    (a * p + b).choose c ≡ b.choose c [MOD p] := by
  refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)).trans ?_
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
    Nat.div_eq_of_lt hc, Nat.choose_zero_right, mul_one]

end PaperLib.ZMod

namespace PaperLib.Polynomial

open scoped _root_.Polynomial

section FpIntegral

variable {R : Type*} [Semiring R]

/-- The univariate $\mathbb{F}_p$-integral $\int_{[l]_p} P(x)\,dx$: the coefficient of
$x^{l p - 1}$ in a polynomial $P \in R[X]$. -/
@[expose] def fpIntegral (p l : ℕ) (P : R[X]) : R :=
  P.coeff (l * p - 1)

/-- Definitional unfolding of `PaperLib.Polynomial.fpIntegral`. -/
theorem fpIntegral_def (p l : ℕ) (P : R[X]) :
    fpIntegral p l P = P.coeff (l * p - 1) :=
  rfl

@[simp, grind =]
theorem fpIntegral_add (p l : ℕ) (P Q : R[X]) :
    fpIntegral p l (P + Q) = fpIntegral p l P + fpIntegral p l Q :=
  _root_.Polynomial.coeff_add P Q (l * p - 1)

@[simp, grind =]
theorem fpIntegral_smul {S : Type*} [SMulZeroClass S R]
    (p l : ℕ) (c : S) (P : R[X]) :
    fpIntegral p l (c • P) = c • fpIntegral p l P :=
  AddMonoidAlgebra.coeff_smul_apply c P (l * p - 1)

@[simp, grind =]
theorem fpIntegral_zero (p l : ℕ) : fpIntegral p l (0 : R[X]) = 0 :=
  _root_.Polynomial.coeff_zero _

@[simp, grind =]
theorem fpIntegral_C_mul (p l : ℕ) (c : R) (P : R[X]) :
    fpIntegral p l (_root_.Polynomial.C c * P) = c * fpIntegral p l P :=
  _root_.Polynomial.coeff_C_mul P

@[simp, grind =]
theorem fpIntegral_mul_C (p l : ℕ) (P : R[X]) (c : R) :
    fpIntegral p l (P * _root_.Polynomial.C c) = fpIntegral p l P * c :=
  _root_.Polynomial.coeff_mul_C P (l * p - 1) c

@[simp, grind =]
theorem fpIntegral_sum {ι : Type*} (s : Finset ι) (p l : ℕ) (f : ι → R[X]) :
    fpIntegral p l (∑ i ∈ s, f i) = ∑ i ∈ s, fpIntegral p l (f i) :=
  _root_.Polynomial.finsetSum_coeff s f (l * p - 1)

@[simp, grind =]
theorem fpIntegral_sub {R' : Type*} [Ring R'] (p l : ℕ) (P Q : R'[X]) :
    fpIntegral p l (P - Q) = fpIntegral p l P - fpIntegral p l Q :=
  _root_.Polynomial.coeff_sub P Q (l * p - 1)

@[simp, grind =]
theorem fpIntegral_neg {R' : Type*} [Ring R'] (p l : ℕ) (P : R'[X]) :
    fpIntegral p l (-P) = -fpIntegral p l P :=
  _root_.Polynomial.coeff_neg P (l * p - 1)

/-- A univariate $\mathbb{F}_p$-integral vanishes when `P.natDegree < l * p - 1`. -/
theorem fpIntegral_eq_zero_of_natDegree_lt (p l : ℕ) {P : R[X]}
    (hdeg : P.natDegree < l * p - 1) :
    fpIntegral p l P = 0 :=
  _root_.Polynomial.coeff_eq_zero_of_natDegree_lt hdeg

/-- Shifting a univariate polynomial by $x^k$ shifts the $\mathbb{F}_p$-integral index. -/
theorem fpIntegral_X_pow_mul (p l k : ℕ) (P : R[X]) (hk : k ≤ l * p - 1) :
    fpIntegral p l (_root_.Polynomial.X ^ k * P) = P.coeff (l * p - 1 - k) := by
  rw [fpIntegral_def, _root_.Polynomial.coeff_X_pow_mul']
  exact ite_eq_left hk

/-- Shifting by $x^p$ moves the $[2]_p$-integral back to the $[1]_p$-integral:
$\int_{[2]_p} x^p P(x)\,dx = \int_{[1]_p} P(x)\,dx$ when $1 \le p$. -/
theorem fpIntegral_two_X_pow_prime_mul (p : ℕ) (hp : 1 ≤ p) (P : R[X]) :
    fpIntegral p 2 (_root_.Polynomial.X ^ p * P) = fpIntegral p 1 P := by
  rw [fpIntegral_X_pow_mul p 2 p P (by omega), fpIntegral_def]
  congr 1
  omega

/-- Stokes-like vanishing for univariate $\mathbb{F}_p$-integrals: if `CharP R p`, `1 ≤ p`, and
`1 ≤ l`, then $\int_{[l]_p} P'(x)\,dx = 0$ for every polynomial $P \in R[X]$. -/
theorem fpIntegral_derivative_eq_zero (p : ℕ) [CharP R p] {l : ℕ} (hp : 1 ≤ p) (hl : 1 ≤ l)
    (P : R[X]) :
    fpIntegral p l (_root_.Polynomial.derivative P) = 0 := by
  rw [fpIntegral_def, _root_.Polynomial.coeff_derivative]
  have hsub : l * p - 1 + 1 = l * p := Nat.sub_add_cancel (Nat.mul_pos hl hp)
  have hzero : ((l * p - 1 : ℕ) : R) + 1 = 0 := by
    rw [← Nat.cast_add_one, hsub]
    exact (CharP.cast_eq_zero_iff R p (l * p)).mpr (dvd_mul_left p l)
  rw [hzero, mul_zero]

end FpIntegral

end PaperLib.Polynomial

namespace PaperLib.Finsupp

section PolyFpIntegral

variable {σ M : Type*}

/-- Module-valued multivariate $\mathbb{F}_p$-integral over `[l]_p`: for a finite index type `σ`
and an additive commutative monoid `M`, extracts the coefficient at `(l i * p - 1)_i` of a
finitely supported exponent-to-coefficient map `P : (σ →₀ ℕ) →₀ M`. -/
@[expose] noncomputable def fpIntegral [Finite σ] [AddCommMonoid M] (p : ℕ) (l : σ → ℕ)
    (P : (σ →₀ ℕ) →₀ M) : M :=
  P (_root_.Finsupp.equivFunOnFinite.symm (fun i ↦ l i * p - 1))

/-- Definitional unfolding of `PaperLib.Finsupp.fpIntegral`. -/
theorem fpIntegral_def [Finite σ] [AddCommMonoid M] (p : ℕ) (l : σ → ℕ)
    (P : (σ →₀ ℕ) →₀ M) :
    fpIntegral p l P = P (_root_.Finsupp.equivFunOnFinite.symm (fun i ↦ l i * p - 1)) :=
  rfl

@[simp, grind =]
theorem fpIntegral_add [Finite σ] [AddCommMonoid M] (p : ℕ) (l : σ → ℕ)
    (P Q : (σ →₀ ℕ) →₀ M) :
    fpIntegral p l (P + Q) = fpIntegral p l P + fpIntegral p l Q :=
  add_apply P Q _

@[simp, grind =]
theorem fpIntegral_zero [Finite σ] [AddCommMonoid M] (p : ℕ) (l : σ → ℕ) :
    fpIntegral p l (0 : (σ →₀ ℕ) →₀ M) = 0 :=
  zero_apply _

@[simp, grind =]
theorem fpIntegral_smul [Finite σ] [AddCommMonoid M] {S : Type*} [SMulZeroClass S M]
    (p : ℕ) (l : σ → ℕ) (c : S) (P : (σ →₀ ℕ) →₀ M) :
    fpIntegral p l (c • P) = c • fpIntegral p l P :=
  smul_apply P c _

@[simp, grind =]
theorem fpIntegral_sum [Finite σ] [AddCommMonoid M] {ι : Type*} (s : Finset ι)
    (p : ℕ) (l : σ → ℕ) (f : ι → (σ →₀ ℕ) →₀ M) :
    fpIntegral p l (∑ i ∈ s, f i) = ∑ i ∈ s, fpIntegral p l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem fpIntegral_sub [Finite σ] [AddCommGroup M] (p : ℕ) (l : σ → ℕ)
    (P Q : (σ →₀ ℕ) →₀ M) :
    fpIntegral p l (P - Q) = fpIntegral p l P - fpIntegral p l Q :=
  sub_apply P Q _

@[simp, grind =]
theorem fpIntegral_neg [Finite σ] [AddCommGroup M] (p : ℕ) (l : σ → ℕ)
    (P : (σ →₀ ℕ) →₀ M) :
    fpIntegral p l (-P) = -fpIntegral p l P :=
  neg_apply P _

/-- Coordinate partial derivative on finitely supported module-valued polynomials
`P : (σ →₀ ℕ) →₀ M`, mapping a term `c • x^s` with `0 < s i` to `(s i • c) • x^(s - e_i)`. -/
@[expose] noncomputable def polyPDeriv [AddCommMonoid M] (i : σ)
    (P : (σ →₀ ℕ) →₀ M) : (σ →₀ ℕ) →₀ M :=
  P.sum fun s c ↦ if 0 < s i then _root_.Finsupp.single (s -
    _root_.Finsupp.single i 1) (s i • c) else 0

/-- Definitional unfolding of `PaperLib.Finsupp.polyPDeriv`. -/
theorem polyPDeriv_def [AddCommMonoid M] (i : σ) (P : (σ →₀ ℕ) →₀ M) :
    polyPDeriv i P =
      P.sum fun s c ↦ if 0 < s i then _root_.Finsupp.single (s -
        _root_.Finsupp.single i 1) (s i • c) else 0 :=
  rfl

@[simp, grind =]
theorem polyPDeriv_apply [AddCommMonoid M] (i : σ)
    (P : (σ →₀ ℕ) →₀ M) (m : σ →₀ ℕ) :
    polyPDeriv i P m = (m i + 1) • P (m + _root_.Finsupp.single i 1) := by
  classical
  rw [polyPDeriv_def, _root_.Finsupp.sum_apply, _root_.Finsupp.sum]
  have hterm : ∀ s ∈ P.support,
      (if 0 < s i then _root_.Finsupp.single (s - _root_.Finsupp.single i 1) (s i • P s) else 0) m =
      if s = m + _root_.Finsupp.single i 1 then (m i + 1) • P s else 0 := by
    intro s _
    by_cases hs : 0 < s i
    · rw [ite_eq_left hs, _root_.Finsupp.single_apply]
      by_cases heq : m = s - _root_.Finsupp.single i 1
      · have hs_eq : s = m + _root_.Finsupp.single i 1 := by
          ext j
          have hj := DFunLike.congr_fun heq j
          simp only [_root_.Finsupp.tsub_apply, add_apply,
            _root_.Finsupp.single_apply] at hj ⊢
          by_cases hji : j = i
          · subst hji; simp only [ite_true] at hj ⊢; omega
          · simp only [ite_eq_right hji, Nat.sub_zero, add_zero] at hj ⊢; exact hj.symm
        rw [ite_eq_left heq, ite_eq_left hs_eq, hs_eq, add_apply,
          _root_.Finsupp.single_eq_same]
      · have hs_ne : s ≠ m + _root_.Finsupp.single i 1 := by
          intro h
          apply heq
          subst h
          ext j
          simp only [_root_.Finsupp.tsub_apply, add_apply, Nat.add_sub_cancel]
        rw [ite_eq_right heq, ite_eq_right hs_ne]
    · rw [ite_eq_right hs, zero_apply]
      have hs_ne : s ≠ m + _root_.Finsupp.single i 1 := by
        intro h
        have hi := DFunLike.congr_fun h i
        rw [add_apply, _root_.Finsupp.single_eq_same] at hi
        omega
      rw [ite_eq_right hs_ne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m + _root_.Finsupp.single i 1 ∈ P.support
  · rw [Finset.sum_eq_single (m + _root_.Finsupp.single i 1)
      (fun s _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hm h), ite_eq_left rfl]
  · rw [_root_.Finsupp.notMem_support_iff.mp hm, smul_zero]
    exact Finset.sum_eq_zero fun s hs ↦
      ite_eq_right (fun h : s = m + _root_.Finsupp.single i 1 ↦ hm (h ▸ hs))

/-- Stokes-like vanishing for module-valued multivariate $\mathbb{F}_p$-integrals over any
`ZMod p`-module `M`: if `1 ≤ p` and `1 ≤ l i`, then
`fpIntegral p l (polyPDeriv i P) = 0`. -/
theorem fpIntegral_polyPDeriv_eq_zero [Finite σ] [AddCommMonoid M]
    (p : ℕ) [Module (ZMod p) M] (hp : 1 ≤ p) {l : σ → ℕ} (i : σ) (hi : 1 ≤ l i)
    (P : (σ →₀ ℕ) →₀ M) :
    fpIntegral p l (polyPDeriv i P) = 0 := by
  rw [fpIntegral_def, polyPDeriv_apply]
  set m : σ →₀ ℕ := _root_.Finsupp.equivFunOnFinite.symm (fun j ↦ l j * p - 1)
  have hm_i : m i = l i * p - 1 := rfl
  have hsub : m i + 1 = l i * p := by
    rw [hm_i]
    exact Nat.sub_add_cancel (Nat.mul_pos hi hp)
  rw [hsub, ← Nat.cast_smul_eq_nsmul (ZMod p), Nat.cast_mul, _root_.ZMod.natCast_self, mul_zero,
    zero_smul]

end PolyFpIntegral

end PaperLib.Finsupp

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section FpIntegral

variable {σ R : Type*}

/-- The multivariate $\mathbb{F}_p$-integral
$\int_{[l_1, \dots, l_k]_p} P(x_1, \dots, x_k)\,dx_1 \cdots dx_k$:
for a finite index set `σ`, modulus `p`, and multiplicity tuple `l : σ → ℕ`,
this extracts the coefficient of $\prod_{i \in \sigma} x_i^{l_i p - 1}$ in $P$. -/
@[expose] noncomputable def fpIntegral [Finite σ] [CommSemiring R] (p : ℕ) (l : σ → ℕ)
    (P : MvPolynomial σ R) : R :=
  P.coeff (Finsupp.equivFunOnFinite.symm (fun i ↦ l i * p - 1))

/-- Definitional unfolding of `PaperLib.MvPolynomial.fpIntegral`. -/
theorem fpIntegral_def [Finite σ] [CommSemiring R] (p : ℕ) (l : σ → ℕ) (P : MvPolynomial σ R) :
    fpIntegral p l P = P.coeff (Finsupp.equivFunOnFinite.symm (fun i ↦ l i * p - 1)) :=
  rfl

/-- Compatibility between `PaperLib.MvPolynomial.fpIntegral` and `PaperLib.Finsupp.fpIntegral`. -/
theorem fpIntegral_eq_finsupp [Finite σ] [CommSemiring R] (p : ℕ) (l : σ → ℕ)
    (P : MvPolynomial σ R) :
    fpIntegral p l P = PaperLib.Finsupp.fpIntegral p l P.coeff :=
  rfl

/-- Compatibility between `_root_.MvPolynomial.pderiv` and `PaperLib.Finsupp.polyPDeriv`. -/
theorem coeff_pderiv_eq_polyPDeriv [CommSemiring R] (i : σ)
    (P : MvPolynomial σ R) :
    (pderiv i P).coeff = PaperLib.Finsupp.polyPDeriv i P.coeff := by
  classical
  ext m
  rw [PaperLib.Finsupp.polyPDeriv_apply, coeff_pderiv, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_comm]

@[simp, grind =]
theorem fpIntegral_add [Finite σ] [CommSemiring R] (p : ℕ) (l : σ → ℕ)
    (P Q : MvPolynomial σ R) :
    fpIntegral p l (P + Q) = fpIntegral p l P + fpIntegral p l Q := by
  simp [fpIntegral_def]

@[simp, grind =]
theorem fpIntegral_zero [Finite σ] [CommSemiring R] (p : ℕ) (l : σ → ℕ) :
    fpIntegral p l (0 : MvPolynomial σ R) = 0 := by
  simp [fpIntegral_def]

@[simp, grind =]
theorem fpIntegral_C_mul [Finite σ] [CommSemiring R] (p : ℕ) (l : σ → ℕ) (c : R)
    (P : MvPolynomial σ R) :
    fpIntegral p l (C c * P) = c * fpIntegral p l P := by
  rw [fpIntegral_def, coeff_C_mul, fpIntegral_def]

@[simp, grind =]
theorem fpIntegral_smul [Finite σ] [CommSemiring R] {S : Type*} [SMulZeroClass S R]
    (p : ℕ) (l : σ → ℕ) (c : S) (P : MvPolynomial σ R) :
    fpIntegral p l (c • P) = c • fpIntegral p l P := by
  rw [fpIntegral_def, AddMonoidAlgebra.coeff_smul_apply, fpIntegral_def]

@[simp, grind =]
theorem fpIntegral_sum [Finite σ] [CommSemiring R] {ι : Type*} (s : Finset ι)
    (p : ℕ) (l : σ → ℕ) (f : ι → MvPolynomial σ R) :
    fpIntegral p l (∑ i ∈ s, f i) = ∑ i ∈ s, fpIntegral p l (f i) := by
  rw [fpIntegral_def, coeff_sum]
  rfl

@[simp, grind =]
theorem fpIntegral_sub [Finite σ] [CommRing R] (p : ℕ) (l : σ → ℕ)
    (P Q : MvPolynomial σ R) :
    fpIntegral p l (P - Q) = fpIntegral p l P - fpIntegral p l Q := by
  simp [fpIntegral_def]

@[simp, grind =]
theorem fpIntegral_neg [Finite σ] [CommRing R] (p : ℕ) (l : σ → ℕ) (P : MvPolynomial σ R) :
    fpIntegral p l (-P) = -fpIntegral p l P := by
  simp [fpIntegral_def]

/-- Stokes-like vanishing for multivariate $\mathbb{F}_p$-integrals: if `CharP R p`, `1 ≤ p`,
and `1 ≤ l i`, then `fpIntegral p l (pderiv i P) = 0` for every $P \in R[\sigma]$. -/
theorem fpIntegral_pderiv_eq_zero [Finite σ] [CommSemiring R] (p : ℕ) [CharP R p]
    (hp : 1 ≤ p) {l : σ → ℕ} (i : σ) (hi : 1 ≤ l i) (P : MvPolynomial σ R) :
    fpIntegral p l (pderiv i P) = 0 := by
  classical
  rw [fpIntegral_def, coeff_pderiv]
  set m : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ l j * p - 1)
  have hm_i : m i = l i * p - 1 := rfl
  have hsub : m i + 1 = l i * p := by
    rw [hm_i]
    exact Nat.sub_add_cancel (Nat.mul_pos hi hp)
  have hzero : (m i : R) + 1 = 0 := by
    rw [← Nat.cast_add_one, hsub]
    exact (CharP.cast_eq_zero_iff R p (l i * p)).mpr (dvd_mul_left p (l i))
  rw [hzero, mul_zero]

/-- An $\mathbb{F}_p$-integral vanishes when the degree of `P` in variable `i` is strictly less
than `l i * p - 1`. -/
theorem fpIntegral_eq_zero_of_degreeOf_lt [Finite σ] [CommSemiring R] (p : ℕ) (l : σ → ℕ)
    {P : MvPolynomial σ R} {i : σ} (hdeg : P.degreeOf i < l i * p - 1) :
    fpIntegral p l P = 0 := by
  rw [fpIntegral_def, ← notMem_support_iff]
  refine notMem_support_of_degreeOf_lt i ?_
  simpa using hdeg

/-- An $\mathbb{F}_p$-integral vanishes when the total degree of `P` is strictly less than
`∑ i, (l i * p - 1)`. -/
theorem fpIntegral_eq_zero_of_totalDegree_lt [Fintype σ] [CommSemiring R] (p : ℕ) (l : σ → ℕ)
    {P : MvPolynomial σ R} (hdeg : P.totalDegree < ∑ i : σ, (l i * p - 1)) :
    fpIntegral p l P = 0 := by
  classical
  rw [fpIntegral_def]
  set m : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ l i * p - 1)
  apply coeff_eq_zero_of_totalDegree_lt
  refine lt_of_lt_of_le hdeg ?_
  have hsum : ∑ i : σ, (l i * p - 1) = ∑ i ∈ m.support, m i := by
    rw [← Finset.sum_subset (Finset.subset_univ m.support)]
    · rfl
    · intro i _ hi
      exact Finsupp.notMem_support_iff.mp hi
  exact hsum.le

/-- Functoriality of `PaperLib.MvPolynomial.fpIntegral` under a ring homomorphism on the coefficient
ring.
-/
theorem map_fpIntegral [Finite σ] [CommSemiring R] {S : Type*} [CommSemiring S]
    (f : R →+* S) (p : ℕ) (l : σ → ℕ) (P : MvPolynomial σ R) :
    f (fpIntegral p l P) = fpIntegral p l (map f P) := by
  rw [fpIntegral_def, fpIntegral_def, coeff_map]

/-- Renaming variables by an equivalence `e : σ ≃ τ` transforms `fpIntegral` by precomposing `l`.
-/
theorem fpIntegral_renameEquiv {τ : Type*} [Finite σ] [Finite τ] [CommSemiring R]
    (e : σ ≃ τ) (p : ℕ) (l : τ → ℕ) (P : MvPolynomial σ R) :
    fpIntegral p l (renameEquiv R e P) = fpIntegral p (l ∘ e) P := by
  rw [fpIntegral_def, fpIntegral_def, renameEquiv_apply]
  have hmap : Finsupp.mapDomain e
      (Finsupp.equivFunOnFinite.symm (fun i ↦ (l ∘ e) i * p - 1)) =
      Finsupp.equivFunOnFinite.symm (fun j ↦ l j * p - 1) := by
    ext j
    rw [← e.apply_symm_apply j, Finsupp.mapDomain_apply_of_injective e.injective _ _]
    simp [Function.comp_apply]
  rw [← hmap, coeff_rename_mapDomain e e.injective]

/-- Variable-swap symmetry for 2-variable $\mathbb{F}_p$-integrals. -/
theorem fpIntegral_finTwo_swap [CommSemiring R] (p l₁ l₂ : ℕ) (P : MvPolynomial (Fin 2) R) :
    fpIntegral p ![l₁, l₂] (renameEquiv R (Equiv.swap 0 1) P) =
      fpIntegral p ![l₂, l₁] P := by
  rw [fpIntegral_renameEquiv]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Product of two separated univariate polynomials integrated over `![l₁, l₂]`. -/
theorem fpIntegral_finTwo_mul_eval_X [CommSemiring R] (p l₁ l₂ : ℕ) (P Q : Polynomial R) :
    fpIntegral p ![l₁, l₂] (Polynomial.aeval (X 0) P * Polynomial.aeval (X 1) Q) =
      PaperLib.Polynomial.fpIntegral p l₁ P * PaperLib.Polynomial.fpIntegral p l₂ Q := by
  classical
  rw [fpIntegral_def, PaperLib.Polynomial.fpIntegral_def, PaperLib.Polynomial.fpIntegral_def]
  have hP : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) P =
      ∑ i ∈ P.support, monomial (Finsupp.single 0 i) (P.coeff i) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X,
      C_mul_X_pow_eq_monomial]
  have hQ : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) R) Q =
      ∑ j ∈ Q.support, monomial (Finsupp.single 1 j) (Q.coeff j) := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X,
      C_mul_X_pow_eq_monomial]
  rw [hP, hQ, Finset.sum_mul]
  simp_rw [Finset.mul_sum, coeff_sum, monomial_mul_monomial, coeff_monomial]
  set e₁ := l₁ * p - 1
  set e₂ := l₂ * p - 1
  have hm : ∀ i j,
      (Finsupp.equivFunOnFinite.symm (fun k : Fin 2 ↦ ![l₁, l₂] k * p - 1) =
        Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) ↔
        (i = e₁ ∧ j = e₂) := by
    intro i j
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply] at h0 h1
      exact ⟨by simpa [e₁] using h0.symm, by simpa [e₂] using h1.symm⟩
    · rintro ⟨rfl, rfl⟩
      ext k
      fin_cases k <;> simp [e₁, e₂]
  have hsum_j : ∀ i,
      (∑ j ∈ Q.support,
        if Finsupp.equivFunOnFinite.symm (fun k : Fin 2 ↦ ![l₁, l₂] k * p - 1) =
            Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
        then P.coeff i * Q.coeff j else 0) =
      if i = e₁ then P.coeff e₁ * Q.coeff e₂ else 0 := by
    intro i
    by_cases hi : i = e₁
    · subst hi
      rw [ite_eq_left rfl]
      by_cases he₂ : e₂ ∈ Q.support
      · rw [Finset.sum_eq_single e₂]
        · rw [ite_eq_left ((hm e₁ e₂).mpr ⟨rfl, rfl⟩)]
        · intro j _ hj
          exact ite_eq_right fun h ↦ hj ((hm e₁ j).mp h).2
        · intro h
          exact False.elim (h he₂)
      · have hq0 : Q.coeff e₂ = 0 := Polynomial.notMem_support_iff.mp he₂
        rw [hq0, mul_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact ite_eq_right fun h ↦ he₂ (by rw [← ((hm e₁ j).mp h).2]; exact hj)
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right fun h ↦ hi ((hm i j).mp h).1
  simp_rw [hsum_j]
  by_cases he₁ : e₁ ∈ P.support
  · rw [Finset.sum_eq_single e₁]
    · exact ite_eq_left rfl
    · intro i _ hi
      exact ite_eq_right hi
    · intro h
      exact False.elim (h he₁)
  · have hp0 : P.coeff e₁ = 0 := Polynomial.notMem_support_iff.mp he₁
    rw [hp0, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact ite_eq_right fun h ↦ he₁ (by rw [← h]; exact hi)

/-- Specialization of `PaperLib.MvPolynomial.fpIntegral_finTwo_mul_eval_X` when both variables are
the
same univariate polynomial `P` evaluated at `X 0` and `X 1` with equal cycle `[l, l]`. -/
theorem fpIntegral_finTwo_mul_eval_X_self [CommSemiring R] (p l : ℕ) (P : Polynomial R) :
    fpIntegral p ![l, l] (Polynomial.aeval (X 0) P * Polynomial.aeval (X 1) P) =
      PaperLib.Polynomial.fpIntegral p l P ^ 2 := by
  rw [fpIntegral_finTwo_mul_eval_X, sq]

end FpIntegral

end PaperLib.MvPolynomial

section Examples

open scoped Nat

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ((2 ! : ℕ) : ZMod 7) * ((4 ! : ℕ) : ZMod 7) = (-1 : ZMod 7) ^ 3 := by
  intro _
  exact PaperLib.ZMod.factorial_mul_factorial_eq_neg_one_pow (p := 7) (a := 2) (b := 4) rfl

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ((10 ! / 7 : ℕ) : ZMod 7) = -((3 ! : ℕ) : ZMod 7) := by
  intro _
  exact PaperLib.ZMod.factorial_div_prime_eq_neg_factorial_sub (p := 7) (m := 10) (by decide)

example :
    PaperLib.Polynomial.fpIntegral 7 1
      (Polynomial.derivative
        ((Polynomial.X : Polynomial (ZMod 7)) ^ 7 + 3 * Polynomial.X ^ 2)) = 0 := by
  exact PaperLib.Polynomial.fpIntegral_derivative_eq_zero 7 (by decide) (by decide) _

end Examples
