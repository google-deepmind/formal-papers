module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic

/-!
# Huxley--Nair Padé Approximation Polynomials and Bivariate Homogenization

This module formalizes the explicit integer Padé approximation polynomials $P_{r,l}(X)$ and
$Q_{r,l}(X)$ of degree $l - 1$ to the binomial power $(1 - X)^r$, proves their coefficient sign and
degree formulas, establishes the exact algebraic vanishing order
$X^{2l - 1} \mid P_{r,l}(X)(1 - X)^r - Q_{r,l}(X)$ for $1 \le l \le r$ together with the resulting
real approximation bound on $[-1, 1]$, and develops the bivariate homogenization and univariate
step-difference root-counting API used in rational-approximation spacing arguments.

## Main declarations

- `Polynomial.huxleyNairP`, `Polynomial.huxleyNairQ`, `Polynomial.coeff_huxleyNairP`,
  `Polynomial.coeff_huxleyNairQ`, `Polynomial.huxleyNairP_zero_right`,
  `Polynomial.huxleyNairQ_zero_right`, `Polynomial.huxleyNairP_one_right`,
  `Polynomial.huxleyNairQ_one_right`: explicit integer Padé numerator and denominator polynomials
  of $(1 - X)^r$ of length parameter $l$, their coefficients, and boundary values at $l = 0, 1$.
- `Polynomial.coeff_huxleyNairP_pos`, `Polynomial.coeff_huxleyNairQ_ne_zero`,
  `Polynomial.huxleyNairP_ne_zero`, `Polynomial.huxleyNairQ_ne_zero`,
  `Polynomial.natDegree_huxleyNairP`, `Polynomial.natDegree_huxleyNairQ`,
  `Polynomial.leadingCoeff_huxleyNairP_pos`, `Polynomial.leadingCoeff_huxleyNairQ_ne_zero`:
  positivity and nonvanishing of coefficients below $l$, exact degrees $l - 1$ for $1 \le l$, and
  nonvanishing leading coefficients.
- `Polynomial.coeff_huxleyNairP_mul_sub_huxleyNairQ_eq_zero`,
  `Polynomial.X_pow_dvd_huxleyNairP_mul_sub_huxleyNairQ`,
  `Polynomial.exists_pos_abs_eval_huxleyNairP_mul_sub_le`: hypergeometric differential-operator
  proof of the Padé divisibility $X^{2l - 1} \mid P_{r,l}(X)(1 - X)^r - Q_{r,l}(X)$ for
  $1 \le l \le r$ and real approximation error $O(|x|^{2l - 1})$ on $|x| \le 1$.
- `Polynomial.homogenize2`, `Polynomial.homogenize2_eq_eval_real`, `Polynomial.homogenize2Poly`,
  `Polynomial.homogStepPoly`, `Polynomial.eval_homogStepPoly`,
  `Polynomial.natDegree_homogStepPoly_le`, `Polynomial.coeff_homogStepPoly_two_mul_sub_two`,
  `Polynomial.homogStepPoly_ne_zero`, `Polynomial.natDegree_homogStepPoly`,
  `Polynomial.card_roots_homogStepPoly_le`,
  `Polynomial.card_filter_eval_homogStepPoly_eq_zero_le`,
  `Polynomial.card_filter_homogenize2_step_eq_le`,
  `Polynomial.homogStepPoly_huxleyNair_ne_zero`,
  `Polynomial.card_filter_huxleyNair_homogenize2_step_eq_le`: binary homogenization of integer
  polynomials, exact relation to real rational evaluation, univariate polynomial lift of the
  step-difference determinant, top-degree coefficient formula
  $\mathrm{lc}(P)\,\mathrm{lc}(Q)\,(n_2 - n_1)$, and $2l - 2$ integer-root bounds.
- `Polynomial.huxleyNairP_two_two`, `Polynomial.huxleyNairQ_two_two`,
  `Polynomial.huxleyNairP_two_two_mul_sub_huxleyNairQ_two_two`, `Polynomial.huxleyNair_two_two`,
  `Polynomial.not_X_pow_four_dvd_huxleyNair_two_two`,
  `Polynomial.not_X_pow_three_dvd_huxleyNair_one_two`: concrete positive and sharpness witnesses
  at $(r, l) = (2, 2)$ and $(r, l) = (1, 2)$.

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section HuxleyNairPolynomials

/-- The Huxley--Nair Padé denominator polynomial $P_{r,l}(X) \in \mathbb{Z}[X]$ of length $l$ for
$(1 - X)^r$, defined by
$$P_{r,l}(X) = \sum_{j=0}^{l-1} \binom{r - l + j}{j} \binom{2l - 2 - j}{l - 1 - j} X^j.$$ -/
noncomputable def huxleyNairP (r l : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range l,
    Polynomial.C
      (((Nat.choose (r - l + j) j * Nat.choose (2 * l - 2 - j) (l - 1 - j) : ℕ) : ℤ)) *
      Polynomial.X ^ j

/-- Explicit sum unfolding of `Polynomial.huxleyNairP`. -/
lemma huxleyNairP_def (r l : ℕ) :
    huxleyNairP r l =
      ∑ j ∈ Finset.range l,
        Polynomial.C
          (((Nat.choose (r - l + j) j * Nat.choose (2 * l - 2 - j) (l - 1 - j) : ℕ) : ℤ)) *
          Polynomial.X ^ j := by
  rw [huxleyNairP]

/-- The Huxley--Nair Padé numerator polynomial $Q_{r,l}(X) \in \mathbb{Z}[X]$ of length $l$ for
$(1 - X)^r$, defined by
$$Q_{r,l}(X) = \sum_{m=0}^{l-1} (-1)^m \binom{r + l - 1}{m} \binom{2l - 2 - m}{l - 1 - m} X^m.$$ -/
noncomputable def huxleyNairQ (r l : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range l,
    Polynomial.C
      ((-1 : ℤ) ^ m *
        ((Nat.choose (r + l - 1) m * Nat.choose (2 * l - 2 - m) (l - 1 - m) : ℕ) : ℤ)) *
      Polynomial.X ^ m

/-- Explicit sum unfolding of `Polynomial.huxleyNairQ`. -/
lemma huxleyNairQ_def (r l : ℕ) :
    huxleyNairQ r l =
      ∑ m ∈ Finset.range l,
        Polynomial.C
          ((-1 : ℤ) ^ m *
            ((Nat.choose (r + l - 1) m * Nat.choose (2 * l - 2 - m) (l - 1 - m) : ℕ) : ℤ)) *
          Polynomial.X ^ m := by
  rw [huxleyNairQ]

/-- The $n$-th coefficient of `Polynomial.huxleyNairP`. -/
@[simp, grind =]
lemma coeff_huxleyNairP (r l n : ℕ) :
    (huxleyNairP r l).coeff n =
      if n < l then
        ((Nat.choose (r - l + n) n * Nat.choose (2 * l - 2 - n) (l - 1 - n) : ℕ) : ℤ)
      else 0 := by
  rw [huxleyNairP, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  simp

/-- The $n$-th coefficient of `Polynomial.huxleyNairQ`. -/
@[simp, grind =]
lemma coeff_huxleyNairQ (r l n : ℕ) :
    (huxleyNairQ r l).coeff n =
      if n < l then
        (-1 : ℤ) ^ n *
          ((Nat.choose (r + l - 1) n * Nat.choose (2 * l - 2 - n) (l - 1 - n) : ℕ) : ℤ)
      else 0 := by
  rw [huxleyNairQ, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  simp

/-- At length $l = 0$, `Polynomial.huxleyNairP` is the zero polynomial. -/
@[simp, grind =]
lemma huxleyNairP_zero_right (r : ℕ) : huxleyNairP r 0 = 0 := by
  simp [huxleyNairP]

/-- At length $l = 0$, `Polynomial.huxleyNairQ` is the zero polynomial. -/
@[simp, grind =]
lemma huxleyNairQ_zero_right (r : ℕ) : huxleyNairQ r 0 = 0 := by
  simp [huxleyNairQ]

/-- At length $l = 1$, `Polynomial.huxleyNairP` is the constant polynomial $1$. -/
lemma huxleyNairP_one_right (r : ℕ) : huxleyNairP r 1 = 1 := by
  simp [huxleyNairP]

/-- At length $l = 1$, `Polynomial.huxleyNairQ` is the constant polynomial $1$. -/
lemma huxleyNairQ_one_right (r : ℕ) : huxleyNairQ r 1 = 1 := by
  simp [huxleyNairQ]

/-- Every coefficient of `Polynomial.huxleyNairP r l` of index $j < l$ is strictly positive. -/
lemma coeff_huxleyNairP_pos {r l j : ℕ} (hj : j < l) :
    0 < (huxleyNairP r l).coeff j := by
  rw [coeff_huxleyNairP, ite_eq_left hj]
  exact_mod_cast Nat.mul_pos (Nat.choose_pos (Nat.le_add_left j (r - l)))
    (Nat.choose_pos (by omega))

/-- Every coefficient of `Polynomial.huxleyNairQ r l` of index $m < l$ is nonzero. -/
lemma coeff_huxleyNairQ_ne_zero {r l m : ℕ} (hm : m < l) :
    (huxleyNairQ r l).coeff m ≠ 0 := by
  rw [coeff_huxleyNairQ, ite_eq_left hm]
  apply mul_ne_zero (pow_ne_zero m (by norm_num))
  have hpos : 0 < Nat.choose (r + l - 1) m * Nat.choose (2 * l - 2 - m) (l - 1 - m) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  exact_mod_cast hpos.ne'

/-- For $1 \le l$, `Polynomial.huxleyNairP r l` is nonzero. -/
lemma huxleyNairP_ne_zero {r l : ℕ} (hl : 1 ≤ l) : huxleyNairP r l ≠ 0 := by
  intro h
  have hc := coeff_huxleyNairP_pos (r := r) (l := l) (j := l - 1) (by omega)
  rw [h, coeff_zero] at hc
  exact lt_irrefl 0 hc

/-- For $1 \le l$, `Polynomial.huxleyNairQ r l` is nonzero. -/
lemma huxleyNairQ_ne_zero {r l : ℕ} (hl : 1 ≤ l) : huxleyNairQ r l ≠ 0 := by
  intro h
  have hc := coeff_huxleyNairQ_ne_zero (r := r) (l := l) (m := l - 1) (by omega)
  rw [h, coeff_zero] at hc
  exact hc rfl

/-- For $1 \le l$, `Polynomial.huxleyNairP r l` has exact degree $l - 1$. -/
theorem natDegree_huxleyNairP {r l : ℕ} (hl : 1 ≤ l) :
    (huxleyNairP r l).natDegree = l - 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_huxleyNairP, ite_eq_right (by omega)]
  · exact le_natDegree_of_ne_zero (coeff_huxleyNairP_pos (by omega)).ne'

/-- For $1 \le l$, `Polynomial.huxleyNairQ r l` has exact degree $l - 1$. -/
theorem natDegree_huxleyNairQ {r l : ℕ} (hl : 1 ≤ l) :
    (huxleyNairQ r l).natDegree = l - 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_huxleyNairQ, ite_eq_right (by omega)]
  · exact le_natDegree_of_ne_zero (coeff_huxleyNairQ_ne_zero (by omega))

/-- For $1 \le l$, the leading coefficient of `Polynomial.huxleyNairP r l` is strictly positive. -/
theorem leadingCoeff_huxleyNairP_pos {r l : ℕ} (hl : 1 ≤ l) :
    0 < (huxleyNairP r l).leadingCoeff := by
  rw [leadingCoeff, natDegree_huxleyNairP hl]
  exact coeff_huxleyNairP_pos (by omega)

/-- For $1 \le l$, the leading coefficient of `Polynomial.huxleyNairQ r l` is nonzero. -/
theorem leadingCoeff_huxleyNairQ_ne_zero {r l : ℕ} (hl : 1 ≤ l) :
    (huxleyNairQ r l).leadingCoeff ≠ 0 := by
  rw [leadingCoeff, natDegree_huxleyNairQ hl]
  exact coeff_huxleyNairQ_ne_zero (by omega)

end HuxleyNairPolynomials

section PadeApproximation

/-- Auxiliary hypergeometric second-order linear differential operator
$L_{a,b,c}(f) = (X - X^2) f'' + (a X - c) f' + b f$ on $\mathbb{Z}[X]$. -/
private noncomputable def padeDiffOp (a b c : ℤ) (f : Polynomial ℤ) : Polynomial ℤ :=
  (X - X ^ 2) * derivative (derivative f) +
    (C a * X - C c) * derivative f + C b * f

private lemma padeDiffOp_sub (a b c : ℤ) (f g : Polynomial ℤ) :
    padeDiffOp a b c (f - g) = padeDiffOp a b c f - padeDiffOp a b c g := by
  simp only [padeDiffOp, map_sub]
  ring

private lemma coeff_X_sub_X_sq_mul_deriv_deriv (f : Polynomial ℤ) (m : ℕ) :
    (((X - X ^ 2) * derivative (derivative f)).coeff m) =
      (m : ℤ) * ((m : ℤ) + 1) * f.coeff (m + 1) -
        (m : ℤ) * ((m : ℤ) - 1) * f.coeff m := by
  rcases m with _ | _ | k
  · simp [sub_mul]
  · simp [sub_mul, pow_two, mul_assoc, coeff_derivative]
    ring
  · simp [sub_mul, pow_two, mul_assoc, coeff_X_mul, coeff_derivative]
    ring

private lemma coeff_X_mul_deriv (f : Polynomial ℤ) (m : ℕ) :
    (X * derivative f).coeff m = (m : ℤ) * f.coeff m := by
  rcases m with _ | k
  · simp
  · simp [coeff_derivative]
    ring

private lemma coeff_padeDiffOp (a b c : ℤ) (f : Polynomial ℤ) (m : ℕ) :
    (padeDiffOp a b c f).coeff m =
      ((m : ℤ) + 1) * ((m : ℤ) - c) * f.coeff (m + 1) +
        (-(m : ℤ) * ((m : ℤ) - 1) + a * (m : ℤ) + b) * f.coeff m := by
  rw [padeDiffOp, sub_mul (C a * X) (C c), mul_assoc (C a) X (derivative f)]
  simp only [coeff_add, coeff_sub, coeff_X_sub_X_sq_mul_deriv_deriv,
    coeff_C_mul, coeff_X_mul_deriv, coeff_derivative]
  ring

private lemma deriv_one_sub_X : derivative (1 - X : Polynomial ℤ) = -1 := by
  simp

private lemma padeDiffOp_conj_one_sub_X_pow (r l : ℕ) (hr : 1 ≤ r) (u : Polynomial ℤ) :
    padeDiffOp ((r : ℤ) + 2 * l - 3) (-((l : ℤ) - 1) * ((r : ℤ) + l - 1))
      (2 * (l : ℤ) - 2) (u * (1 - X) ^ r) =
      (1 - X) ^ r *
        padeDiffOp (2 * (l : ℤ) - 3 - r) (((l : ℤ) - 1) * ((r : ℤ) - l + 1))
          (2 * (l : ℤ) - 2) u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rcases k with _ | m
  · simp only [Nat.zero_add, pow_one, padeDiffOp, derivative_mul, map_add, map_sub,
      map_mul, map_neg, derivative_one, derivative_zero, derivative_X, C_1, C_ofNat,
      C_eq_natCast]
    push_cast
    ring
  · have hd1 : derivative ((1 - X : Polynomial ℤ) ^ (m + 2)) =
        -((m + 2 : ℕ) : Polynomial ℤ) * (1 - X) ^ (m + 1) := by
      rw [derivative_pow, show m + 2 - 1 = m + 1 by omega, deriv_one_sub_X, C_eq_natCast]
      ring
    have hd2 : derivative (derivative ((1 - X : Polynomial ℤ) ^ (m + 2))) =
        ((m + 2 : ℕ) : Polynomial ℤ) * ((m + 1 : ℕ) : Polynomial ℤ) * (1 - X) ^ m := by
      rw [hd1, derivative_mul, derivative_neg, ← C_eq_natCast, derivative_C,
        neg_zero, zero_mul, zero_add, derivative_pow, show m + 1 - 1 = m by omega,
        deriv_one_sub_X]
      simp only [C_eq_natCast]
      ring
    have hmul2 : derivative (derivative (u * (1 - X) ^ (m + 2))) =
        derivative (derivative u) * (1 - X) ^ (m + 2) +
          2 * derivative u * (-((m + 2 : ℕ) : Polynomial ℤ) * (1 - X) ^ (m + 1)) +
          u * (((m + 2 : ℕ) : Polynomial ℤ) * ((m + 1 : ℕ) : Polynomial ℤ) * (1 - X) ^ m) := by
      rw [derivative_mul, hd1, map_add, derivative_mul, derivative_mul, hd1]
      have hsub : derivative (-((m + 2 : ℕ) : Polynomial ℤ) * (1 - X) ^ (m + 1)) =
          ((m + 2 : ℕ) : Polynomial ℤ) * ((m + 1 : ℕ) : Polynomial ℤ) * (1 - X) ^ m := by
        rw [← hd1, hd2]
      rw [hsub]
      ring
    simp only [padeDiffOp, hmul2]
    rw [derivative_mul, hd1]
    simp only [map_add, map_sub, map_mul, map_neg, C_1, C_ofNat, C_eq_natCast]
    push_cast
    ring

private lemma choose_step_huxleyNair_second {l m : ℕ} (hm : m + 1 < l) :
    (2 * l - 2 - m) * Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1)) =
      Nat.choose (2 * l - 2 - m) (l - 1 - m) * (l - 1 - m) := by
  have h1 : 2 * l - 2 - m = (2 * l - 2 - (m + 1)) + 1 := by omega
  have h2 : l - 1 - m = (l - 1 - (m + 1)) + 1 := by omega
  rw [h1, h2]
  simpa [Nat.add_comm] using
    (Nat.add_one_mul_choose_eq (2 * l - 2 - (m + 1)) (l - 1 - (m + 1)))

private lemma padeDiffOp_huxleyNairP_eq_zero {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    padeDiffOp (2 * (l : ℤ) - 3 - r) (((l : ℤ) - 1) * ((r : ℤ) - l + 1))
      (2 * (l : ℤ) - 2) (huxleyNairP r l) = 0 := by
  ext m
  rw [coeff_zero, coeff_padeDiffOp]
  by_cases hm1 : m + 1 < l
  · have hm : m < l := by omega
    rw [coeff_huxleyNairP, ite_eq_left hm1, coeff_huxleyNairP, ite_eq_left hm]
    have hch1 : Nat.choose (r - l + (m + 1)) (m + 1) * (m + 1) =
        Nat.choose (r - l + m) m * (r - l + 1 + m) := by
      have hidx : r - l + (m + 1) = (r - l + m) + 1 := by omega
      rw [hidx]
      have := Nat.add_one_mul_choose_eq (r - l + m) m
      linarith
    have hch2 := choose_step_huxleyNair_second hm1
    have hnat :
        ((m + 1) * (2 * l - 2 - m)) *
          (Nat.choose (r - l + (m + 1)) (m + 1) *
            Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1))) =
        ((l - 1 - m) * (r - l + 1 + m)) *
          (Nat.choose (r - l + m) m * Nat.choose (2 * l - 2 - m) (l - 1 - m)) := by
      calc
        ((m + 1) * (2 * l - 2 - m)) *
            (Nat.choose (r - l + (m + 1)) (m + 1) *
              Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1)))
          = (Nat.choose (r - l + (m + 1)) (m + 1) * (m + 1)) *
              ((2 * l - 2 - m) *
                Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1))) := by ring
        _ = (Nat.choose (r - l + m) m * (r - l + 1 + m)) *
              (Nat.choose (2 * l - 2 - m) (l - 1 - m) * (l - 1 - m)) := by
              rw [hch1, hch2]
        _ = ((l - 1 - m) * (r - l + 1 + m)) *
              (Nat.choose (r - l + m) m *
                Nat.choose (2 * l - 2 - m) (l - 1 - m)) := by ring
    let N₁ : ℤ := ((Nat.choose (r - l + (m + 1)) (m + 1) *
      Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1)) : ℕ) : ℤ)
    let N₀ : ℤ := ((Nat.choose (r - l + m) m *
      Nat.choose (2 * l - 2 - m) (l - 1 - m) : ℕ) : ℤ)
    change ((m : ℤ) + 1) * ((m : ℤ) - (2 * (l : ℤ) - 2)) * N₁ +
      (-(m : ℤ) * ((m : ℤ) - 1) + (2 * (l : ℤ) - 3 - r) * (m : ℤ) +
        ((l : ℤ) - 1) * ((r : ℤ) - l + 1)) * N₀ = 0
    have hcast : ((m : ℤ) + 1) * (2 * (l : ℤ) - 2 - m) * N₁ =
        ((l : ℤ) - 1 - m) * ((r : ℤ) - l + 1 + m) * N₀ := by
      have hc := congrArg (Nat.cast (R := ℤ)) hnat
      change (((m + 1) * (2 * l - 2 - m) : ℕ) : ℤ) * N₁ =
        (((l - 1 - m) * (r - l + 1 + m) : ℕ) : ℤ) * N₀ at hc
      have hm_le : m ≤ 2 * l - 2 := by omega
      have hm_le' : m ≤ l - 1 := by omega
      have h2l : 2 ≤ 2 * l := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hm_le,
        Nat.cast_sub h2l, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm_le', Nat.cast_sub hl,
        Nat.cast_one, Nat.cast_add, Nat.cast_add, Nat.cast_sub hlr, Nat.cast_one] at hc
      exact hc
    calc
      ((m : ℤ) + 1) * ((m : ℤ) - (2 * (l : ℤ) - 2)) * N₁ +
          (-(m : ℤ) * ((m : ℤ) - 1) + (2 * (l : ℤ) - 3 - r) * (m : ℤ) +
            ((l : ℤ) - 1) * ((r : ℤ) - l + 1)) * N₀
        = -(((m : ℤ) + 1) * (2 * (l : ℤ) - 2 - m) * N₁ -
            ((l : ℤ) - 1 - m) * ((r : ℤ) - l + 1 + m) * N₀) := by ring
      _ = 0 := by rw [hcast, sub_self, neg_zero]
  · rw [coeff_huxleyNairP, ite_eq_right hm1, mul_zero, zero_add]
    by_cases hm : m < l
    · have hmeq : m = l - 1 := by omega
      subst hmeq
      have hl1 : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
      rw [hl1]
      ring
    · rw [coeff_huxleyNairP, ite_eq_right hm, mul_zero]

private lemma padeDiffOp_huxleyNairQ_eq_zero {r l : ℕ} (hl : 1 ≤ l) :
    padeDiffOp ((r : ℤ) + 2 * l - 3) (-((l : ℤ) - 1) * ((r : ℤ) + l - 1))
      (2 * (l : ℤ) - 2) (huxleyNairQ r l) = 0 := by
  ext m
  rw [coeff_zero, coeff_padeDiffOp]
  by_cases hm1 : m + 1 < l
  · have hm : m < l := by omega
    rw [coeff_huxleyNairQ, ite_eq_left hm1, coeff_huxleyNairQ, ite_eq_left hm]
    have hch1 : Nat.choose (r + l - 1) (m + 1) * (m + 1) =
        Nat.choose (r + l - 1) m * (r + l - 1 - m) :=
      Nat.choose_succ_right_eq (r + l - 1) m
    have hch2 := choose_step_huxleyNair_second hm1
    have hnat :
        ((m + 1) * (2 * l - 2 - m)) *
          (Nat.choose (r + l - 1) (m + 1) *
            Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1))) =
        ((l - 1 - m) * (r + l - 1 - m)) *
          (Nat.choose (r + l - 1) m * Nat.choose (2 * l - 2 - m) (l - 1 - m)) := by
      calc
        ((m + 1) * (2 * l - 2 - m)) *
            (Nat.choose (r + l - 1) (m + 1) *
              Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1)))
          = (Nat.choose (r + l - 1) (m + 1) * (m + 1)) *
              ((2 * l - 2 - m) *
                Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1))) := by ring
        _ = (Nat.choose (r + l - 1) m * (r + l - 1 - m)) *
              (Nat.choose (2 * l - 2 - m) (l - 1 - m) * (l - 1 - m)) := by
              rw [hch1, hch2]
        _ = ((l - 1 - m) * (r + l - 1 - m)) *
              (Nat.choose (r + l - 1) m *
                Nat.choose (2 * l - 2 - m) (l - 1 - m)) := by ring
    let M₁ : ℤ := ((Nat.choose (r + l - 1) (m + 1) *
      Nat.choose (2 * l - 2 - (m + 1)) (l - 1 - (m + 1)) : ℕ) : ℤ)
    let M₀ : ℤ := ((Nat.choose (r + l - 1) m *
      Nat.choose (2 * l - 2 - m) (l - 1 - m) : ℕ) : ℤ)
    change ((m : ℤ) + 1) * ((m : ℤ) - (2 * (l : ℤ) - 2)) * ((-1 : ℤ) ^ (m + 1) * M₁) +
      (-(m : ℤ) * ((m : ℤ) - 1) + ((r : ℤ) + 2 * l - 3) * (m : ℤ) +
        -((l : ℤ) - 1) * ((r : ℤ) + l - 1)) * ((-1 : ℤ) ^ m * M₀) = 0
    have hcast : ((m : ℤ) + 1) * (2 * (l : ℤ) - 2 - m) * M₁ =
        ((l : ℤ) - 1 - m) * ((r : ℤ) + l - 1 - m) * M₀ := by
      have hc := congrArg (Nat.cast (R := ℤ)) hnat
      change (((m + 1) * (2 * l - 2 - m) : ℕ) : ℤ) * M₁ =
        (((l - 1 - m) * (r + l - 1 - m) : ℕ) : ℤ) * M₀ at hc
      have hm_le : m ≤ 2 * l - 2 := by omega
      have hm_le' : m ≤ l - 1 := by omega
      have hm_le'' : m ≤ r + l - 1 := by omega
      have hrl1 : 1 ≤ r + l := by omega
      have h2l : 2 ≤ 2 * l := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hm_le,
        Nat.cast_sub h2l, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm_le', Nat.cast_sub hl,
        Nat.cast_one, Nat.cast_sub hm_le'', Nat.cast_sub hrl1, Nat.cast_add,
        Nat.cast_one] at hc
      exact hc
    rw [pow_succ]
    calc
      ((m : ℤ) + 1) * ((m : ℤ) - (2 * (l : ℤ) - 2)) * ((-1 : ℤ) ^ m * -1 * M₁) +
          (-(m : ℤ) * ((m : ℤ) - 1) + ((r : ℤ) + 2 * l - 3) * (m : ℤ) +
            -((l : ℤ) - 1) * ((r : ℤ) + l - 1)) * ((-1 : ℤ) ^ m * M₀)
        = (-1 : ℤ) ^ m * (((m : ℤ) + 1) * (2 * (l : ℤ) - 2 - m) * M₁ -
            ((l : ℤ) - 1 - m) * ((r : ℤ) + l - 1 - m) * M₀) := by ring
      _ = 0 := by rw [hcast, sub_self, mul_zero]
  · rw [coeff_huxleyNairQ, ite_eq_right hm1, mul_zero, zero_add]
    by_cases hm : m < l
    · have hmeq : m = l - 1 := by omega
      subst hmeq
      have hl1 : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
      rw [hl1]
      ring
    · rw [coeff_huxleyNairQ, ite_eq_right hm, mul_zero]

/-- For $1 \le l \le r$, every coefficient of index $n < 2l - 1$ in the Padé remainder
$P_{r,l}(X)(1 - X)^r - Q_{r,l}(X)$ vanishes. -/
theorem coeff_huxleyNairP_mul_sub_huxleyNairQ_eq_zero {r l n : ℕ}
    (hl : 1 ≤ l) (hlr : l ≤ r) (hn : n < 2 * l - 1) :
    (huxleyNairP r l * (1 - X) ^ r - huxleyNairQ r l).coeff n = 0 := by
  let E := huxleyNairP r l * (1 - X) ^ r - huxleyNairQ r l
  change E.coeff n = 0
  have hr : 1 ≤ r := hl.trans hlr
  have hLE : padeDiffOp ((r : ℤ) + 2 * l - 3) (-((l : ℤ) - 1) * ((r : ℤ) + l - 1))
      (2 * (l : ℤ) - 2) E = 0 := by
    rw [padeDiffOp_sub, padeDiffOp_conj_one_sub_X_pow r l hr,
      padeDiffOp_huxleyNairP_eq_zero hl hlr, mul_zero,
      padeDiffOp_huxleyNairQ_eq_zero hl, sub_zero]
  induction n with
  | zero =>
    have h0 : ((1 - X : Polynomial ℤ) ^ r).coeff 0 = 1 := by
      have heval : eval 0 ((1 - X : Polynomial ℤ) ^ r) = 1 := by simp
      rwa [eval_eq_sum_range, Finset.sum_eq_single 0
        (fun b _ hb ↦ by simp [zero_pow hb]) (by simp), pow_zero, mul_one] at heval
    simp [E, mul_coeff_zero, h0, show 0 < l by omega]
  | succ k ih =>
    have hk : k < 2 * l - 1 := by omega
    have ihk := ih hk
    have hc := congrArg (fun p ↦ p.coeff k) hLE
    rw [coeff_zero, coeff_padeDiffOp, ihk, mul_zero, add_zero] at hc
    have hfac : ((k : ℤ) + 1) * ((k : ℤ) - (2 * (l : ℤ) - 2)) ≠ 0 :=
      mul_ne_zero (by omega) (by omega)
    exact (mul_eq_zero.mp hc).resolve_left hfac

/-- The Huxley--Nair Padé approximation identity: for $1 \le l \le r$, $X^{2l - 1}$ divides
$P_{r,l}(X)(1 - X)^r - Q_{r,l}(X)$ in $\mathbb{Z}[X]$. -/
theorem X_pow_dvd_huxleyNairP_mul_sub_huxleyNairQ {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    (Polynomial.X : Polynomial ℤ) ^ (2 * l - 1) ∣
      Polynomial.huxleyNairP r l * (1 - Polynomial.X) ^ r - Polynomial.huxleyNairQ r l := by
  rw [X_pow_dvd_iff]
  exact fun n hn ↦ coeff_huxleyNairP_mul_sub_huxleyNairQ_eq_zero hl hlr hn

/-- Quantitative real Padé error bound on $[-1, 1]$: for $1 \le l \le r$, there exists a constant
$C > 0$ such that $|P_{r,l}(x)(1 - x)^r - Q_{r,l}(x)| \le C |x|^{2l - 1}$ for all $|x| \le 1$. -/
theorem exists_pos_abs_eval_huxleyNairP_mul_sub_le {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |x| ≤ 1 →
      |Polynomial.eval x ((Polynomial.huxleyNairP r l).map (Int.castRingHom ℝ)) * (1 - x) ^ r -
        Polynomial.eval x ((Polynomial.huxleyNairQ r l).map (Int.castRingHom ℝ))| ≤
          C * |x| ^ (2 * l - 1) := by
  obtain ⟨R, hR⟩ := X_pow_dvd_huxleyNairP_mul_sub_huxleyNairQ hl hlr
  let S : ℝ := ∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i : ℝ)|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨1 + S, by linarith, fun x hx ↦ ?_⟩
  have hmap := congrArg (fun p : Polynomial ℤ ↦ eval x (p.map (Int.castRingHom ℝ))) hR
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X, eval_sub, eval_mul, eval_pow, eval_one, eval_X] at hmap
  rw [hmap, abs_mul, abs_pow]
  have hR_eval : eval x (R.map (Int.castRingHom ℝ)) =
      ∑ i ∈ Finset.range (R.natDegree + 1), (R.coeff i : ℝ) * x ^ i := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_map, eq_intCast]
  have hR_bound : |eval x (R.map (Int.castRingHom ℝ))| ≤ 1 + S := by
    rw [hR_eval]
    calc
      |∑ i ∈ Finset.range (R.natDegree + 1), (R.coeff i : ℝ) * x ^ i|
        ≤ ∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i : ℝ) * x ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i : ℝ)| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hx)
      _ ≤ 1 + S := by linarith
  calc
    |x| ^ (2 * l - 1) * |eval x (R.map (Int.castRingHom ℝ))|
      = |eval x (R.map (Int.castRingHom ℝ))| * |x| ^ (2 * l - 1) := mul_comm _ _
    _ ≤ (1 + S) * |x| ^ (2 * l - 1) :=
        mul_le_mul_of_nonneg_right hR_bound (pow_nonneg (abs_nonneg x) _)

end PadeApproximation

section Homogenization

/-- Degree-$d$ binary homogenization of an integer polynomial $P \in \mathbb{Z}[X]$ evaluated at
$(a, b) \in \mathbb{Z}^2$:
$$\mathrm{homogenize2}(P, d, a, b) = \sum_{j=0}^d P_j a^j b^{d - j}.$$ -/
def homogenize2 (P : Polynomial ℤ) (d : ℕ) (a b : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (d + 1), P.coeff j * a ^ j * b ^ (d - j)

/-- Explicit sum unfolding of `Polynomial.homogenize2`. -/
lemma homogenize2_def (P : Polynomial ℤ) (d : ℕ) (a b : ℤ) :
    homogenize2 P d a b = ∑ j ∈ Finset.range (d + 1), P.coeff j * a ^ j * b ^ (d - j) := by
  rw [homogenize2]

/-- Homogenizing the zero polynomial yields $0$. -/
@[simp, grind =]
lemma homogenize2_zero (d : ℕ) (a b : ℤ) : homogenize2 0 d a b = 0 := by
  simp [homogenize2]

/-- Degree-$0$ homogenization evaluates the constant term of $P$. -/
@[simp, grind =]
lemma homogenize2_zero_deg (P : Polynomial ℤ) (a b : ℤ) :
    homogenize2 P 0 a b = P.coeff 0 := by
  simp [homogenize2]

/-- `Polynomial.homogenize2 P d` is homogeneous of degree $d$ under simultaneous integer scaling. -/
lemma homogenize2_mul_pow (P : Polynomial ℤ) (d : ℕ) (a b c : ℤ) :
    homogenize2 P d (c * a) (c * b) = c ^ d * homogenize2 P d a b := by
  rw [homogenize2, homogenize2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : c ^ d = c ^ j * c ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjd]
  rw [mul_pow, mul_pow, hpow]
  ring

/-- For $\deg P \le d$ and $b \ne 0$, the integer homogenization `homogenize2 P d a b` cast to
$\mathbb{R}$ equals $P(a / b) \cdot b^d$. -/
theorem homogenize2_eq_eval_real {P : Polynomial ℤ} {d : ℕ} (hP : P.natDegree ≤ d)
    (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (homogenize2 P d a b : ℝ) =
      Polynomial.eval ((a : ℝ) / b) (P.map (Int.castRingHom ℝ)) * (b : ℝ) ^ d := by
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hP)), Finset.sum_mul,
    homogenize2]
  push_cast
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbj : (b : ℝ) ^ j ≠ 0 := pow_ne_zero j hbR
  have hpow : (b : ℝ) ^ d = (b : ℝ) ^ j * (b : ℝ) ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjd]
  rw [coeff_map, eq_intCast]
  calc
    (P.coeff j : ℝ) * (a : ℝ) ^ j * (b : ℝ) ^ (d - j)
      = (P.coeff j : ℝ) * (((a : ℝ) ^ j / (b : ℝ) ^ j) * (b : ℝ) ^ j) *
          (b : ℝ) ^ (d - j) := by rw [div_mul_cancel₀ _ hbj]
    _ = (P.coeff j : ℝ) * ((a : ℝ) / b) ^ j * (b : ℝ) ^ d := by
          rw [div_pow, hpow]
          ring

/-- Polynomial lift of `Polynomial.homogenize2` substituting polynomial arguments
$p, q \in \mathbb{Z}[X]$ into the homogeneous form of degree $d$. -/
noncomputable def homogenize2Poly (P : Polynomial ℤ) (d : ℕ) (p q : Polynomial ℤ) :
    Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), C (P.coeff j) * p ^ j * q ^ (d - j)

/-- Explicit sum unfolding of `Polynomial.homogenize2Poly`. -/
lemma homogenize2Poly_def (P : Polynomial ℤ) (d : ℕ) (p q : Polynomial ℤ) :
    homogenize2Poly P d p q =
      ∑ j ∈ Finset.range (d + 1), C (P.coeff j) * p ^ j * q ^ (d - j) := by
  rw [homogenize2Poly]

/-- Evaluating `Polynomial.homogenize2Poly P d p q` at $b \in \mathbb{Z}$ recovers
`Polynomial.homogenize2 P d (p.eval b) (q.eval b)`. -/
@[simp, grind =]
lemma eval_homogenize2Poly (P : Polynomial ℤ) (d : ℕ) (p q : Polynomial ℤ) (b : ℤ) :
    eval b (homogenize2Poly P d p q) = homogenize2 P d (eval b p) (eval b q) := by
  rw [homogenize2Poly, homogenize2, eval, ← coe_eval₂RingHom, map_sum]
  simp

private lemma natDegree_homogenize2Poly_affine_le (P : Polynomial ℤ) (m : ℕ) (u c : ℤ) :
    (homogenize2Poly P m (C u + X) (C c)).natDegree ≤ m := by
  rw [homogenize2Poly]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlin : (C u + X).natDegree ≤ 1 := by
    rw [add_comm]
    exact le_of_eq (natDegree_X_add_C u)
  calc
    (C (P.coeff j) * (C u + X) ^ j * C c ^ (m - j)).natDegree
      ≤ (C (P.coeff j) * (C u + X) ^ j).natDegree + (C c ^ (m - j)).natDegree :=
        natDegree_mul_le
    _ ≤ (C (P.coeff j)).natDegree + ((C u + X) ^ j).natDegree + 0 := by
        gcongr
        · exact natDegree_mul_le
        · rw [← map_pow, natDegree_C]
    _ ≤ 0 + j * 1 + 0 := by
        gcongr
        · exact le_of_eq (natDegree_C _)
        · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left j hlin)
    _ ≤ m := by omega

private lemma coeff_homogenize2Poly_affine_top (P : Polynomial ℤ) (m : ℕ) (u c : ℤ) :
    (homogenize2Poly P m (C u + X) (C c)).coeff m = P.coeff m := by
  rw [homogenize2Poly, finsetSum_coeff, Finset.sum_eq_single m]
  · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul]
    have hmon : (X + C u).Monic := monic_X_add_C u
    have hpow : ((C u + X) ^ m).coeff m = 1 := by
      rw [add_comm]
      have hm_pow : ((X + C u) ^ m).Monic := hmon.pow m
      have hdeg : ((X + C u) ^ m).natDegree = m := by
        rw [hmon.natDegree_pow, natDegree_X_add_C, mul_one]
      nth_rw 2 [← hdeg]
      exact hm_pow.leadingCoeff
    rw [hpow, mul_one]
  · intro j hj hne
    have hjm : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
    apply coeff_eq_zero_of_natDegree_lt
    have hlin : (C u + X).natDegree ≤ 1 := by
      rw [add_comm]
      exact le_of_eq (natDegree_X_add_C u)
    calc
      (C (P.coeff j) * (C u + X) ^ j * C c ^ (m - j)).natDegree
        ≤ (C (P.coeff j) * (C u + X) ^ j).natDegree + (C c ^ (m - j)).natDegree :=
          natDegree_mul_le
      _ ≤ (C (P.coeff j)).natDegree + ((C u + X) ^ j).natDegree + 0 := by
          gcongr
          · exact natDegree_mul_le
          · rw [← map_pow, natDegree_C]
      _ ≤ 0 + j * 1 + 0 := by
          gcongr
          · exact le_of_eq (natDegree_C _)
          · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left j hlin)
      _ < m := by omega
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self m))

private lemma coeff_mul_two_mul_of_natDegree_le {A B : Polynomial ℤ} {m : ℕ}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) :
    (A * B).coeff (2 * m) = A.coeff m * B.coeff m := by
  rw [coeff_mul, Finset.sum_eq_single (m, m)]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : m < ij.1
    · rw [coeff_eq_zero_of_natDegree_lt (hA.trans_lt h1), zero_mul]
    · have h2 : m < ij.2 := by
        rcases ij with ⟨i, j⟩
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [coeff_eq_zero_of_natDegree_lt (hB.trans_lt h2), mul_zero]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr (by omega))

/-- Univariate polynomial in $b$ representing the determinant-like step difference
$$P^*(a + b, d)\, Q^*(b, d - a)\, n_2 - P^*(b, d - a)\, Q^*(a + b, d)\, n_1,$$
where $P^*, Q^*$ denote the degree-$(l - 1)$ homogenizations of $P$ and $Q$. -/
noncomputable def homogStepPoly (P Q : Polynomial ℤ) (l : ℕ) (a d n₁ n₂ : ℤ) : Polynomial ℤ :=
  homogenize2Poly P (l - 1) (C a + X) (C d) *
      homogenize2Poly Q (l - 1) X (C (d - a)) * C n₂ -
    homogenize2Poly P (l - 1) X (C (d - a)) *
      homogenize2Poly Q (l - 1) (C a + X) (C d) * C n₁

/-- Explicit unfolding of `Polynomial.homogStepPoly`. -/
lemma homogStepPoly_def (P Q : Polynomial ℤ) (l : ℕ) (a d n₁ n₂ : ℤ) :
    homogStepPoly P Q l a d n₁ n₂ =
      homogenize2Poly P (l - 1) (C a + X) (C d) *
          homogenize2Poly Q (l - 1) X (C (d - a)) * C n₂ -
        homogenize2Poly P (l - 1) X (C (d - a)) *
          homogenize2Poly Q (l - 1) (C a + X) (C d) * C n₁ := by
  rw [homogStepPoly]

/-- Evaluating `Polynomial.homogStepPoly P Q l a d n₁ n₂` at $b \in \mathbb{Z}$ yields the
homogenized step-difference expression in `Polynomial.homogenize2`. -/
@[simp, grind =]
lemma eval_homogStepPoly (P Q : Polynomial ℤ) (l : ℕ) (a d n₁ n₂ b : ℤ) :
    eval b (homogStepPoly P Q l a d n₁ n₂) =
      homogenize2 P (l - 1) (a + b) d * homogenize2 Q (l - 1) b (d - a) * n₂ -
        homogenize2 P (l - 1) b (d - a) * homogenize2 Q (l - 1) (a + b) d * n₁ := by
  simp [homogStepPoly]

/-- The degree of `Polynomial.homogStepPoly P Q l a d n₁ n₂` is at most $2l - 2$. -/
theorem natDegree_homogStepPoly_le (P Q : Polynomial ℤ) (l : ℕ) (a d n₁ n₂ : ℤ) :
    (homogStepPoly P Q l a d n₁ n₂).natDegree ≤ 2 * l - 2 := by
  have hX : (X : Polynomial ℤ) = C 0 + X := by simp
  have hPa := natDegree_homogenize2Poly_affine_le P (l - 1) a d
  have hQ0 : (homogenize2Poly Q (l - 1) X (C (d - a))).natDegree ≤ l - 1 := by
    rw [hX]
    exact natDegree_homogenize2Poly_affine_le Q (l - 1) 0 (d - a)
  have hP0 : (homogenize2Poly P (l - 1) X (C (d - a))).natDegree ≤ l - 1 := by
    rw [hX]
    exact natDegree_homogenize2Poly_affine_le P (l - 1) 0 (d - a)
  have hQa := natDegree_homogenize2Poly_affine_le Q (l - 1) a d
  have hterm1 : (homogenize2Poly P (l - 1) (C a + X) (C d) *
      homogenize2Poly Q (l - 1) X (C (d - a)) * C n₂).natDegree ≤ 2 * l - 2 := by
    calc
      (homogenize2Poly P (l - 1) (C a + X) (C d) *
          homogenize2Poly Q (l - 1) X (C (d - a)) * C n₂).natDegree
        ≤ (homogenize2Poly P (l - 1) (C a + X) (C d) *
            homogenize2Poly Q (l - 1) X (C (d - a))).natDegree + (C n₂).natDegree :=
          natDegree_mul_le
      _ ≤ (l - 1) + (l - 1) + 0 := by
          gcongr
          · exact natDegree_mul_le.trans (Nat.add_le_add hPa hQ0)
          · exact le_of_eq (natDegree_C _)
      _ ≤ 2 * l - 2 := by omega
  have hterm2 : (homogenize2Poly P (l - 1) X (C (d - a)) *
      homogenize2Poly Q (l - 1) (C a + X) (C d) * C n₁).natDegree ≤ 2 * l - 2 := by
    calc
      (homogenize2Poly P (l - 1) X (C (d - a)) *
          homogenize2Poly Q (l - 1) (C a + X) (C d) * C n₁).natDegree
        ≤ (homogenize2Poly P (l - 1) X (C (d - a)) *
            homogenize2Poly Q (l - 1) (C a + X) (C d)).natDegree + (C n₁).natDegree :=
          natDegree_mul_le
      _ ≤ (l - 1) + (l - 1) + 0 := by
          gcongr
          · exact natDegree_mul_le.trans (Nat.add_le_add hP0 hQa)
          · exact le_of_eq (natDegree_C _)
      _ ≤ 2 * l - 2 := by omega
  exact (natDegree_sub_le _ _).trans (max_le hterm1 hterm2)

/-- For polynomials $P, Q \in \mathbb{Z}[X]$ of `natDegree` equal to $l - 1$, the coefficient of
$X^{2l - 2}$ in `Polynomial.homogStepPoly P Q l a d n₁ n₂` is
$\mathrm{lc}(P)\,\mathrm{lc}(Q)\,(n_2 - n_1)$. -/
theorem coeff_homogStepPoly_two_mul_sub_two {P Q : Polynomial ℤ} {l : ℕ}
    (hP : P.natDegree = l - 1) (hQ : Q.natDegree = l - 1) (a d n₁ n₂ : ℤ) :
    (homogStepPoly P Q l a d n₁ n₂).coeff (2 * l - 2) =
      P.leadingCoeff * Q.leadingCoeff * (n₂ - n₁) := by
  have h2l : 2 * l - 2 = 2 * (l - 1) := by omega
  have hX : (X : Polynomial ℤ) = C 0 + X := by simp
  rw [h2l, homogStepPoly, coeff_sub, mul_comm _ (C n₂), mul_comm _ (C n₁),
    coeff_C_mul, coeff_C_mul]
  have hPa_deg := natDegree_homogenize2Poly_affine_le P (l - 1) a d
  have hQ0_deg : (homogenize2Poly Q (l - 1) X (C (d - a))).natDegree ≤ l - 1 := by
    rw [hX]; exact natDegree_homogenize2Poly_affine_le Q (l - 1) 0 (d - a)
  have hP0_deg : (homogenize2Poly P (l - 1) X (C (d - a))).natDegree ≤ l - 1 := by
    rw [hX]; exact natDegree_homogenize2Poly_affine_le P (l - 1) 0 (d - a)
  have hQa_deg := natDegree_homogenize2Poly_affine_le Q (l - 1) a d
  rw [coeff_mul_two_mul_of_natDegree_le hPa_deg hQ0_deg,
    coeff_mul_two_mul_of_natDegree_le hP0_deg hQa_deg,
    coeff_homogenize2Poly_affine_top]
  have hQ0_top : (homogenize2Poly Q (l - 1) X (C (d - a))).coeff (l - 1) = Q.coeff (l - 1) := by
    rw [hX]; exact coeff_homogenize2Poly_affine_top Q (l - 1) 0 (d - a)
  have hP0_top : (homogenize2Poly P (l - 1) X (C (d - a))).coeff (l - 1) = P.coeff (l - 1) := by
    rw [hX]; exact coeff_homogenize2Poly_affine_top P (l - 1) 0 (d - a)
  rw [hQ0_top, hP0_top, coeff_homogenize2Poly_affine_top, leadingCoeff, leadingCoeff, hP, hQ]
  ring

/-- For nonzero polynomials $P, Q \in \mathbb{Z}[X]$ of `natDegree` equal to $l - 1$ and distinct
integers $n_1 \ne n_2$, `Polynomial.homogStepPoly P Q l a d n₁ n₂` is a nonzero polynomial. -/
theorem homogStepPoly_ne_zero {P Q : Polynomial ℤ} {l : ℕ}
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hP : P.natDegree = l - 1) (hQ : Q.natDegree = l - 1)
    (a d : ℤ) {n₁ n₂ : ℤ} (hn : n₁ ≠ n₂) :
    homogStepPoly P Q l a d n₁ n₂ ≠ 0 := by
  intro hzero
  have hc := coeff_homogStepPoly_two_mul_sub_two hP hQ a d n₁ n₂
  rw [hzero, coeff_zero] at hc
  have hnez : P.leadingCoeff * Q.leadingCoeff * (n₂ - n₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP0) (leadingCoeff_ne_zero.mpr hQ0))
      (sub_ne_zero.mpr hn.symm)
  exact hnez hc.symm

/-- For nonzero polynomials $P, Q \in \mathbb{Z}[X]$ of `natDegree` equal to $l - 1$ and distinct
integers $n_1 \ne n_2$, `Polynomial.homogStepPoly P Q l a d n₁ n₂` has exact degree $2l - 2$. -/
theorem natDegree_homogStepPoly {P Q : Polynomial ℤ} {l : ℕ}
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hP : P.natDegree = l - 1) (hQ : Q.natDegree = l - 1)
    (a d : ℤ) {n₁ n₂ : ℤ} (hn : n₁ ≠ n₂) :
    (homogStepPoly P Q l a d n₁ n₂).natDegree = 2 * l - 2 := by
  apply le_antisymm (natDegree_homogStepPoly_le P Q l a d n₁ n₂)
  apply le_natDegree_of_ne_zero
  rw [coeff_homogStepPoly_two_mul_sub_two hP hQ a d n₁ n₂]
  exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP0) (leadingCoeff_ne_zero.mpr hQ0))
    (sub_ne_zero.mpr hn.symm)

/-- The multiset of integer roots of `Polynomial.homogStepPoly P Q l a d n₁ n₂` has cardinality
at most $2l - 2$. -/
theorem card_roots_homogStepPoly_le (P Q : Polynomial ℤ) (l : ℕ) (a d n₁ n₂ : ℤ) :
    (homogStepPoly P Q l a d n₁ n₂).roots.card ≤ 2 * l - 2 :=
  (Polynomial.card_roots' _).trans (natDegree_homogStepPoly_le P Q l a d n₁ n₂)

/-- On any finite set $s \subseteq \mathbb{Z}$, at most $2l - 2$ integers $b \in s$ are roots of
`Polynomial.homogStepPoly P Q l a d n₁ n₂` when $P, Q \ne 0$ have degree $l - 1$ and
$n_1 \ne n_2$. -/
theorem card_filter_eval_homogStepPoly_eq_zero_le {P Q : Polynomial ℤ} {l : ℕ}
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hP : P.natDegree = l - 1) (hQ : Q.natDegree = l - 1)
    (a d : ℤ) {n₁ n₂ : ℤ} (hn : n₁ ≠ n₂) (s : Finset ℤ) :
    (s.filter fun b ↦ eval b (homogStepPoly P Q l a d n₁ n₂) = 0).card ≤ 2 * l - 2 := by
  have hp := homogStepPoly_ne_zero hP0 hQ0 hP hQ a d hn
  have hsub : (s.filter fun b ↦ eval b (homogStepPoly P Q l a d n₁ n₂) = 0) ⊆
      (homogStepPoly P Q l a d n₁ n₂).roots.toFinset := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hb.2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (card_roots_homogStepPoly_le P Q l a d n₁ n₂))

/-- On any finite set $s \subseteq \mathbb{Z}$, the homogenized proportionality equation
$P^*(a + b, d)\, Q^*(b, d - a)\, n_2 = P^*(b, d - a)\, Q^*(a + b, d)\, n_1$ holds for at most
$2l - 2$ integers $b \in s$ when $P, Q \ne 0$ have degree $l - 1$ and $n_1 \ne n_2$. -/
theorem card_filter_homogenize2_step_eq_le {P Q : Polynomial ℤ} {l : ℕ}
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hP : P.natDegree = l - 1) (hQ : Q.natDegree = l - 1)
    (a d : ℤ) {n₁ n₂ : ℤ} (hn : n₁ ≠ n₂) (s : Finset ℤ) :
    (s.filter fun b ↦
      homogenize2 P (l - 1) (a + b) d * homogenize2 Q (l - 1) b (d - a) * n₂ =
        homogenize2 P (l - 1) b (d - a) * homogenize2 Q (l - 1) (a + b) d * n₁).card ≤
      2 * l - 2 := by
  have hcongr : (s.filter fun b ↦
      homogenize2 P (l - 1) (a + b) d * homogenize2 Q (l - 1) b (d - a) * n₂ =
        homogenize2 P (l - 1) b (d - a) * homogenize2 Q (l - 1) (a + b) d * n₁) =
      s.filter fun b ↦ eval b (homogStepPoly P Q l a d n₁ n₂) = 0 := by
    ext b
    simp [eval_homogStepPoly, sub_eq_zero]
  rw [hcongr]
  exact card_filter_eval_homogStepPoly_eq_zero_le hP0 hQ0 hP hQ a d hn s

/-- Specialization of `Polynomial.homogStepPoly_ne_zero` to the Huxley--Nair Padé pair
$(P_{r,l}, Q_{r,l})$ for $1 \le l$ and $n_1 \ne n_2$. -/
theorem homogStepPoly_huxleyNair_ne_zero {r l : ℕ} (hl : 1 ≤ l)
    (a d : ℤ) {n₁ n₂ : ℤ} (hn : n₁ ≠ n₂) :
    homogStepPoly (huxleyNairP r l) (huxleyNairQ r l) l a d n₁ n₂ ≠ 0 :=
  homogStepPoly_ne_zero (huxleyNairP_ne_zero hl) (huxleyNairQ_ne_zero hl)
    (natDegree_huxleyNairP hl) (natDegree_huxleyNairQ hl) a d hn

/-- Specialization of `Polynomial.natDegree_homogStepPoly` to the Huxley--Nair Padé pair
$(P_{r,l}, Q_{r,l})$ for $1 \le l$ and $n_1 \ne n_2$. -/
theorem natDegree_homogStepPoly_huxleyNair {r l : ℕ} (hl : 1 ≤ l)
    (a d : ℤ) {n₁ n₂ : ℤ} (hn : n₁ ≠ n₂) :
    (homogStepPoly (huxleyNairP r l) (huxleyNairQ r l) l a d n₁ n₂).natDegree = 2 * l - 2 :=
  natDegree_homogStepPoly (huxleyNairP_ne_zero hl) (huxleyNairQ_ne_zero hl)
    (natDegree_huxleyNairP hl) (natDegree_huxleyNairQ hl) a d hn

/-- Specialization of `Polynomial.card_filter_homogenize2_step_eq_le` to $(P_{r,l}, Q_{r,l})$:
for $1 \le l$ and $n_1 \ne n_2$, at most $2l - 2$ integers $b \in s$ satisfy the homogenized
Huxley--Nair step equation. -/
theorem card_filter_huxleyNair_homogenize2_step_eq_le {r l : ℕ} (hl : 1 ≤ l)
    (a d : ℤ) {n₁ n₂ : ℤ} (hn : n₁ ≠ n₂) (s : Finset ℤ) :
    (s.filter fun b ↦
      homogenize2 (huxleyNairP r l) (l - 1) (a + b) d *
          homogenize2 (huxleyNairQ r l) (l - 1) b (d - a) * n₂ =
        homogenize2 (huxleyNairP r l) (l - 1) b (d - a) *
          homogenize2 (huxleyNairQ r l) (l - 1) (a + b) d * n₁).card ≤
      2 * l - 2 :=
  card_filter_homogenize2_step_eq_le (huxleyNairP_ne_zero hl) (huxleyNairQ_ne_zero hl)
    (natDegree_huxleyNairP hl) (natDegree_huxleyNairQ hl) a d hn s

end Homogenization

section Benchmarks

/-- Concrete evaluation at $(r, l) = (2, 2)$: $P_{2,2}(X) = 2 + X$. -/
lemma huxleyNairP_two_two : huxleyNairP 2 2 = 2 + X := by
  simp [huxleyNairP, Finset.sum_range_succ]

/-- Concrete evaluation at $(r, l) = (2, 2)$: $Q_{2,2}(X) = 2 - 3X$. -/
lemma huxleyNairQ_two_two : huxleyNairQ 2 2 = 2 - 3 * X := by
  simp [huxleyNairQ, Finset.sum_range_succ]
  ring

/-- Exact Padé remainder at $(r, l) = (2, 2)$:
$P_{2,2}(X)(1 - X)^2 - Q_{2,2}(X) = X^3$. -/
lemma huxleyNairP_two_two_mul_sub_huxleyNairQ_two_two :
    huxleyNairP 2 2 * (1 - X) ^ 2 - huxleyNairQ 2 2 = X ^ 3 := by
  rw [huxleyNairP_two_two, huxleyNairQ_two_two]
  ring

/-- Concrete benchmark check at $(r, l) = (2, 2)$: both $P_{2,2}$ and $Q_{2,2}$ have degree $1$,
and $X^3$ divides $P_{2,2}(X)(1 - X)^2 - Q_{2,2}(X)$. -/
theorem huxleyNair_two_two :
    (huxleyNairP 2 2).natDegree = 1 ∧
      (huxleyNairQ 2 2).natDegree = 1 ∧
      (X : Polynomial ℤ) ^ 3 ∣ huxleyNairP 2 2 * (1 - X) ^ 2 - huxleyNairQ 2 2 :=
  ⟨natDegree_huxleyNairP (by decide), natDegree_huxleyNairQ (by decide),
    X_pow_dvd_huxleyNairP_mul_sub_huxleyNairQ (by decide) (by decide)⟩

/-- Sharpness of the vanishing order $2l - 1$ at $(r, l) = (2, 2)$: $X^4$ does not divide
$P_{2,2}(X)(1 - X)^2 - Q_{2,2}(X)$. -/
theorem not_X_pow_four_dvd_huxleyNair_two_two :
    ¬ ((X : Polynomial ℤ) ^ 4 ∣ huxleyNairP 2 2 * (1 - X) ^ 2 - huxleyNairQ 2 2) := by
  rw [huxleyNairP_two_two_mul_sub_huxleyNairQ_two_two, X_pow_dvd_iff]
  intro h
  have h3 := h 3 (by decide)
  simp [coeff_X_pow] at h3

/-- Sharpness of the hypothesis $l \le r$ in `X_pow_dvd_huxleyNairP_mul_sub_huxleyNairQ`:
at $(r, l) = (1, 2)$, $X^3$ does not divide $P_{1,2}(X)(1 - X)^1 - Q_{1,2}(X)$ because truncated
natural subtraction alters $\binom{r - l + j}{j}$ when $r < l$. -/
theorem not_X_pow_three_dvd_huxleyNair_one_two :
    ¬ ((X : Polynomial ℤ) ^ 3 ∣ huxleyNairP 1 2 * (1 - X) ^ 1 - huxleyNairQ 1 2) := by
  have hP : huxleyNairP 1 2 = 2 + X := by
    simp [huxleyNairP, Finset.sum_range_succ]
  have hQ : huxleyNairQ 1 2 = 2 - 2 * X := by
    simp [huxleyNairQ, Finset.sum_range_succ]
    ring
  have hrem : huxleyNairP 1 2 * (1 - X) ^ 1 - huxleyNairQ 1 2 = X - X ^ 2 := by
    rw [hP, hQ]
    ring
  rw [hrem, X_pow_dvd_iff]
  intro h
  have h1 := h 1 (by decide)
  simp [coeff_X_pow] at h1

end Benchmarks

end Polynomial
