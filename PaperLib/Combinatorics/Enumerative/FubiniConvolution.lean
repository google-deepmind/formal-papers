module

public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import PaperLib.Combinatorics.Enumerative.TouchardPolynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Combinatorics.Derangements.Analytic

/-!
# Fubini Symmetric Convolutions, Laplace–Gamma Integrals, and Dyadic Moment Series

This module extends `Polynomial.fubini` with specializations at $0$, $1$, and $-1$, functoriality
under ring homomorphisms, the formal exponential generating series `PowerSeries.fubiniSeries` over
commutative $\mathbb{Q}$-algebras, Kargın's symmetric binomial product formula, Boyadzhiev's
Laplace–Gamma integral representation in terms of Touchard polynomials `Polynomial.touchardPoly`,
and the Dil–Kurt dyadic moment series for shifted ordered Bell numbers `Nat.shiftedOrderedBell`,
proved under standard Lean axioms.

## Main declarations

- `Polynomial.fubini_zero`, `Polynomial.fubini_one`, `Polynomial.eval_one_fubini`,
  `Polynomial.map_fubini`, `Polynomial.eval_neg_one_fubini`: initial Fubini polynomials,
  specialization $F_n(1) = w_n$, ring-homomorphism compatibility, and alternating specialization
  $F_n(-1) = (-1)^n$.
- `PowerSeries.fubiniSeries`, `PowerSeries.fubiniSeries_def`, `PowerSeries.coeff_fubiniSeries`,
  `PowerSeries.constantCoeff_fubiniSeries`, `PowerSeries.one_sub_mul_fubiniSeries`:
  exponential formal generating series $\sum_{n \ge 0} \frac{F_n(y)}{n!} X^n$ and closed relation
  $\bigl(1 - y(e^X - 1)\bigr) \mathcal{F}_y(X) = 1$.
- `Polynomial.two_mul_sum_choose_eval_fubini_mul_neg`,
  `Polynomial.sum_choose_eval_fubini_mul_neg`,
  `Polynomial.sum_choose_eval_fubini_mul_neg_div_two`,
  `Polynomial.integral_eval_touchardPoly_mul_exp_neg`:
  Kargın's symmetric binomial convolution of $F_{n - r}(y)$ and $F_r(-y)$ over commutative rings,
  $\mathbb{Q}$-algebras, and characteristic-zero fields, together with Boyadzhiev's Laplace–Gamma
  integral $\int_0^\infty P_n(t y) e^{-t}\, \mathrm{d}t = F_n(y)$.
- `Nat.hasSum_pow_div_two_pow_eq_shiftedOrderedBell`,
  `Nat.tsum_pow_div_two_pow_eq_shiftedOrderedBell`:
  Dil–Kurt dyadic series $\sum_{k=0}^\infty \frac{(k + r)^n}{2^{k + 1}} = w_{n, r}$ for shifted
  ordered Bell numbers.

## References

* Yahia Djemmada, Levent Kargın, Mümün Can, *Partial Deranged Bell Numbers and Their
  Combinatorial Properties*, arXiv:2507.21643 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset PowerSeries

/-! ### 1. Specializations of `Polynomial.fubini` at $0$, $1$, and $-1$ -/

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- Base Fubini polynomial $F_0(X) = 1$. -/
@[simp]
theorem fubini_zero : fubini R 0 = 1 := by
  rw [fubini_def, Finset.sum_range_one]
  simp

/-- Degree-one Fubini polynomial $F_1(X) = X$. -/
@[simp]
theorem fubini_one : fubini R 1 = Polynomial.X := by
  rw [fubini_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.stirlingSecond_self]

/-- Evaluating `Polynomial.fubini R n` at $1$ recovers the $n$-th ordered Bell number
`(n.orderedBell : R)`. -/
theorem eval_one_fubini (n : ℕ) :
    (fubini R n).eval 1 = (n.orderedBell : R) := by
  rw [eval_fubini, fubiniPoly_one_right]

/-- Ring homomorphisms preserve `Polynomial.fubini`. -/
@[simp]
theorem map_fubini {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (fubini R n).map f = fubini S n := by
  ext k
  simp

private theorem eval_neg_one_fubini_succ (n : ℕ) :
    (fubini R (n + 1)).eval (-1) = -(fubini R n).eval (-1) := by
  let A : ℕ → R := fun j ↦ (n.stirlingSecond j : R) * ((j + 1).factorial : R) * (-1 : R) ^ j
  have hlhs :
      (fubini R (n + 1)).eval (-1) =
        ∑ j ∈ Finset.range (n + 1),
          ((j + 1).factorial : R) * ((n + 1).stirlingSecond (j + 1) : R) * (-1 : R) ^ (j + 1) := by
    rw [eval_fubini, fubiniPoly_def, Finset.sum_range_succ']
    simp [Nat.stirlingSecond_succ_zero]
  have hrhs :
      (fubini R n).eval (-1) =
        (∑ j ∈ Finset.range (n + 1),
          ((j + 1).factorial : R) * (n.stirlingSecond (j + 1) : R) * (-1 : R) ^ (j + 1)) +
          A 0 := by
    have hext :
        (fubini R n).eval (-1) =
          ∑ k ∈ Finset.range (n + 2),
            (k.factorial : R) * (n.stirlingSecond k : R) * (-1 : R) ^ k := by
      rw [eval_fubini, fubiniPoly_def, Finset.sum_range_succ _ (n + 1)]
      simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [hext, Finset.sum_range_succ']
    simp [A, mul_comm]
  have hterm :
      ∀ j : ℕ,
        ((j + 1).factorial : R) * ((n + 1).stirlingSecond (j + 1) : R) * (-1 : R) ^ (j + 1) =
          (A (j + 1) - A j) -
            ((j + 1).factorial : R) * (n.stirlingSecond (j + 1) : R) * (-1 : R) ^ (j + 1) := by
    intro j
    dsimp only [A]
    rw [Nat.stirlingSecond_succ_succ n j, Nat.factorial_succ (j + 1), pow_succ]
    push_cast
    ring
  have hAn : A (n + 1) = 0 := by
    simp [A, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
  rw [hlhs, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
    Finset.sum_range_sub A (n + 1), hAn, hrhs]
  ring

/-- Evaluating `Polynomial.fubini R n` at $-1$ over any commutative ring $R$ gives $(-1)^n$. -/
theorem eval_neg_one_fubini (n : ℕ) :
    (fubini R n).eval (-1) = (-1 : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eval_neg_one_fubini_succ, ih, pow_succ]
    ring

end CommRing

end Polynomial

/-! ### 2. Exponential formal generating series of Fubini polynomials -/

namespace PowerSeries

section FubiniSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Exponential formal generating series
$\sum_{n=0}^{\infty} \frac{F_n(y)}{n!} X^n \in R\llbracket X \rrbracket$ of Fubini geometric
polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def fubiniSeries (y : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (Polynomial.fubini R n).eval y

variable {R}

/-- Definitional unfolding of `PowerSeries.fubiniSeries`. -/
theorem fubiniSeries_def (y : R) :
    fubiniSeries R y =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (Polynomial.fubini R n).eval y := by
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.fubiniSeries R y`. -/
@[simp, grind =]
theorem coeff_fubiniSeries (y : R) (n : ℕ) :
    coeff n (fubiniSeries R y) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (Polynomial.fubini R n).eval y := by
  exact coeff_mk _ _

/-- Constant coefficient of `PowerSeries.fubiniSeries R y`. -/
@[simp]
theorem constantCoeff_fubiniSeries (y : R) :
    constantCoeff (fubiniSeries R y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_fubiniSeries, Polynomial.fubini_zero]
  simp

/-- Closed generating-series relation
$\bigl(1 - y (e^X - 1)\bigr) \sum_{n=0}^{\infty} \frac{F_n(y)}{n!} X^n = 1$ in
$R\llbracket X \rrbracket$. -/
theorem one_sub_mul_fubiniSeries (y : R) :
    (1 - PowerSeries.C y * (PowerSeries.exp R - 1)) * fubiniSeries R y = 1 := by
  have heq : fubiniSeries R y =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * fubiniPoly y n := by
    ext n
    simp [one_div]
  rw [heq]
  exact PowerSeries.one_sub_exp_mul_fubini y

end FubiniSeries

end PowerSeries

/-! ### 3. Kargın's symmetric product formula and Boyadzhiev's Laplace–Gamma integral -/

namespace Polynomial

section ProductAndIntegral

private theorem two_mul_sum_choose_eval_fubini_mul_neg_of_ratAlgebra {S : Type*} [CommRing S]
    [Algebra ℚ S] (n : ℕ) (y : S) :
    2 * ∑ r ∈ Finset.range (n + 1),
        (n.choose r : S) * (fubini S (n - r)).eval y * (fubini S r).eval (-y) =
      (fubini S n).eval y + (fubini S n).eval (-y) := by
  let U : S⟦X⟧ := PowerSeries.C y * (PowerSeries.exp S - 1)
  let Fpos : S⟦X⟧ := PowerSeries.fubiniSeries S y
  let Fneg : S⟦X⟧ := PowerSeries.fubiniSeries S (-y)
  have hpos : (1 - U) * Fpos = 1 := PowerSeries.one_sub_mul_fubiniSeries y
  have hneg : (1 + U) * Fneg = 1 := by
    have h := PowerSeries.one_sub_mul_fubiniSeries (-y)
    have hU : PowerSeries.C (-y) * (PowerSeries.exp S - 1) = -U := by
      simp [U]
    rw [hU, sub_neg_eq_add] at h
    exact h
  have hmul_zero : (1 - U ^ 2) * (2 * (Fpos * Fneg) - (Fpos + Fneg)) = 0 := by
    calc
      (1 - U ^ 2) * (2 * (Fpos * Fneg) - (Fpos + Fneg))
          = ((1 - U) * Fpos) * (2 * ((1 + U) * Fneg) - (1 + U)) -
              (1 - U) * ((1 + U) * Fneg) := by ring
      _ = 1 * (2 * 1 - (1 + U)) - (1 - U) * 1 := by rw [hpos, hneg]
      _ = 0 := by ring
  have hunit : IsUnit (1 - U ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff (1 - U ^ 2) = 1 := by
      simp [U]
    rw [hc]
    exact isUnit_one
  have hseries : 2 * (Fpos * Fneg) = Fpos + Fneg := by
    have hsub_zero : 2 * (Fpos * Fneg) - (Fpos + Fneg) = 0 := by
      rcases hunit with ⟨u, hu⟩
      rw [← hu] at hmul_zero
      have := congr_arg (fun z ↦ (↑u⁻¹ : S⟦X⟧) * z) hmul_zero
      simpa [← mul_assoc] using this
    exact sub_eq_zero.mp hsub_zero
  have hcoeff := congr_arg (fun z : S⟦X⟧ ↦ (n.factorial : S) * PowerSeries.coeff n z) hseries
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_inv : (n.factorial : S) * algebraMap ℚ S ((n.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ S) n.factorial, ← map_mul, mul_inv_cancel₀ hfac_ne, map_one]
  have hrhs :
      (n.factorial : S) * PowerSeries.coeff n (Fpos + Fneg) =
        (fubini S n).eval y + (fubini S n).eval (-y) := by
    rw [map_add, PowerSeries.coeff_fubiniSeries, PowerSeries.coeff_fubiniSeries]
    calc
      (n.factorial : S) *
          (algebraMap ℚ S ((n.factorial : ℚ)⁻¹) * (fubini S n).eval y +
            algebraMap ℚ S ((n.factorial : ℚ)⁻¹) * (fubini S n).eval (-y))
          = ((n.factorial : S) * algebraMap ℚ S ((n.factorial : ℚ)⁻¹)) * (fubini S n).eval y +
              ((n.factorial : S) * algebraMap ℚ S ((n.factorial : ℚ)⁻¹)) *
                (fubini S n).eval (-y) := by ring
      _ = (fubini S n).eval y + (fubini S n).eval (-y) := by
            rw [hfac_inv, one_mul, one_mul]
  have hlhs :
      (n.factorial : S) * PowerSeries.coeff n (2 * (Fpos * Fneg)) =
        2 * ∑ r ∈ Finset.range (n + 1),
          (n.choose r : S) * (fubini S (n - r)).eval y * (fubini S r).eval (-y) := by
    have htwo :
        PowerSeries.coeff n (2 * (Fpos * Fneg)) = 2 * PowerSeries.coeff n (Fpos * Fneg) := by
      rw [two_mul, map_add, ← two_mul]
    rw [htwo, mul_comm Fpos Fneg, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r j ↦ PowerSeries.coeff r Fneg * PowerSeries.coeff j Fpos) n]
    calc
      (n.factorial : S) *
          (2 * ∑ r ∈ Finset.range (n + 1),
            PowerSeries.coeff r Fneg * PowerSeries.coeff (n - r) Fpos)
          = 2 * ∑ r ∈ Finset.range (n + 1),
              (n.factorial : S) *
                (PowerSeries.coeff (n - r) Fpos * PowerSeries.coeff r Fneg) := by
            rw [← mul_assoc, mul_comm (n.factorial : S) 2, mul_assoc, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 2 * ∑ r ∈ Finset.range (n + 1),
            (n.choose r : S) * (fubini S (n - r)).eval y * (fubini S r).eval (-y) := by
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [PowerSeries.coeff_fubiniSeries, PowerSeries.coeff_fubiniSeries]
        have hch_rat :
            (n.factorial : ℚ) * (((n - r).factorial : ℚ)⁻¹ * (r.factorial : ℚ)⁻¹) =
              (n.choose r : ℚ) := by
          have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have hnr_ne : ((n - r).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
          have hident :
              (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
                (n.factorial : ℚ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
          rw [← hident]
          field_simp [hr_ne, hnr_ne]
        have hch_S :
            (n.factorial : S) *
                (algebraMap ℚ S (((n - r).factorial : ℚ)⁻¹) *
                  algebraMap ℚ S ((r.factorial : ℚ)⁻¹)) =
              (n.choose r : S) := by
          rw [← map_mul, ← map_natCast (algebraMap ℚ S) n.factorial, ← map_mul, hch_rat,
            map_natCast]
        rw [eval_fubini, eval_fubini]
        calc
          (n.factorial : S) *
              ((algebraMap ℚ S (((n - r).factorial : ℚ)⁻¹) * fubiniPoly y (n - r)) *
                (algebraMap ℚ S ((r.factorial : ℚ)⁻¹) * fubiniPoly (-y) r))
              = ((n.factorial : S) *
                  (algebraMap ℚ S (((n - r).factorial : ℚ)⁻¹) *
                    algebraMap ℚ S ((r.factorial : ℚ)⁻¹))) *
                  fubiniPoly y (n - r) * fubiniPoly (-y) r := by ring
          _ = (n.choose r : S) * fubiniPoly y (n - r) * fubiniPoly (-y) r := by
                rw [hch_S]
  rw [← hlhs, hcoeff, hrhs]

private theorem eval_fubini_poly_X {A : Type*} [CommRing A] (m : ℕ) :
    (fubini A[X] m).eval (Polynomial.X : A[X]) = fubini A m := by
  rw [eval_fubini, fubiniPoly_def, fubini_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private theorem eval_fubini_poly_neg_X {A : Type*} [CommRing A] (m : ℕ) :
    (fubini A[X] m).eval (-Polynomial.X : A[X]) = (fubini A m).comp (-Polynomial.X) := by
  rw [eval_fubini, fubiniPoly_def, fubini_def, sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comp, C_comp, X_pow_comp]
  simp

private theorem two_mul_sum_choose_fubini_mul_comp_neg_int (n : ℕ) :
    2 * ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℤ[X]) * fubini ℤ (n - r) * (fubini ℤ r).comp (-Polynomial.X) =
      fubini ℤ n + (fubini ℤ n).comp (-Polynomial.X) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hrat := two_mul_sum_choose_eval_fubini_mul_neg_of_ratAlgebra (S := ℚ[X]) n Polynomial.X
  have hL :
      2 * ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℚ[X]) * (fubini ℚ[X] (n - r)).eval Polynomial.X *
            (fubini ℚ[X] r).eval (-Polynomial.X) =
        2 * ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℚ[X]) * fubini ℚ (n - r) * (fubini ℚ r).comp (-Polynomial.X) := by
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [eval_fubini_poly_X, eval_fubini_poly_neg_X]
  have hR :
      (fubini ℚ[X] n).eval Polynomial.X + (fubini ℚ[X] n).eval (-Polynomial.X) =
        fubini ℚ n + (fubini ℚ n).comp (-Polynomial.X) := by
    rw [eval_fubini_poly_X, eval_fubini_poly_neg_X]
  rw [hL, hR] at hrat
  simpa only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_sum, Polynomial.map_natCast,
    Polynomial.map_fubini, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_add] using hrat

/-- Kargın's symmetric binomial convolution of Fubini polynomials over any commutative ring $R$:
$2 \sum_{r=0}^{n} \binom{n}{r} F_{n - r}(y) F_r(-y) = F_n(y) + F_n(-y)$. -/
theorem two_mul_sum_choose_eval_fubini_mul_neg {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    2 * ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (fubini R (n - r)).eval y * (fubini R r).eval (-y) =
      (fubini R n).eval y + (fubini R n).eval (-y) := by
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) y
  have heval_pos : ∀ m : ℕ, φ (fubini ℤ m) = (fubini R m).eval y := by
    intro m
    change (fubini ℤ m).eval₂ (Int.castRingHom R) y = (fubini R m).eval y
    rw [← eval_map, map_fubini]
  have heval_neg : ∀ m : ℕ, φ ((fubini ℤ m).comp (-Polynomial.X)) = (fubini R m).eval (-y) := by
    intro m
    change ((fubini ℤ m).comp (-Polynomial.X)).eval₂ (Int.castRingHom R) y =
      (fubini R m).eval (-y)
    rw [← eval_map, map_comp, map_fubini, Polynomial.map_neg, map_X, eval_comp, eval_neg, eval_X]
  have h := congr_arg φ (two_mul_sum_choose_fubini_mul_comp_neg_int n)
  simpa only [map_mul, map_add, map_ofNat, map_sum, map_natCast, heval_pos, heval_neg,
    eval_fubini] using h

/-- Kargın's symmetric binomial convolution of Fubini polynomials over a commutative
$\mathbb{Q}$-algebra $R$:
$\sum_{r=0}^{n} \binom{n}{r} F_{n - r}(y) F_r(-y) = \frac{1}{2} \bigl(F_n(y) + F_n(-y)\bigr)$. -/
theorem sum_choose_eval_fubini_mul_neg {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (y : R) :
    ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (fubini R (n - r)).eval y * (fubini R r).eval (-y) =
      algebraMap ℚ R (1 / 2) * ((fubini R n).eval y + (fubini R n).eval (-y)) := by
  have h := congr_arg (fun z : R ↦ algebraMap ℚ R (1 / 2) * z)
    (two_mul_sum_choose_eval_fubini_mul_neg n y)
  have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [← mul_assoc, hhalf, one_mul] at h
  exact h

/-- Kargın's symmetric binomial convolution of Fubini polynomials over a field $K$ of
characteristic zero:
$\sum_{r=0}^{n} \binom{n}{r} F_{n - r}(y) F_r(-y) = \frac{F_n(y) + F_n(-y)}{2}$. -/
theorem sum_choose_eval_fubini_mul_neg_div_two {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (y : K) :
    ∑ r ∈ Finset.range (n + 1),
        (n.choose r : K) * (fubini K (n - r)).eval y * (fubini K r).eval (-y) =
      ((fubini K n).eval y + (fubini K n).eval (-y)) / 2 := by
  rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0), mul_comm]
  exact two_mul_sum_choose_eval_fubini_mul_neg n y

private theorem integral_sum_range {μ : MeasureTheory.Measure ℝ} (m : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k < m, MeasureTheory.Integrable (g k) μ) :
    (∫ t, (∑ k ∈ Finset.range m, g k t) ∂μ) = ∑ k ∈ Finset.range m, ∫ t, g k t ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hint_sum : MeasureTheory.Integrable (fun t ↦ ∑ k ∈ Finset.range m, g k t) μ := by
      clear ih
      induction m with
      | zero => simp
      | succ r ihr =>
        have hstep :
            (fun t ↦ ∑ k ∈ Finset.range (r + 1), g k t) =
              fun t ↦ (∑ k ∈ Finset.range r, g k t) + g r t := by
          ext t
          exact Finset.sum_range_succ (fun k ↦ g k t) r
        rw [hstep]
        exact (ihr fun k hk ↦ hg k (by omega)).add (hg r (by omega))
    have hstep :
        (fun t ↦ ∑ k ∈ Finset.range (m + 1), g k t) =
          fun t ↦ (∑ k ∈ Finset.range m, g k t) + g m t := by
      ext t
      exact Finset.sum_range_succ (fun k ↦ g k t) m
    rw [hstep, MeasureTheory.integral_add hint_sum (hg m (Nat.lt_succ_self m)),
      Finset.sum_range_succ, ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)]

/-- Boyadzhiev's Laplace–Gamma integral representation of Fubini geometric polynomials in terms of
Touchard polynomials:
$\int_0^\infty P_n(t y)\, e^{-t}\, \mathrm{d}t = F_n(y)$. -/
theorem integral_eval_touchardPoly_mul_exp_neg (n : ℕ) (y : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), (touchardPoly ℝ n).eval (t * y) * Real.exp (-t)) =
      (fubini ℝ n).eval y := by
  have hfun :
      (fun t : ℝ ↦ (touchardPoly ℝ n).eval (t * y) * Real.exp (-t)) =
        fun t : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            ((n.stirlingSecond k : ℝ) * y ^ k) * (Real.exp (-t) * t ^ k) := by
    ext t
    rw [eval_touchardPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hfun, integral_sum_range (n + 1) _ fun k _ ↦
    (Nat.integrableOn_exp_neg_mul_pow_Ioi k 0).const_mul _, eval_fubini, fubiniPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, Nat.integral_exp_neg_mul_pow_Ioi_zero]
  ring

end ProductAndIntegral

end Polynomial

/-! ### 4. Dil–Kurt dyadic moment series for shifted ordered Bell numbers -/

namespace Nat

private theorem summable_choose_div_two_pow (m : ℕ) :
    Summable fun k : ℕ ↦ (k.choose m : ℝ) / (2 : ℝ) ^ (k + 1) := by
  have hdom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) :=
    (summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  have hdom' : Summable fun k : ℕ ↦ (k : ℝ) ^ m / (2 : ℝ) ^ (k + 1) := by
    refine hdom.congr fun k ↦ ?_
    rw [one_div, inv_pow, pow_succ]
    ring
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom'
  have hle_nat : k.choose m ≤ k ^ m :=
    calc
      k.choose m ≤ m.factorial * k.choose m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
      _ = k.descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose k m).symm
      _ ≤ k ^ m := Nat.descFactorial_le_pow k m
  have hle_real : (k.choose m : ℝ) ≤ (k : ℝ) ^ m := by exact_mod_cast hle_nat
  exact div_le_div_of_nonneg_right hle_real (by positivity)

private theorem hasSum_choose_div_two_pow (m : ℕ) :
    HasSum (fun k : ℕ ↦ (k.choose m : ℝ) / (2 : ℝ) ^ (k + 1)) 1 := by
  rw [(summable_choose_div_two_pow m).hasSum_iff]
  induction m with
  | zero =>
    have hcongr :
        (fun k : ℕ ↦ (k.choose 0 : ℝ) / (2 : ℝ) ^ (k + 1)) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      funext k
      rw [Nat.choose_zero_right, Nat.cast_one, div_eq_mul_inv, one_mul, ← inv_pow, pow_succ,
        one_div]
      ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  | succ m ih =>
    have hsplit := (summable_choose_div_two_pow (m + 1)).tsum_eq_zero_add
    have hzero : ((0 : ℕ).choose (m + 1) : ℝ) / (2 : ℝ) ^ (0 + 1) = 0 := by simp
    have hstep :
        (fun k : ℕ ↦ ((k + 1).choose (m + 1) : ℝ) / (2 : ℝ) ^ (k + 1 + 1)) =
          fun k : ℕ ↦
            (1 / 2 : ℝ) * ((k.choose (m + 1) : ℝ) / (2 : ℝ) ^ (k + 1)) +
              (1 / 2 : ℝ) * ((k.choose m : ℝ) / (2 : ℝ) ^ (k + 1)) := by
      funext k
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ _ (k + 1)]
      ring
    rw [hzero, zero_add, hstep,
      ((summable_choose_div_two_pow (m + 1)).mul_left (1 / 2)).tsum_add
        ((summable_choose_div_two_pow m).mul_left (1 / 2)),
      tsum_mul_left, tsum_mul_left, ih] at hsplit
    linarith

private theorem cast_pow_eq_sum_stirlingSecond_mul_choose (j k : ℕ) :
    (k : ℝ) ^ j =
      ∑ m ∈ Finset.range (j + 1),
        ((j.stirlingSecond m * m.factorial : ℕ) : ℝ) * (k.choose m : ℝ) := by
  have h := congr_arg (Polynomial.eval (k : ℝ)) (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ j)
  rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private theorem hasSum_pow_div_two_pow_eq_orderedBell (j : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ j / (2 : ℝ) ^ (k + 1)) (j.orderedBell : ℝ) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦
          ∑ m ∈ Finset.range (j + 1),
            ((j.stirlingSecond m * m.factorial : ℕ) : ℝ) *
              ((k.choose m : ℝ) / (2 : ℝ) ^ (k + 1)))
        (∑ m ∈ Finset.range (j + 1), ((j.stirlingSecond m * m.factorial : ℕ) : ℝ) * 1) :=
    hasSum_sum fun m _ ↦ (hasSum_choose_div_two_pow m).mul_left _
  convert hsum using 1
  · ext k
    rw [cast_pow_eq_sum_stirlingSecond_mul_choose j k, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond, Nat.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring

/-- Dil–Kurt dyadic moment series for shifted ordered Bell numbers:
$\sum_{k=0}^{\infty} \frac{(k + r)^n}{2^{k + 1}}$ converges in $\mathbb{R}$ to
`(Nat.shiftedOrderedBell r n : ℝ)`. -/
theorem hasSum_pow_div_two_pow_eq_shiftedOrderedBell (r n : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + r : ℕ) : ℝ) ^ n / (2 : ℝ) ^ (k + 1))
      (Nat.shiftedOrderedBell r n : ℝ) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦
          ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℝ) * (r : ℝ) ^ (n - j)) * ((k : ℝ) ^ j / (2 : ℝ) ^ (k + 1)))
        (∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * (r : ℝ) ^ (n - j)) * (j.orderedBell : ℝ)) :=
    hasSum_sum fun j _ ↦ (hasSum_pow_div_two_pow_eq_orderedBell j).mul_left _
  convert hsum using 1
  · ext k
    rw [Nat.cast_add, add_pow, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Nat.shiftedOrderedBell_eq_sum_choose_mul_orderedBell, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

/-- `tsum` form of the Dil–Kurt dyadic series for shifted ordered Bell numbers:
$\sum_{k=0}^{\infty} \frac{(k + r)^n}{2^{k + 1}} = w_{n, r}$. -/
theorem tsum_pow_div_two_pow_eq_shiftedOrderedBell (r n : ℕ) :
    (∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ n / (2 : ℝ) ^ (k + 1)) = (Nat.shiftedOrderedBell r n : ℝ) :=
  (hasSum_pow_div_two_pow_eq_shiftedOrderedBell r n).tsum_eq

end Nat
