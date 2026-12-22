module

public import PaperLib.Algebra.Polynomial.Parity
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Rescaled Chebyshev Polynomials and Tridiagonal Toeplitz Matrices

This module develops parity for all `n : ℤ` on both `Polynomial.Chebyshev.S` and
`Polynomial.Chebyshev.C`, ordered-ring monotonicity and growth inequalities, derivative positivity,
and the finite-sum and closed-form Binet representations for `S` and `C`, together with the
symmetric tridiagonal Toeplitz matrices `PaperLib.Matrix.toeplitzTridiag`, their determinant
evaluation, positive definiteness, invertibility, inverse-trace positivity, and complex eigenvalue
reality and positivity on `[2, ∞)`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Polynomial.Chebyshev.binetRootPlus`,
  `PaperLib.Polynomial.Chebyshev.binetRootMinus`: larger and smaller quadratic Binet roots
  `(x ± √(x² - 4)) / 2`.
- `PaperLib.Matrix.toeplitzTridiag`: symmetric `n × n` tridiagonal Toeplitz matrix with constant
  diagonal `x` and adjacent off-diagonals `1`.

## Main results

- **Chebyshev parity**: `PaperLib.Polynomial.Chebyshev.isEven_S_of_even`,
  `PaperLib.Polynomial.Chebyshev.isOdd_S_of_odd`, `PaperLib.Polynomial.Chebyshev.S_comp_neg_X`,
  `PaperLib.Polynomial.Chebyshev.S_eval_neg`, `PaperLib.Polynomial.Chebyshev.C_comp_neg_X`,
  `PaperLib.Polynomial.Chebyshev.C_eval_neg`.
- **Ordered-ring inequalities, derivative bounds, and Binet formulas on `S` and `C`**:
  `PaperLib.Polynomial.Chebyshev.one_le_S_eval_succ_sub`,
  `PaperLib.Polynomial.Chebyshev.natCast_add_one_le_S_eval_unimodular_trace`,
  `PaperLib.Polynomial.Chebyshev.natCast_add_one_le_abs_S_eval`,
  `PaperLib.Polynomial.Chebyshev.S_eval_pos_of_two_le`,
  `PaperLib.Polynomial.Chebyshev.S_eval_mono_nat`,
  `PaperLib.Polynomial.Chebyshev.abs_S_eval_mono`,
  `PaperLib.Polynomial.Chebyshev.two_le_abs_S_eval`,
  `PaperLib.Polynomial.Chebyshev.S_eval_sandwich`,
  `PaperLib.Polynomial.Chebyshev.two_mul_abs_S_eval_le_succ`,
  `PaperLib.Polynomial.Chebyshev.derivative_S_zero`,
  `PaperLib.Polynomial.Chebyshev.one_le_derivative_S_eval_succ_sub`,
  `PaperLib.Polynomial.Chebyshev.derivative_S_eval_nonneg_of_two_le`,
  `PaperLib.Polynomial.Chebyshev.derivative_S_eval_pos_of_two_le`,
  `PaperLib.Polynomial.Chebyshev.binetRootPlus_add_binetRootMinus`,
  `PaperLib.Polynomial.Chebyshev.binetRootPlus_mul_binetRootMinus`,
  `PaperLib.Polynomial.Chebyshev.binetRoot_bounds`,
  `PaperLib.Polynomial.Chebyshev.binetRootMinus_lt_binetRootPlus`,
  `PaperLib.Polynomial.Chebyshev.S_eval_eq_sum_binet`,
  `PaperLib.Polynomial.Chebyshev.C_eval_eq_pow_binet`,
  `PaperLib.Polynomial.Chebyshev.sqrt_sub_four_mul_S_eval`,
  `PaperLib.Polynomial.Chebyshev.S_eval_eq_binet_div`.
- **Tridiagonal Toeplitz matrices**: `PaperLib.Matrix.toeplitzTridiag_real_eq_symTridiag`,
  `PaperLib.Matrix.det_toeplitzTridiag`, `PaperLib.Matrix.eigenvalue_pos_toeplitzTridiag`,
  `PaperLib.Matrix.posDef_toeplitzTridiag`, `PaperLib.Matrix.isUnit_toeplitzTridiag`,
  `PaperLib.Matrix.trace_inv_pos_toeplitzTridiag`,
  `PaperLib.Matrix.complex_eigenvalue_toeplitzTridiag`.

## References

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, doi:10.1017/cbo9781139020411.
- Serge Lang, *Algebra*, 3rd ed., Springer, 2002, doi:10.1007/978-1-4613-0041-0.
- Silvia Noschese, Lionello Pasquini, and Lothar Reichel, *Tridiagonal Toeplitz matrices:
  properties and novel applications*, Numerical Linear Algebra with Applications (2013),
  doi:10.1002/nla.1811.
- M. Kolář and M. K. Ali, *Trace maps of general substitutional sequences*, Physical Review B 42
  (1990), 1062, doi:10.1103/physrevb.42.1062.
* Bryn Davies, Lorenzo Morini, *Super band gaps and periodic approximants of generalised
  Fibonacci tilings*, arXiv:2302.10063 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Parity, Ordered-Ring Bounds, Derivatives, and Binet Formulas -/

namespace PaperLib.Polynomial.Chebyshev

open _root_.Polynomial _root_.Polynomial.Chebyshev

section Parity

private lemma parity_S (R : Type*) [CommRing R] (n : ℕ) :
    (Even n → (S R (n : ℤ)).IsEven) ∧ (Odd n → (S R (n : ℤ)).IsOdd) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨fun _ ↦ by simpa only [Nat.cast_zero, S_zero] using _root_.Polynomial.isEven_one,
      fun h ↦ absurd h (by decide)⟩
  | one =>
    exact ⟨fun h ↦ absurd h (by decide),
      fun _ ↦ by simpa only [Nat.cast_one, S_one] using _root_.Polynomial.isOdd_X⟩
  | more k ih0 ih1 =>
    have hrec : S R ((k + 2 : ℕ) : ℤ) =
        X * S R ((k + 1 : ℕ) : ℤ) - S R (k : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using S_add_two R (k : ℤ)
    refine ⟨fun hk2 ↦ ?_, fun hk2 ↦ ?_⟩
    · have hk : Even k := (Nat.even_add.mp hk2).mpr even_two
      rw [hrec]
      exact (ih1.2 (hk.add_odd odd_one)).X_mul.sub (ih0.1 hk)
    · have hk : Odd k := (Nat.even_or_odd k).resolve_left fun he ↦
        Nat.not_even_iff_odd.mpr hk2 (he.add even_two)
      rw [hrec]
      exact (ih1.1 (hk.add_odd odd_one)).X_mul.sub (ih0.2 hk)

/-- Over any commutative ring `R`, `S R n` is an even polynomial whenever `n : ℕ` is even. -/
theorem isEven_S_of_even (R : Type*) [CommRing R] {n : ℕ} (hn : Even n) :
    (S R (n : ℤ)).IsEven :=
  (parity_S R n).1 hn

/-- Over any commutative ring `R`, `S R n` is an odd polynomial whenever `n : ℕ` is odd. -/
theorem isOdd_S_of_odd (R : Type*) [CommRing R] {n : ℕ} (hn : Odd n) :
    (S R (n : ℤ)).IsOdd :=
  (parity_S R n).2 hn

private lemma S_comp_neg_X_nat (R : Type*) [CommRing R] (n : ℕ) :
    (S R (n : ℤ)).comp (-X) = _root_.Polynomial.C ((-1 : R) ^ n) * S R (n : ℤ) := by
  have h := _root_.Polynomial.comp_neg_X_eq_neg_one_pow_mul
    (isEven_S_of_even R) (isOdd_S_of_odd R) (n := n)
  simpa only [_root_.Polynomial.C_pow, _root_.Polynomial.C_neg, _root_.Polynomial.C_1] using h

/-- Reflection symmetry of `S R n` as a polynomial identity over any commutative ring `R` for
every integer `n : ℤ`: `(S R n).comp (-X) = Polynomial.C (n.negOnePow : R) * S R n`. -/
theorem S_comp_neg_X (R : Type*) [CommRing R] (n : ℤ) :
    (S R n).comp (-X) = _root_.Polynomial.C (n.negOnePow : R) * S R n := by
  cases n with
  | ofNat m =>
    simpa [Int.cast_negOnePow_natCast] using S_comp_neg_X_nat R m
  | negSucc m =>
    cases m with
    | zero => simp
    | succ k =>
      have hneg : Int.negSucc (k + 1) = -(k : ℤ) - 2 := by omega
      have hpow : ((-(k : ℤ) - 2).negOnePow : R) = ((-1 : R) ^ k) := by
        have h2 : Int.negOnePow 2 = 1 := rfl
        rw [show (-(k : ℤ) - 2) = -((k : ℤ) + 2) by ring, Int.negOnePow_neg,
          Int.negOnePow_add, h2, mul_one, Int.cast_negOnePow_natCast]
      rw [hneg, S_neg_sub_two, neg_comp, S_comp_neg_X_nat R k, hpow]
      ring

/-- Pointwise evaluation of `S R n` at `-x` over any commutative ring `R` for every integer
`n : ℤ`: `(S R n).eval (-x) = (n.negOnePow : R) * (S R n).eval x`. -/
theorem S_eval_neg (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    (S R n).eval (-x) = (n.negOnePow : R) * (S R n).eval x := by
  have h := congrArg (eval x) (S_comp_neg_X R n)
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using h

/-- Reflection symmetry of `C R n` as a polynomial identity over any commutative ring `R` for
every integer `n : ℤ`: `(C R n).comp (-X) = Polynomial.C (n.negOnePow : R) * C R n`. -/
theorem C_comp_neg_X (R : Type*) [CommRing R] (n : ℤ) :
    (C R n).comp (-X) = _root_.Polynomial.C (n.negOnePow : R) * C R n := by
  rw [C_eq_S_sub_X_mul_S, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, S_comp_neg_X R n,
    S_comp_neg_X R (n - 1), show (n - 1).negOnePow = -n.negOnePow by
      rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]]
  simp only [Units.val_neg, Int.cast_neg, map_neg, neg_mul, sub_neg_eq_add]
  ring

/-- Pointwise evaluation of `C R n` at `-x` over any commutative ring `R` for every integer
`n : ℤ`: `(C R n).eval (-x) = (n.negOnePow : R) * (C R n).eval x`. -/
theorem C_eval_neg (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    (C R n).eval (-x) = (n.negOnePow : R) * (C R n).eval x := by
  have h := congrArg (eval x) (C_comp_neg_X R n)
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using h

end Parity

section OrderedRingInequalities

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma S_eval_step_gap {x : R} (hx : 2 ≤ x) (n : ℕ) :
    0 ≤ (S R (n : ℤ)).eval x ∧
      (S R (n : ℤ)).eval x + 1 ≤ (S R ((n + 1 : ℕ) : ℤ)).eval x := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, S_zero, eval_one, zero_add, Nat.cast_one, S_one, eval_X]
    exact ⟨zero_le_one, by linarith⟩
  | succ k ih =>
    have hnonneg : 0 ≤ (S R ((k + 1 : ℕ) : ℤ)).eval x := by linarith [ih.1, ih.2]
    have hrec : (S R ((k + 2 : ℕ) : ℤ)).eval x =
        x * (S R ((k + 1 : ℕ) : ℤ)).eval x - (S R (k : ℤ)).eval x := by
      have h := congrArg (eval x) (S_add_two R (k : ℤ))
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, eval_sub, eval_mul, eval_X] using h
    have hmul : 2 * (S R ((k + 1 : ℕ) : ℤ)).eval x ≤
        x * (S R ((k + 1 : ℕ) : ℤ)).eval x :=
      mul_le_mul_of_nonneg_right hx hnonneg
    refine ⟨hnonneg, ?_⟩
    linarith [ih.2]

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ x` and every `n : ℕ`,
`1 ≤ (S R (n + 1)).eval x - (S R n).eval x`. -/
theorem one_le_S_eval_succ_sub {x : R} (hx : 2 ≤ x) (n : ℕ) :
    1 ≤ (S R ((n + 1 : ℕ) : ℤ)).eval x - (S R (n : ℤ)).eval x := by
  linarith [(S_eval_step_gap hx n).2]

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ x`, `(S R n).eval x`
dominates `n + 1` for every `n : ℕ`. -/
theorem natCast_add_one_le_S_eval_unimodular_trace {x : R} (hx : 2 ≤ x) (n : ℕ) :
    (n : R) + 1 ≤ (S R (n : ℤ)).eval x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hgap := (S_eval_step_gap hx k).2
    simp only [Nat.cast_add, Nat.cast_one] at hgap ⊢
    linarith

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ x`,
`(S R n).eval x` is strictly positive for every `n : ℕ`. -/
theorem S_eval_pos_of_two_le {x : R} (hx : 2 ≤ x) (n : ℕ) :
    0 < (S R (n : ℤ)).eval x := by
  have hpos : (0 : R) < (n : R) + 1 := by
    linarith [Nat.cast_nonneg (α := R) n, zero_lt_one (α := R)]
  exact hpos.trans_le (natCast_add_one_le_S_eval_unimodular_trace hx n)

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ x`,
`n ↦ (S R n).eval x` is monotone on `ℕ`. -/
theorem S_eval_mono_nat {x : R} (hx : 2 ≤ x) (n : ℕ) :
    (S R (n : ℤ)).eval x ≤ (S R ((n + 1 : ℕ) : ℤ)).eval x := by
  linarith [(S_eval_step_gap hx n).2, zero_le_one (α := R)]

private lemma abs_S_eval_eq_eval_abs {x : R} (hx : 2 ≤ |x|) (n : ℕ) :
    |(S R (n : ℤ)).eval x| = (S R (n : ℤ)).eval |x| := by
  have hnonneg : 0 ≤ (S R (n : ℤ)).eval |x| := (S_eval_step_gap hx n).1
  rcases le_total 0 x with hx0 | hx0
  · have hxa : |x| = x := abs_of_nonneg hx0
    rw [hxa] at hnonneg ⊢
    exact abs_of_nonneg hnonneg
  · have hxabs : |x| = -x := abs_of_nonpos hx0
    have hev : (S R (n : ℤ)).eval x = ((n : ℤ).negOnePow : R) * (S R (n : ℤ)).eval |x| := by
      rw [hxabs]
      simpa only [neg_neg] using S_eval_neg R (n : ℤ) (-x)
    have habs1 : |((n : ℤ).negOnePow : R)| = 1 := by
      rw [Int.coe_negOnePow, abs_pow, abs_neg, abs_one, one_pow]
    rw [hev, abs_mul, habs1, one_mul, abs_of_nonneg hnonneg]

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ |x|`,
`n ↦ |(S R n).eval x|` is monotone on `ℕ`. -/
theorem abs_S_eval_mono {x : R} (hx : 2 ≤ |x|) (n : ℕ) :
    |(S R (n : ℤ)).eval x| ≤ |(S R ((n + 1 : ℕ) : ℤ)).eval x| := by
  rw [abs_S_eval_eq_eval_abs hx n, abs_S_eval_eq_eval_abs hx (n + 1)]
  exact S_eval_mono_nat hx n

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ |x|`,
`(n : R) + 1 ≤ |(S R n).eval x|` for every `n : ℕ`. -/
theorem natCast_add_one_le_abs_S_eval {x : R} (hx : 2 ≤ |x|) (n : ℕ) :
    (n : R) + 1 ≤ |(S R (n : ℤ)).eval x| := by
  rw [abs_S_eval_eq_eval_abs hx n]
  exact natCast_add_one_le_S_eval_unimodular_trace hx n

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ |x|` and `1 ≤ n`,
`2 ≤ |(S R n).eval x|`. -/
theorem two_le_abs_S_eval {x : R} (hx : 2 ≤ |x|) {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ |(S R (n : ℤ)).eval x| := by
  have hn' : (2 : R) ≤ (n : R) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  exact hn'.trans (natCast_add_one_le_abs_S_eval hx n)

/-- Over any linearly strictly ordered commutative ring `R`, two-sided sandwich inequality on
`|x * (S R (n - 1)).eval x|` for `2 ≤ |x|` and `1 ≤ n`:
`|(S R n).eval x| ≤ |x * (S R (n - 1)).eval x| ≤ 2 * |(S R n).eval x|`. -/
theorem S_eval_sandwich {x : R} (hx : 2 ≤ |x|) {n : ℕ} (hn : 1 ≤ n) :
    |(S R (n : ℤ)).eval x| ≤ |x * (S R ((n - 1 : ℕ) : ℤ)).eval x| ∧
      |x * (S R ((n - 1 : ℕ) : ℤ)).eval x| ≤ 2 * |(S R (n : ℤ)).eval x| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, abs_mul, abs_S_eval_eq_eval_abs hx (m + 1),
    abs_S_eval_eq_eval_abs hx m]
  rcases m with _ | k
  · simp only [Nat.cast_zero, zero_add, Nat.cast_one, S_one, eval_X, S_zero, eval_one, mul_one]
    exact ⟨le_rfl, by linarith [abs_nonneg x]⟩
  · have hrec : (S R ((k + 2 : ℕ) : ℤ)).eval |x| =
        |x| * (S R ((k + 1 : ℕ) : ℤ)).eval |x| - (S R (k : ℤ)).eval |x| := by
      have h := congrArg (eval |x|) (S_add_two R (k : ℤ))
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, eval_sub, eval_mul, eval_X] using h
    have hnn_k : 0 ≤ (S R (k : ℤ)).eval |x| := (S_eval_step_gap hx k).1
    have hmono : (S R (k : ℤ)).eval |x| ≤ (S R ((k + 2 : ℕ) : ℤ)).eval |x| :=
      (S_eval_mono_nat hx k).trans (S_eval_mono_nat hx (k + 1))
    constructor <;> linarith

/-- Over any linearly strictly ordered commutative ring `R`, when `5 ≤ 2 * |x|`, consecutive
Chebyshev evaluations double at every step: `2 * |(S R n).eval x| ≤ |(S R (n + 1)).eval x|`. -/
theorem two_mul_abs_S_eval_le_succ {x : R} (hx : 5 ≤ 2 * |x|) (n : ℕ) :
    2 * |(S R (n : ℤ)).eval x| ≤ |(S R ((n + 1 : ℕ) : ℤ)).eval x| := by
  have hx2 : 2 ≤ |x| := by
    linarith [zero_le_one (α := R)]
  rw [abs_S_eval_eq_eval_abs hx2 n, abs_S_eval_eq_eval_abs hx2 (n + 1)]
  induction n with
  | zero =>
    simp only [Nat.cast_zero, S_zero, eval_one, mul_one, zero_add, Nat.cast_one, S_one, eval_X]
    linarith [zero_le_one (α := R)]
  | succ k ih =>
    have hrec : (S R ((k + 2 : ℕ) : ℤ)).eval |x| =
        |x| * (S R ((k + 1 : ℕ) : ℤ)).eval |x| - (S R (k : ℤ)).eval |x| := by
      have h := congrArg (eval |x|) (S_add_two R (k : ℤ))
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, eval_sub, eval_mul, eval_X] using h
    have hnonneg : 0 ≤ (S R ((k + 1 : ℕ) : ℤ)).eval |x| := (S_eval_step_gap hx2 (k + 1)).1
    have hmul : 5 * (S R ((k + 1 : ℕ) : ℤ)).eval |x| ≤
        2 * (|x| * (S R ((k + 1 : ℕ) : ℤ)).eval |x|) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx hnonneg
    linarith

end OrderedRingInequalities

section DerivativeBounds

/-- The formal derivative of `S R 0 = 1` over any commutative ring `R` is `0`. -/
theorem derivative_S_zero (R : Type*) [CommRing R] : (S R 0).derivative = 0 := by
  simp

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma derivative_S_eval_step {x : R} (hx : 2 ≤ x) (n : ℕ) :
    0 ≤ (S R (n : ℤ)).derivative.eval x ∧
      (S R (n : ℤ)).derivative.eval x + 1 ≤ (S R ((n + 1 : ℕ) : ℤ)).derivative.eval x := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, S_zero, derivative_one, eval_zero, zero_add, Nat.cast_one, S_one,
      derivative_X, eval_one]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have hd_nonneg : 0 ≤ (S R ((k + 1 : ℕ) : ℤ)).derivative.eval x := by
      linarith [ih.1, ih.2, zero_le_one (α := R)]
    have hrec : (S R ((k + 2 : ℕ) : ℤ)).derivative =
        X * (S R ((k + 1 : ℕ) : ℤ)).derivative + S R ((k + 1 : ℕ) : ℤ) -
          (S R (k : ℤ)).derivative := by
      have h := congrArg derivative (S_add_two R (k : ℤ))
      simp only [derivative_sub, derivative_mul, derivative_X, one_mul] at h
      have h' : (S R ((k + 2 : ℕ) : ℤ)).derivative =
          S R ((k + 1 : ℕ) : ℤ) + X * (S R ((k + 1 : ℕ) : ℤ)).derivative -
            (S R (k : ℤ)).derivative := by
        simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
      linear_combination h'
    have heval : (S R ((k + 2 : ℕ) : ℤ)).derivative.eval x =
        x * (S R ((k + 1 : ℕ) : ℤ)).derivative.eval x + (S R ((k + 1 : ℕ) : ℤ)).eval x -
          (S R (k : ℤ)).derivative.eval x := by
      have h := congrArg (eval x) hrec
      simpa only [eval_sub, eval_add, eval_mul, eval_X] using h
    have hmul : 2 * (S R ((k + 1 : ℕ) : ℤ)).derivative.eval x ≤
        x * (S R ((k + 1 : ℕ) : ℤ)).derivative.eval x :=
      mul_le_mul_of_nonneg_right hx hd_nonneg
    have hSnn : 0 ≤ (S R ((k + 1 : ℕ) : ℤ)).eval x := (S_eval_step_gap hx (k + 1)).1
    refine ⟨hd_nonneg, ?_⟩
    linarith [ih.2]

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ x` and any `n : ℕ`,
`1 ≤ (S R (n + 1)).derivative.eval x - (S R n).derivative.eval x`. -/
theorem one_le_derivative_S_eval_succ_sub {x : R} (hx : 2 ≤ x) (n : ℕ) :
    1 ≤ (S R ((n + 1 : ℕ) : ℤ)).derivative.eval x - (S R (n : ℤ)).derivative.eval x := by
  linarith [(derivative_S_eval_step hx n).2]

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ x` and any `n : ℕ`,
the derivative `(S R n).derivative.eval x` is nonnegative. -/
theorem derivative_S_eval_nonneg_of_two_le {x : R} (hx : 2 ≤ x) (n : ℕ) :
    0 ≤ (S R (n : ℤ)).derivative.eval x :=
  (derivative_S_eval_step hx n).1

/-- Over any linearly strictly ordered commutative ring `R`, for `2 ≤ x` and `1 ≤ n`,
the derivative `(S R n).derivative.eval x` is strictly positive. -/
theorem derivative_S_eval_pos_of_two_le {x : R} (hx : 2 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    0 < (S R (n : ℤ)).derivative.eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm := derivative_S_eval_step hx m
  linarith [zero_lt_one (α := R), hm.1, hm.2]

end DerivativeBounds

section BinetFormula

/-- Larger quadratic Binet root `λ_+(x) = (x + √(x² - 4)) / 2` for `x ≥ 2`. -/
@[expose] noncomputable def binetRootPlus (x : ℝ) : ℝ :=
  (x + Real.sqrt (x ^ 2 - 4)) / 2

/-- Smaller quadratic Binet root `λ_-(x) = (x - √(x² - 4)) / 2` for `x ≥ 2`. -/
@[expose] noncomputable def binetRootMinus (x : ℝ) : ℝ :=
  (x - Real.sqrt (x ^ 2 - 4)) / 2

/-- Definitional expansion of `binetRootPlus`. -/
theorem binetRootPlus_def (x : ℝ) : binetRootPlus x = (x + Real.sqrt (x ^ 2 - 4)) / 2 := rfl

/-- Definitional expansion of `binetRootMinus`. -/
theorem binetRootMinus_def (x : ℝ) : binetRootMinus x = (x - Real.sqrt (x ^ 2 - 4)) / 2 := rfl

/-- Sum of the two Binet roots: `binetRootPlus x + binetRootMinus x = x`. -/
theorem binetRootPlus_add_binetRootMinus (x : ℝ) :
    binetRootPlus x + binetRootMinus x = x := by
  rw [binetRootPlus_def, binetRootMinus_def]; ring

/-- Product of the two Binet roots when `2 ≤ x`: `binetRootPlus x * binetRootMinus x = 1`. -/
theorem binetRootPlus_mul_binetRootMinus {x : ℝ} (hx : 2 ≤ x) :
    binetRootPlus x * binetRootMinus x = 1 := by
  rw [binetRootPlus_def, binetRootMinus_def]
  have hsq : Real.sqrt (x ^ 2 - 4) ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  linear_combination -hsq / 4

/-- Order bounds `1 ≤ binetRootPlus x` and `0 < binetRootMinus x ≤ 1` when `2 ≤ x`. -/
theorem binetRoot_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ binetRootPlus x ∧ 0 < binetRootMinus x ∧ binetRootMinus x ≤ 1 := by
  have hplus : 1 ≤ binetRootPlus x := by
    rw [binetRootPlus_def]
    linarith [Real.sqrt_nonneg (x ^ 2 - 4)]
  have hmul := binetRootPlus_mul_binetRootMinus hx
  have hplus_pos : 0 < binetRootPlus x := lt_of_lt_of_le zero_lt_one hplus
  have hminus_pos : 0 < binetRootMinus x := by nlinarith [hplus_pos]
  have hminus_le : binetRootMinus x ≤ 1 := by nlinarith [hplus_pos]
  exact ⟨hplus, hminus_pos, hminus_le⟩

/-- Whenever `2 < x`, the two Binet roots satisfy strict inequality
`binetRootMinus x < binetRootPlus x`. -/
theorem binetRootMinus_lt_binetRootPlus {x : ℝ} (hx : 2 < x) :
    binetRootMinus x < binetRootPlus x := by
  rw [binetRootMinus_def, binetRootPlus_def]
  have hs : 0 < Real.sqrt (x ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

/-- Finite-sum Binet formula for `S ℝ n` at any `x ≥ 2` (including `x = 2`):
`(S ℝ n).eval x = ∑ j ∈ Finset.range (n + 1), binetRootPlus x ^ j * binetRootMinus x ^ (n - j)`. -/
theorem S_eval_eq_sum_binet {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    (S ℝ (n : ℤ)).eval x =
      ∑ j ∈ Finset.range (n + 1), binetRootPlus x ^ j * binetRootMinus x ^ (n - j) := by
  set α : ℝ := binetRootPlus x
  set β : ℝ := binetRootMinus x
  have hsum : α + β = x := binetRootPlus_add_binetRootMinus x
  have hmul : α * β = 1 := binetRootPlus_mul_binetRootMinus hx
  let U : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)
  have hU_rec : ∀ k : ℕ, x * U (k + 1) = U (k + 2) + U k := fun k ↦ by
    have hsplit1 : α * U (k + 1) =
        α ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), α ^ (j + 1) * β ^ (k + 1 - j) := by
      dsimp only [U]
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, Nat.sub_self, pow_zero, mul_one,
        ← pow_succ', add_comm (α ^ (k + 2))]
      refine congrArg (· + α ^ (k + 2)) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← mul_assoc, ← pow_succ']
    have hsplit2 : β * U (k + 1) =
        β ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), α ^ (j + 1) * β ^ (k + 2 - (j + 1)) := by
      dsimp only [U]
      rw [Finset.sum_range_succ', Nat.sub_zero, mul_add, Finset.mul_sum, pow_zero, one_mul,
        ← pow_succ', add_comm (β ^ (k + 2))]
      refine congrArg (· + β ^ (k + 2)) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show k + 1 - (j + 1) = k - j by omega, show k + 2 - (j + 1) = k - j + 1 by omega,
        pow_succ β]
      ring
    have hshift :
        ∑ j ∈ Finset.range (k + 1), α ^ (j + 1) * β ^ (k + 1 - j) =
          ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ' α, pow_succ β]
      calc α * α ^ j * (β ^ (k - j) * β) = (α * β) * (α ^ j * β ^ (k - j)) := by ring
        _ = α ^ j * β ^ (k - j) := by rw [hmul, one_mul]
    have hU2 : U (k + 2) =
        β ^ (k + 2) + α ^ (k + 2) +
          ∑ j ∈ Finset.range (k + 1), α ^ (j + 1) * β ^ (k + 2 - (j + 1)) := by
      dsimp only [U]
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero, pow_zero,
        pow_zero, one_mul, mul_one]
      ring
    calc x * U (k + 1) = α * U (k + 1) + β * U (k + 1) := by rw [← hsum, add_mul]
      _ = U (k + 2) + U k := by rw [hsplit1, hsplit2, hU2, hshift]; dsimp only [U]; ring
  suffices h : (S ℝ (n : ℤ)).eval x = U n from h
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one =>
    simp only [Nat.cast_one, S_one, eval_X, U, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pow_zero, Nat.sub_zero, pow_one, one_mul, Nat.sub_self, mul_one]
    linarith [hsum]
  | more k ih0 ih1 =>
    have hrec : (S ℝ ((k + 2 : ℕ) : ℤ)).eval x =
        x * (S ℝ ((k + 1 : ℕ) : ℤ)).eval x - (S ℝ (k : ℤ)).eval x := by
      have h := congrArg (eval x) (S_add_two ℝ (k : ℤ))
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, eval_sub, eval_mul, eval_X] using h
    rw [hrec, ih1, ih0, hU_rec k]
    ring

/-- Closed-form Binet power formula for `C ℝ n` at any `x ≥ 2`:
`(C ℝ n).eval x = binetRootPlus x ^ n + binetRootMinus x ^ n`. -/
theorem C_eval_eq_pow_binet {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    (C ℝ (n : ℤ)).eval x = binetRootPlus x ^ n + binetRootMinus x ^ n := by
  set α : ℝ := binetRootPlus x
  set β : ℝ := binetRootMinus x
  have hsum : α + β = x := binetRootPlus_add_binetRootMinus x
  have hmul : α * β = 1 := binetRootPlus_mul_binetRootMinus hx
  have hα_sq : α ^ 2 = x * α - 1 := by linear_combination α * hsum - hmul
  have hβ_sq : β ^ 2 = x * β - 1 := by linear_combination β * hsum - hmul
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp [hsum]
  | more k ih0 ih1 =>
    have hrec : (C ℝ ((k + 2 : ℕ) : ℤ)).eval x =
        x * (C ℝ ((k + 1 : ℕ) : ℤ)).eval x - (C ℝ (k : ℤ)).eval x := by
      have h := congrArg (eval x) (C_add_two ℝ (k : ℤ))
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, eval_sub, eval_mul, eval_X] using h
    rw [hrec, ih1, ih0]
    linear_combination -α ^ k * hα_sq - β ^ k * hβ_sq

/-- Denominator-free Binet formula for `S ℝ (k - 1)` when `2 ≤ x`:
`Real.sqrt (x ^ 2 - 4) * (S ℝ ((k : ℤ) - 1)).eval x =
binetRootPlus x ^ k - binetRootMinus x ^ k`. -/
theorem sqrt_sub_four_mul_S_eval {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ 2 - 4) * (S ℝ ((k : ℤ) - 1)).eval x =
      ((x + Real.sqrt (x ^ 2 - 4)) / 2) ^ k - ((x - Real.sqrt (x ^ 2 - 4)) / 2) ^ k := by
  set s : ℝ := Real.sqrt (x ^ 2 - 4)
  set α : ℝ := (x + s) / 2
  set β : ℝ := (x - s) / 2
  have hs_sq : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hα_sq : α ^ 2 = x * α - 1 := by
    dsimp only [α]
    linear_combination hs_sq / 4
  have hβ_sq : β ^ 2 = x * β - 1 := by
    dsimp only [β]
    linear_combination hs_sq / 4
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, sub_self, S_zero, eval_one, mul_one, pow_one]
    dsimp only [α, β]
    ring
  | more m ih0 ih1 =>
    have hrec : (S ℝ (((m + 2 : ℕ) : ℤ) - 1)).eval x =
        x * (S ℝ (((m + 1 : ℕ) : ℤ) - 1)).eval x - (S ℝ ((m : ℤ) - 1)).eval x := by
      have h := congrArg (eval x) (S_add_two ℝ ((m : ℤ) - 1))
      have h1 : (m : ℤ) - 1 + 2 = ((m + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
      have h2 : (m : ℤ) - 1 + 1 = ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [h1, h2] at h
      simpa only [eval_sub, eval_mul, eval_X] using h
    calc
      s * (S ℝ (((m + 2 : ℕ) : ℤ) - 1)).eval x
          = x * (s * (S ℝ (((m + 1 : ℕ) : ℤ) - 1)).eval x) -
              s * (S ℝ ((m : ℤ) - 1)).eval x := by rw [hrec]; ring
      _ = x * (α ^ (m + 1) - β ^ (m + 1)) - (α ^ m - β ^ m) := by rw [ih1, ih0]
      _ = (x * α - 1) * α ^ m - (x * β - 1) * β ^ m := by ring
      _ = α ^ 2 * α ^ m - β ^ 2 * β ^ m := by rw [hα_sq, hβ_sq]
      _ = α ^ (m + 2) - β ^ (m + 2) := by ring

/-- Closed-form Binet quotient for `(S ℝ ((k : ℤ) - 1)).eval x` when `2 < x`. -/
theorem S_eval_eq_binet_div {x : ℝ} (hx : 2 < x) (k : ℕ) :
    (S ℝ ((k : ℤ) - 1)).eval x =
      (((x + Real.sqrt (x ^ 2 - 4)) / 2) ^ k - ((x - Real.sqrt (x ^ 2 - 4)) / 2) ^ k) /
        Real.sqrt (x ^ 2 - 4) := by
  have hs_pos : 0 < Real.sqrt (x ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
  exact eq_div_of_mul_eq hs_pos.ne'
    (by rw [mul_comm]; exact sqrt_sub_four_mul_S_eval hx.le k)

end BinetFormula

section ChebyshevWitnesses

/- Sharpness witness for derivative positivity of `S ℝ n`:
`(S ℝ 0).derivative.eval x = 0` for all `x` (so `1 ≤ n` is sharp in
`derivative_S_eval_pos_of_two_le`), whereas `(S ℝ 1).derivative.eval 2 = 1 > 0` and
`(S ℝ 2).derivative.eval (-1) = -2 < 0` (so `2 ≤ x` cannot be omitted in
`derivative_S_eval_nonneg_of_two_le`). -/
private theorem S_eval_derivative_zero_sharpness :
    (∀ x : ℝ, (S ℝ 0).derivative.eval x = 0) ∧
      (S ℝ 1).derivative.eval 2 = 1 ∧
      (S ℝ 2).derivative.eval (-1) = -2 := by
  refine ⟨fun x ↦ by simp, by simp, ?_⟩
  rw [S_two, derivative_sub, derivative_pow, derivative_X, derivative_one]
  norm_num

/- Sharpness witness for the `5 ≤ 2 * |x|` doubling threshold on `S`:
at `x = 5 / 2` doubling holds strictly at `n = 0` and `n = 1`, whereas at the boundary `x = 2`
one has `|(S ℝ 2).eval 2| = 3 < 4 = 2 * |(S ℝ 1).eval 2|`. -/
private theorem S_eval_five_halves_witness :
    2 * |(S ℝ 0).eval (5 / 2)| < |(S ℝ 1).eval (5 / 2)| ∧
      2 * |(S ℝ 1).eval (5 / 2)| < |(S ℝ 2).eval (5 / 2)| ∧
      |(S ℝ 2).eval 2| < 2 * |(S ℝ 1).eval 2| := by
  norm_num [S_two]

end ChebyshevWitnesses

end PaperLib.Polynomial.Chebyshev

/-! ### 2. Tridiagonal Toeplitz Matrices, Determinants, and Eigenvalue Positivity -/

namespace PaperLib.Matrix

open _root_.Matrix

section ToeplitzTridiag

/-- Symmetric `n × n` tridiagonal Toeplitz matrix with constant diagonal `x` and first sub- and
super-diagonals `1` (`0` elsewhere). For `n = 0`, this is the empty `0 × 0` matrix. -/
@[expose] def toeplitzTridiag {R : Type*} [Zero R] [One R] (n : ℕ) (x : R) :
    _root_.Matrix (Fin n) (Fin n) R :=
  _root_.Matrix.of fun i j ↦
    if i = j then x
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

/-- Definitional expansion of `PaperLib.Matrix.toeplitzTridiag`. -/
theorem toeplitzTridiag_def {R : Type*} [Zero R] [One R] (n : ℕ) (x : R) :
    toeplitzTridiag n x = _root_.Matrix.of fun i j ↦
      if i = j then x
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
      else 0 := rfl

private lemma toeplitzTridiag_apply_eq {R : Type*} [Zero R] [One R] {n : ℕ} (x : R)
    (i j : Fin n) :
    toeplitzTridiag n x i j =
      if i = j then x
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
      else 0 := rfl

/-- Diagonal entries of `PaperLib.Matrix.toeplitzTridiag n x` equal `x`. -/
@[simp, grind =] theorem toeplitzTridiag_apply_self {R : Type*} [Zero R] [One R] {n : ℕ}
    (x : R) (i : Fin n) : toeplitzTridiag n x i i = x := by
  simp [toeplitzTridiag_apply_eq]

/-- Superdiagonal entries `(i, j)` with `i + 1 = j` of `PaperLib.Matrix.toeplitzTridiag n x` equal
`1`. -/
@[simp, grind =] theorem toeplitzTridiag_succ {R : Type*} [Zero R] [One R] {n : ℕ}
    (x : R) {i j : Fin n} (h : i.val + 1 = j.val) :
    toeplitzTridiag n x i j = 1 := by
  have hne : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [toeplitzTridiag_apply_eq, hne, h]

/-- Subdiagonal entries `(i, j)` with `j + 1 = i` of `PaperLib.Matrix.toeplitzTridiag n x` equal
`1`. -/
@[simp, grind =] theorem toeplitzTridiag_pred {R : Type*} [Zero R] [One R] {n : ℕ}
    (x : R) {i j : Fin n} (h : j.val + 1 = i.val) :
    toeplitzTridiag n x i j = 1 := by
  have hne : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [toeplitzTridiag_apply_eq, hne, h]

/-- Entries of `PaperLib.Matrix.toeplitzTridiag n x` outside the main diagonal and adjacent
off-diagonals vanish. -/
@[simp, grind =] theorem toeplitzTridiag_eq_zero_of_dist_gt_one {R : Type*} [Zero R] [One R]
    {n : ℕ} (x : R) {i j : Fin n} (hij : i ≠ j) (h1 : i.val + 1 ≠ j.val)
    (h2 : j.val + 1 ≠ i.val) :
    toeplitzTridiag n x i j = 0 := by
  simp [toeplitzTridiag_apply_eq, hij, h1, h2]

/-- Every `PaperLib.Matrix.toeplitzTridiag n x` is symmetric
(`(toeplitzTridiag n x)ᵀ = toeplitzTridiag n x`). -/
@[simp, grind =] theorem toeplitzTridiag_transpose {R : Type*} [Zero R] [One R]
    (n : ℕ) (x : R) : (toeplitzTridiag n x)ᵀ = toeplitzTridiag n x := by
  ext i j
  rw [transpose_apply, toeplitzTridiag_apply_eq, toeplitzTridiag_apply_eq]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

/-- Over `ℝ`, `PaperLib.Matrix.toeplitzTridiag n x` equals
`Matrix.symTridiag n (fun _ ↦ x) (fun _ ↦ 1)`. -/
theorem toeplitzTridiag_real_eq_symTridiag (n : ℕ) (x : ℝ) :
    toeplitzTridiag n x = _root_.Matrix.symTridiag n (fun _ ↦ x) (fun _ ↦ 1) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : i.val + 1 = j.val
    · have hsym := symTridiag_succ (N := n) (fun _ ↦ x) (fun _ ↦ 1) ⟨i.val, by omega⟩
      rw [show (⟨i.val, by omega⟩ : Fin n) = i from rfl,
        show (⟨i.val + 1, by omega⟩ : Fin n) = j from Fin.ext h1] at hsym
      exact (toeplitzTridiag_succ x h1).trans hsym.symm
    · by_cases h2 : j.val + 1 = i.val
      · have hsym := symTridiag_pred (N := n) (fun _ ↦ x) (fun _ ↦ 1) ⟨j.val, by omega⟩
        rw [show (⟨j.val + 1, by omega⟩ : Fin n) = i from Fin.ext h2,
          show (⟨j.val, by omega⟩ : Fin n) = j from rfl] at hsym
        exact (toeplitzTridiag_pred x h2).trans hsym.symm
      · exact (toeplitzTridiag_eq_zero_of_dist_gt_one x hij h1 h2).trans
          (symTridiag_eq_zero_of_dist_gt_one (fun _ ↦ x) (fun _ ↦ 1) hij h1 h2).symm

end ToeplitzTridiag

section DeterminantAndSpectrum

private lemma toeplitzTridiag_submatrix_succ {R : Type*} [Zero R] [One R] (n : ℕ) (x : R) :
    (toeplitzTridiag (n + 1) x).submatrix Fin.succ Fin.succ = toeplitzTridiag n x := by
  ext i j
  rw [submatrix_apply, toeplitzTridiag_apply_eq, toeplitzTridiag_apply_eq]
  simp [Fin.succ_inj]

/-- Over any commutative ring `R`, the determinant of the `n × n` tridiagonal Toeplitz matrix
`toeplitzTridiag n x` equals `(Polynomial.Chebyshev.S R n).eval x`. -/
theorem det_toeplitzTridiag {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (toeplitzTridiag n x).det = (_root_.Polynomial.Chebyshev.S R (n : ℤ)).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    set M := toeplitzTridiag (k + 2) x with hM
    have hM00 : M 0 0 = x := by simp [hM]
    have hM01 : M 0 (Fin.succ 0) = 1 := by
      rw [hM]; exact toeplitzTridiag_succ x (by simp)
    have hM10 : M (Fin.succ 0) 0 = 1 := by
      rw [hM]; exact toeplitzTridiag_pred x (by simp)
    have hM0_tail : ∀ j : Fin k, M 0 j.succ.succ = 0 := fun j ↦ by
      rw [hM]
      exact toeplitzTridiag_eq_zero_of_dist_gt_one x (Fin.succ_ne_zero _).symm
        (by dsimp; omega) (by dsimp; omega)
    have hM_tail0 : ∀ i : Fin k, M i.succ.succ 0 = 0 := fun i ↦ by
      rw [hM]
      exact toeplitzTridiag_eq_zero_of_dist_gt_one x (Fin.succ_ne_zero _)
        (by dsimp; omega) (by dsimp; omega)
    have hminor0 : (M.submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det =
        (toeplitzTridiag (k + 1) x).det := by
      rw [show (0 : Fin (k + 2)).succAbove = Fin.succ from funext Fin.zero_succAbove, hM,
        toeplitzTridiag_submatrix_succ]
    have hminor1 : (M.submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove).det =
        (toeplitzTridiag k x).det := by
      set B := M.submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove
      rw [_root_.Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
      have hB00 : B 0 0 = 1 := by simpa [B] using hM10
      have hBtail : ∀ i : Fin k, B i.succ 0 = 0 := fun i ↦ by simpa [B] using hM_tail0 i
      have hBsub : B.submatrix (0 : Fin (k + 1)).succAbove Fin.succ = toeplitzTridiag k x := by
        rw [show B.submatrix (0 : Fin (k + 1)).succAbove Fin.succ =
            (M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ by ext i j; simp [B], hM,
          toeplitzTridiag_submatrix_succ, toeplitzTridiag_submatrix_succ]
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [hBtail i], add_zero, Fin.val_zero, pow_zero,
        one_mul, hB00, hBsub, one_mul]
    have hS : (_root_.Polynomial.Chebyshev.S R ((k + 2 : ℕ) : ℤ)).eval x =
        x * (_root_.Polynomial.Chebyshev.S R ((k + 1 : ℕ) : ℤ)).eval x -
          (_root_.Polynomial.Chebyshev.S R (k : ℤ)).eval x := by
      have h := congrArg (_root_.Polynomial.eval x)
        (_root_.Polynomial.Chebyshev.S_add_two R (k : ℤ))
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, _root_.Polynomial.eval_sub,
        _root_.Polynomial.eval_mul, _root_.Polynomial.eval_X] using h
    rw [_root_.Matrix.det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun j _ ↦ by simp [hM0_tail j], add_zero, Fin.val_zero, pow_zero,
      one_mul, hM00, hminor0, Fin.val_succ, Fin.val_zero, pow_one, hM01, hminor1, ih0, ih1, hS]
    ring

/-- For `1 ≤ n` and `2 ≤ x`, every real eigenvalue `μ` of `Matrix.toLin' (toeplitzTridiag n x)`
is strictly positive. -/
theorem eigenvalue_pos_toeplitzTridiag {n : ℕ} (hn : 1 ≤ n) {x μ : ℝ} (hx : 2 ≤ x)
    (hμ : Module.End.HasEigenvalue (_root_.Matrix.toLin' (toeplitzTridiag n x)) μ) : 0 < μ := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, Real.dist_eq, toeplitzTridiag_apply_self] at hk
  have hfilt : ∑ j ∈ Finset.univ.erase k, ‖toeplitzTridiag n x k j‖ =
      ∑ j ∈ (Finset.univ.erase k).filter (fun j : Fin n ↦ k.val + 1 = j.val ∨ j.val + 1 = k.val),
        ‖toeplitzTridiag n x k j‖ := by
    refine (Finset.sum_filter_of_ne fun j hj hne ↦ ?_).symm
    by_contra hnot
    push Not at hnot
    have hz : toeplitzTridiag n x k j = 0 :=
      toeplitzTridiag_eq_zero_of_dist_gt_one x (Finset.mem_erase.mp hj).1.symm hnot.1 hnot.2
    exact hne (by simp [hz])
  have hsub : (Finset.univ.erase k).filter (fun j : Fin n ↦ k.val + 1 = j.val ∨ j.val + 1 = k.val) ⊆
      ({⟨min (k.val + 1) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩,
        ⟨k.val - 1, by omega⟩} : Finset (Fin n)) := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with h1 | h2
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp; omega)))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))
  have hsum_le : ∑ j ∈ Finset.univ.erase k, ‖toeplitzTridiag n x k j‖ ≤ 2 := by
    rw [hfilt]
    calc
      ∑ j ∈ (Finset.univ.erase k).filter (fun j : Fin n ↦ k.val + 1 = j.val ∨ j.val + 1 = k.val),
          ‖toeplitzTridiag n x k j‖
          ≤ ∑ _j ∈ (Finset.univ.erase k).filter
              (fun j : Fin n ↦ k.val + 1 = j.val ∨ j.val + 1 = k.val), (1 : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rcases (Finset.mem_filter.mp hj).2 with h1 | h2
            · rw [toeplitzTridiag_succ x h1, norm_one]
            · rw [toeplitzTridiag_pred x h2, norm_one]
      _ ≤ ∑ _j ∈ ({⟨min (k.val + 1) (n - 1),
              lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩,
            ⟨k.val - 1, by omega⟩} : Finset (Fin n)), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
      _ = ((({⟨min (k.val + 1) (n - 1),
              lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩,
            ⟨k.val - 1, by omega⟩} : Finset (Fin n)).card : ℕ) : ℝ) := by
          simp
      _ ≤ 2 := by exact_mod_cast Finset.card_le_two
  have hμ_ge : x - 2 ≤ μ := by
    have habs : x - μ ≤ |μ - x| := by linarith [neg_le_abs (μ - x)]
    linarith
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have h0_le : 0 ≤ μ := by linarith
    refine lt_of_le_of_ne h0_le fun hμ0 ↦ ?_
    subst hμ0
    have hdet0 : (toeplitzTridiag n (2 : ℝ)).det = 0 := by
      rw [← _root_.Matrix.det_mulVecLin]
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (by simpa [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero,
          _root_.Matrix.toLin'_apply'] using hμ)
    have hdet_pos : 0 < (toeplitzTridiag n (2 : ℝ)).det := by
      rw [det_toeplitzTridiag, _root_.Polynomial.Chebyshev.S_eval_two]
      have hge2 : (2 : ℝ) ≤ ((n : ℤ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      linarith
    exact hdet_pos.ne' hdet0
  · linarith

/-- For `1 ≤ n` and `2 ≤ x`, the real tridiagonal Toeplitz matrix `toeplitzTridiag n x` is
symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_toeplitzTridiag {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 2 ≤ x) :
    (toeplitzTridiag n x).PosDef := by
  have hH : (toeplitzTridiag n x).IsHermitian := by
    rw [isHermitian_iff_isSymm]; exact toeplitzTridiag_transpose n x
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  have hv := hH.mulVec_eigenvectorBasis i
  have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := hH.eigenvectorBasis.norm_eq_one i
    rw [show hH.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hμ : Module.End.HasEigenvalue
      (_root_.Matrix.toLin' (toeplitzTridiag n x)) (hH.eigenvalues i) := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    apply hne
    exact (Submodule.eq_bot_iff _).mp hbot _ (Module.End.mem_eigenspace_iff.mpr hv)
  exact eigenvalue_pos_toeplitzTridiag hn hx hμ

/-- For `1 ≤ n` and `2 ≤ x`, `toeplitzTridiag n x` is invertible (`IsUnit`). -/
theorem isUnit_toeplitzTridiag {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 2 ≤ x) :
    IsUnit (toeplitzTridiag n x) :=
  (posDef_toeplitzTridiag hn hx).isUnit

/-- For `1 ≤ n` and `2 ≤ x`, the inverse `(toeplitzTridiag n x)⁻¹` has strictly positive trace. -/
theorem trace_inv_pos_toeplitzTridiag {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 2 ≤ x) :
    0 < (toeplitzTridiag n x)⁻¹.trace := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (posDef_toeplitzTridiag hn hx).inv.trace_pos

/-- For `1 ≤ n` and `2 ≤ x`, every complex eigenvalue `μ : ℂ` of the complexified Toeplitz
matrix `(toeplitzTridiag n x).map Complex.ofRealHom` is real (`μ.im = 0`) and has strictly
positive real part (`0 < μ.re`). -/
theorem complex_eigenvalue_toeplitzTridiag {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 2 ≤ x) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (_root_.Matrix.toLin' ((toeplitzTridiag n x).map Complex.ofRealHom)) μ) :
    μ.im = 0 ∧ 0 < μ.re := by
  obtain ⟨v, hv_mem, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ)
  rw [Module.End.mem_eigenspace_iff, _root_.Matrix.toLin'_apply',
    _root_.Matrix.mulVecLin_apply] at hv_mem
  set u : Fin n → ℝ := fun i ↦ (v i).re
  set y : Fin n → ℝ := fun i ↦ (v i).im
  have hu_or_hy : u ≠ 0 ∨ y ≠ 0 := by
    by_contra! hzero
    apply hv_ne
    ext i
    exact Complex.ext (congrFun hzero.1 i) (congrFun hzero.2 i)
  have hsym_sum :
      ∑ i : Fin n, ∑ j : Fin n, u i * (toeplitzTridiag n x i j * y j) =
        ∑ i : Fin n, ∑ j : Fin n, y i * (toeplitzTridiag n x i j * u j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have ht : toeplitzTridiag n x j i = toeplitzTridiag n x i j := by
      simpa using congr_fun₂ (toeplitzTridiag_transpose n x) i j
    rw [ht]; ring
  have hquad : star v ⬝ᵥ ((toeplitzTridiag n x).map Complex.ofRealHom) *ᵥ v =
      ((u ⬝ᵥ toeplitzTridiag n x *ᵥ u + y ⬝ᵥ toeplitzTridiag n x *ᵥ y : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, map_apply, Complex.ofRealHom_eq_coe, Pi.star_apply,
      RCLike.star_def, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_add]
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_im, Complex.mul_im, sub_zero, zero_mul,
        add_zero, neg_mul, sub_neg_eq_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    · simp only [Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, zero_mul, add_zero,
        sub_zero, neg_mul, Finset.sum_const_zero]
      have hlin :
          (∑ i : Fin n, ∑ j : Fin n,
            ((v i).re * (toeplitzTridiag n x i j * (v j).im) +
              -((v i).im * (toeplitzTridiag n x i j * (v j).re)))) =
            (∑ i : Fin n, ∑ j : Fin n, u i * (toeplitzTridiag n x i j * y j)) -
              ∑ i : Fin n, ∑ j : Fin n, y i * (toeplitzTridiag n x i j * u j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [u, y]; ring
      rw [hlin, hsym_sum, sub_self]
  have hvv : star v ⬝ᵥ v = ((∑ i : Fin n, Complex.normSq (v i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj]
  have heq : μ * ((∑ i : Fin n, Complex.normSq (v i) : ℝ) : ℂ) =
      ((u ⬝ᵥ toeplitzTridiag n x *ᵥ u + y ⬝ᵥ toeplitzTridiag n x *ᵥ y : ℝ) : ℂ) := by
    rw [← hvv, ← smul_eq_mul, ← dotProduct_smul, ← hv_mem, hquad]
  have hnorm_pos : 0 < ∑ i : Fin n, Complex.normSq (v i) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hPD_r := posDef_toeplitzTridiag hn hx
  have hpos_r : 0 < u ⬝ᵥ toeplitzTridiag n x *ᵥ u + y ⬝ᵥ toeplitzTridiag n x *ᵥ y := by
    rcases hu_or_hy with hu | hy
    · exact add_pos_of_pos_of_nonneg (hPD_r.dotProduct_mulVec_pos hu)
        (hPD_r.posSemidef.dotProduct_mulVec_nonneg y)
    · exact add_pos_of_nonneg_of_pos (hPD_r.posSemidef.dotProduct_mulVec_nonneg u)
        (hPD_r.dotProduct_mulVec_pos hy)
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, zero_add] at hre him
  exact ⟨(mul_eq_zero.mp him).resolve_right hnorm_pos.ne',
    pos_of_mul_pos_left (hre.symm ▸ hpos_r) hnorm_pos.le⟩

/- Boundary witness at `x = 2`: `det (toeplitzTridiag 2 2) = 3` and
`det (toeplitzTridiag 3 2) = 4`, `toeplitzTridiag 3 2` is positive definite with positive inverse
trace, and every real or complex eigenvalue of `toeplitzTridiag 3 2` is real and strictly
positive. -/
private theorem toeplitzTridiag_det_two_witness :
    (toeplitzTridiag 2 (2 : ℝ)).det = 3 ∧
      (toeplitzTridiag 3 (2 : ℝ)).det = 4 ∧
      (toeplitzTridiag 3 (2 : ℝ)).PosDef ∧
      0 < (toeplitzTridiag 3 (2 : ℝ))⁻¹.trace ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (_root_.Matrix.toLin' (toeplitzTridiag 3 (2 : ℝ))) μ →
        0 < μ) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue
          (_root_.Matrix.toLin' ((toeplitzTridiag 3 (2 : ℝ)).map Complex.ofRealHom)) μ →
        μ.im = 0 ∧ 0 < μ.re := by
  refine ⟨?_, ?_, posDef_toeplitzTridiag (by decide) le_rfl,
    trace_inv_pos_toeplitzTridiag (by decide) le_rfl,
    fun μ hμ ↦ eigenvalue_pos_toeplitzTridiag (by decide) le_rfl hμ,
    fun μ hμ ↦ complex_eigenvalue_toeplitzTridiag (by decide) le_rfl hμ⟩
  · rw [det_toeplitzTridiag, _root_.Polynomial.Chebyshev.S_eval_two]; norm_num
  · rw [det_toeplitzTridiag, _root_.Polynomial.Chebyshev.S_eval_two]; norm_num

end DeterminantAndSpectrum

end PaperLib.Matrix
