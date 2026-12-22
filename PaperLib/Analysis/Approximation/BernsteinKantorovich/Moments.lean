module

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.Approximation.BernsteinKantorovich.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bernstein–Kantorovich Moments, Smoothness Bounds, and Voronovskaya Asymptotics

Exact raw and central moment formulas, variance enclosures, fourth-moment comparison,
Bohman–Korovkin uniform convergence and Shisha–Mond modulus rates, quantitative `C²([0, 1])`
Taylor and Acu–Gonska error estimates, Voronovskaya second-order asymptotics, and concrete
boundary-drift and discontinuous-indicator smoothing witnesses for the Bernstein–Kantorovich
operators `PaperLib.Polynomial.bernsteinKantorovich` and
`PaperLib.Approximation.bernsteinKantorovichPosLinearMap`.

## Main results

- `PaperLib.Polynomial.eval_bernsteinKantorovich_id`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich_sq`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich_sub_one`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich_sub_sq`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich_sub_pow_four`: exact raw moments of orders `1`
  and `2` and central moments of orders `1`, `2`, and `4` for all `n : ℕ` and `x : ℝ`.
- `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_centralMoment_zero`,
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_centralMoment_one`,
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_centralMoment_two`,
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_centralMoment_four`: central moments of
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap n` on `unitInterval`.
- `PaperLib.Polynomial.one_div_twelve_le_eval_bernsteinKantorovich_sub_sq`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich_sub_sq_le_one_div_three`,
  `PaperLib.Polynomial.mul_eval_bernsteinKantorovich_sub_pow_four_le`: strict variance positivity
  enclosures and sharp-order `(n + 1) * μ_{4, n}(x) ≤ 24 * μ_{2, n}(x)` comparison on `[0, 1]`.
- `PaperLib.Approximation.tendsto_bernsteinKantorovichPosLinearMap`,
  `PaperLib.Approximation.abs_bernsteinKantorovichPosLinearMap_sub_le_two_mul_modulus`:
  Bohman–Korovkin uniform convergence and `2 * ω(f, 1 / √(3 (n + 1)))` Shisha–Mond rate on
  `C(unitInterval, ℝ)`.
- `PaperLib.Polynomial.abs_eval_bernsteinKantorovich_sub_le_c2`,
  `PaperLib.Polynomial.abs_eval_bernsteinKantorovich_sub_le_acu_gonska`: sharp pointwise Taylor
  and uniform Acu–Gonska (`n ≥ 1`) quantitative error bounds on `C²([0, 1])`.
- `PaperLib.Approximation.tendsto_bernsteinKantorovichPosLinearMap_voronovskaya`: Voronovskaya
  second-order asymptotic expansion with first-order drift `(1 - 2x) / 2` and Jacobi diffusion
  `x (1 - x) / 2`.
- `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_centralMoment_two_zero`,
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_centralMoment_two_zero_pos`,
  `PaperLib.Approximation.tendsto_bernsteinKantorovichPosLinearMap_id_zero_drift`,
  `PaperLib.Approximation.integrableOn_indicator_Icc_half`,
  `PaperLib.Approximation.not_continuousOn_indicator_Icc_half`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich_indicator_Icc_half_midpoint`: concrete witnesses
  for nonvanishing endpoint variance, nonvanishing boundary drift `1 / 2`, and midpoint pinning
  of the discontinuous indicator `Set.indicator (Set.Icc 0 (1 / 2)) 1`.

## References

- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  `doi:10.1007/978-3-662-02888-9`.
- Z. Ditzian and V. Totik, *Moduli of Smoothness*, Springer, 1987,
  `doi:10.1007/978-1-4612-4778-4`.
- O. Shisha and B. Mond, *The degree of convergence of sequences of linear positive operators*,
  *Proc. Natl. Acad. Sci. U.S.A.* 60(4) (1968), 1196–1200, `doi:10.1073/pnas.60.4.1196`.
- C. P. May, *Saturation and Inverse Theorems for Combinations of a Class of Exponential-Type
  Operators*, *Canad. J. Math.* 28 (1976), 1224–1250, `doi:10.4153/cjm-1976-123-8`.
- A.-M. Acu, N. Manav, and D. F. Sofonea, *Approximation properties of lambda-Kantorovich
  operators*, *J. Inequal. Appl.* 2018, `doi:10.1186/s13660-018-1795-7`.
* Sorin G. Gal, *Semi-discrete Gruss-Voronovskaya-type and Gruss-type estimates for
  Bernstein-Kantorovich polynomials*, arXiv:2010.02697 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped _root_.Polynomial Topology unitInterval

namespace PaperLib.Polynomial

open _root_.Polynomial

section Moments

private noncomputable def bkLorentzPoly (n r : ℕ) : ℝ[X] :=
  ∑ ν ∈ Finset.range (n + 1),
    ((ν : ℝ[X]) - (n : ℝ[X]) * _root_.Polynomial.X) ^ r * bernsteinPolynomial ℝ n ν

private lemma bkLorentzPoly_zero (n : ℕ) : bkLorentzPoly n 0 = 1 := by
  simp [bkLorentzPoly, bernsteinPolynomial.sum]

private lemma bkLorentzPoly_one (n : ℕ) : bkLorentzPoly n 1 = 0 := by
  simp only [bkLorentzPoly, pow_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    bernsteinPolynomial.sum, mul_one]
  have h1 := bernsteinPolynomial.sum_smul ℝ n
  simp only [nsmul_eq_mul] at h1
  rw [h1, sub_self]

private lemma mul_one_sub_X_derivative_bernsteinPolynomial_real (n ν : ℕ) :
    _root_.Polynomial.X * (1 - _root_.Polynomial.X) *
        _root_.Polynomial.derivative (bernsteinPolynomial ℝ n ν) =
      ((ν : ℝ[X]) - (n : ℝ[X]) * _root_.Polynomial.X) * bernsteinPolynomial ℝ n ν := by
  by_cases hνn : ν ≤ n
  · rw [bernsteinPolynomial]
    rcases ν with _ | ν
    · rcases n with _ | n
      · simp
      · simp [derivative_pow]; ring
    · rcases Nat.eq_or_lt_of_le hνn with rfl | hlt
      · simp [derivative_pow]; ring
      · obtain ⟨m, hm⟩ : ∃ m, n - (ν + 1) = m + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
        have hnm : (n : ℝ[X]) = (ν : ℝ[X]) + 1 + (m : ℝ[X]) + 1 := by
          rw [show n = ν + 1 + (m + 1) by omega]; push_cast; ring
        rw [hm, derivative_mul, derivative_mul, derivative_natCast, zero_mul, zero_add,
          derivative_X_pow, derivative_pow, derivative_sub, derivative_one, derivative_X, hnm]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, C_add, C_1, C_eq_natCast]
        ring
  · simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hνn)]

private lemma bkLorentzPoly_succ_succ (n r : ℕ) :
    bkLorentzPoly n (r + 2) = _root_.Polynomial.X * (1 - _root_.Polynomial.X) *
      (_root_.Polynomial.derivative (bkLorentzPoly n (r + 1)) +
        ((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X]) * bkLorentzPoly n r) := by
  have hderiv : _root_.Polynomial.derivative (bkLorentzPoly n (r + 1)) =
      ∑ ν ∈ Finset.range (n + 1),
        (-(((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X])) *
            ((ν : ℝ[X]) - (n : ℝ[X]) * _root_.Polynomial.X) ^ r * bernsteinPolynomial ℝ n ν +
          ((ν : ℝ[X]) - (n : ℝ[X]) * _root_.Polynomial.X) ^ (r + 1) *
            _root_.Polynomial.derivative (bernsteinPolynomial ℝ n ν)) := by
    rw [bkLorentzPoly, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_natCast, derivative_mul,
      derivative_natCast, derivative_X]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, C_add, C_1, C_eq_natCast,
      zero_mul, zero_add, mul_one, zero_sub]
    ring
  rw [hderiv, bkLorentzPoly, bkLorentzPoly, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show (-(((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X])) *
        ((ν : ℝ[X]) - (n : ℝ[X]) * _root_.Polynomial.X) ^ r * bernsteinPolynomial ℝ n ν +
      ((ν : ℝ[X]) - (n : ℝ[X]) * _root_.Polynomial.X) ^ (r + 1) *
        _root_.Polynomial.derivative (bernsteinPolynomial ℝ n ν)) +
      ((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X]) *
        (((ν : ℝ[X]) - (n : ℝ[X]) * _root_.Polynomial.X) ^ r * bernsteinPolynomial ℝ n ν) =
      ((ν : ℝ[X]) - (n : ℝ[X]) * _root_.Polynomial.X) ^ (r + 1) *
        _root_.Polynomial.derivative (bernsteinPolynomial ℝ n ν) by ring,
    pow_succ, mul_assoc, ← mul_one_sub_X_derivative_bernsteinPolynomial_real]
  ring

private lemma bkLorentzPoly_two (n : ℕ) :
    bkLorentzPoly n 2 = (n : ℝ[X]) * _root_.Polynomial.X * (1 - _root_.Polynomial.X) := by
  rw [bkLorentzPoly_succ_succ n 0, bkLorentzPoly_one, bkLorentzPoly_zero]; simp; ring

private lemma bkLorentzPoly_three (n : ℕ) :
    bkLorentzPoly n 3 =
      (n : ℝ[X]) * _root_.Polynomial.X * (1 - _root_.Polynomial.X) *
        (1 - 2 * _root_.Polynomial.X) := by
  rw [bkLorentzPoly_succ_succ n 1, bkLorentzPoly_two, bkLorentzPoly_one]
  simp only [mul_zero, add_zero, derivative_mul, derivative_natCast, zero_mul, zero_add,
    derivative_X, derivative_sub, derivative_one]
  ring

private lemma bkLorentzPoly_four (n : ℕ) :
    bkLorentzPoly n 4 =
      3 * (n : ℝ[X]) ^ 2 * _root_.Polynomial.X ^ 2 * (1 - _root_.Polynomial.X) ^ 2 +
        (n : ℝ[X]) * _root_.Polynomial.X * (1 - _root_.Polynomial.X) *
          (1 - 6 * _root_.Polynomial.X * (1 - _root_.Polynomial.X)) := by
  rw [bkLorentzPoly_succ_succ n 2, bkLorentzPoly_three, bkLorentzPoly_two]
  simp only [derivative_mul, derivative_natCast, zero_mul, zero_add, derivative_X, derivative_sub,
    derivative_one, derivative_ofNat]
  push_cast
  ring

private lemma sum_sub_pow_mul_eval_bernsteinPolynomial (n r : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      (bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ r =
      (bkLorentzPoly n r).eval x := by
  rw [bkLorentzPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_pow, eval_sub, eval_natCast, eval_X, mul_comm]

private lemma cell_average_sub_pow (n k r : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) *
      (∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), (t - x) ^ r) =
      (((1 - x + ((k : ℝ) - (n : ℝ) * x)) ^ (r + 1) -
          (-x + ((k : ℝ) - (n : ℝ) * x)) ^ (r + 1)) / ((r : ℝ) + 1)) /
        ((n : ℝ) + 1) ^ r := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ r) x, integral_pow]
  have hb : ((k : ℝ) + 1) / ((n : ℝ) + 1) - x =
      (1 - x + ((k : ℝ) - (n : ℝ) * x)) / ((n : ℝ) + 1) := by field_simp [hn1]; ring
  have ha : (k : ℝ) / ((n : ℝ) + 1) - x =
      (-x + ((k : ℝ) - (n : ℝ) * x)) / ((n : ℝ) + 1) := by field_simp [hn1]; ring
  rw [hb, ha, div_pow, div_pow]
  field_simp [hn1]
  rw [pow_succ']
  ring

/-- Exact first central moment of `PaperLib.Polynomial.bernsteinKantorovich n` at `x : ℝ`:
`(PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ t - x)).eval x =
  (1 - 2 * x) / (2 * (n + 1))`. -/
theorem eval_bernsteinKantorovich_sub_one (n : ℕ) (x : ℝ) :
    (bernsteinKantorovich n (fun t ↦ t - x)).eval x = (1 - 2 * x) / (2 * ((n : ℝ) + 1)) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (fun t : ℝ ↦ t - x) = fun t ↦ (t - x) ^ 1 := by ext t; ring
  rw [h1, eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial]
  simp_rw [cell_average_sub_pow n _ 1 x, pow_one]
  have hrew : ∀ k : ℕ,
      (bernsteinPolynomial ℝ n k).eval x *
        ((((1 - x + ((k : ℝ) - (n : ℝ) * x)) ^ (1 + 1) -
            (-x + ((k : ℝ) - (n : ℝ) * x)) ^ (1 + 1)) / (((1 : ℕ) : ℝ) + 1)) / ((n : ℝ) + 1)) =
      (1 / ((n : ℝ) + 1)) *
        (((1 - 2 * x) / 2) * ((bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 0) +
          (bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 1) := fun k ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hrew k, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_sub_pow_mul_eval_bernsteinPolynomial,
    sum_sub_pow_mul_eval_bernsteinPolynomial, bkLorentzPoly_zero, bkLorentzPoly_one, eval_one,
    eval_zero]
  field_simp [hn1]
  ring

/-- Exact second central moment of `PaperLib.Polynomial.bernsteinKantorovich n` at `x : ℝ`:
`(PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x =
  (x * (1 - x) * (n - 1) + 1 / 3) / (n + 1) ^ 2`. -/
theorem eval_bernsteinKantorovich_sub_sq (n : ℕ) (x : ℝ) :
    (bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x =
      (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2 := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial]
  simp_rw [cell_average_sub_pow n _ 2 x]
  have hrew : ∀ k : ℕ,
      (bernsteinPolynomial ℝ n k).eval x *
        ((((1 - x + ((k : ℝ) - (n : ℝ) * x)) ^ (2 + 1) -
            (-x + ((k : ℝ) - (n : ℝ) * x)) ^ (2 + 1)) / (((2 : ℕ) : ℝ) + 1)) /
          ((n : ℝ) + 1) ^ 2) =
      (1 / ((n : ℝ) + 1) ^ 2) *
        ((1 / 3 - x * (1 - x)) *
            ((bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 0) +
          (1 - 2 * x) * ((bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 1) +
          (bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 2) := fun k ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hrew k, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sub_pow_mul_eval_bernsteinPolynomial, sum_sub_pow_mul_eval_bernsteinPolynomial,
    sum_sub_pow_mul_eval_bernsteinPolynomial, bkLorentzPoly_zero, bkLorentzPoly_one,
    bkLorentzPoly_two]
  simp only [eval_one, eval_zero, eval_mul, eval_natCast, eval_X, eval_sub]
  field_simp [hn1]
  ring

/-- Exact fourth central moment of `PaperLib.Polynomial.bernsteinKantorovich n` at `x : ℝ`. -/
theorem eval_bernsteinKantorovich_sub_pow_four (n : ℕ) (x : ℝ) :
    (bernsteinKantorovich n (fun t ↦ (t - x) ^ 4)).eval x =
      (3 * (n : ℝ) ^ 2 * (x * (1 - x)) ^ 2 +
          5 * (n : ℝ) * (x * (1 - x)) * (1 - 4 * (x * (1 - x))) +
          (x * (1 - x)) ^ 2 - x * (1 - x) + 1 / 5) /
        ((n : ℝ) + 1) ^ 4 := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial]
  simp_rw [cell_average_sub_pow n _ 4 x]
  have hrew : ∀ k : ℕ,
      (bernsteinPolynomial ℝ n k).eval x *
        ((((1 - x + ((k : ℝ) - (n : ℝ) * x)) ^ (4 + 1) -
            (-x + ((k : ℝ) - (n : ℝ) * x)) ^ (4 + 1)) / (((4 : ℕ) : ℝ) + 1)) /
          ((n : ℝ) + 1) ^ 4) =
      (1 / ((n : ℝ) + 1) ^ 4) *
        (((x * (1 - x)) ^ 2 - x * (1 - x) + 1 / 5) *
            ((bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 0) +
          (1 - 2 * x) * (1 - 2 * x * (1 - x)) *
            ((bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 1) +
          (2 - 6 * x * (1 - x)) *
            ((bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 2) +
          2 * (1 - 2 * x) *
            ((bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 3) +
          (bernsteinPolynomial ℝ n k).eval x * ((k : ℝ) - (n : ℝ) * x) ^ 4) := fun k ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hrew k, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sub_pow_mul_eval_bernsteinPolynomial, sum_sub_pow_mul_eval_bernsteinPolynomial,
    sum_sub_pow_mul_eval_bernsteinPolynomial, sum_sub_pow_mul_eval_bernsteinPolynomial,
    sum_sub_pow_mul_eval_bernsteinPolynomial, bkLorentzPoly_zero, bkLorentzPoly_one,
    bkLorentzPoly_two, bkLorentzPoly_three, bkLorentzPoly_four]
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_zero, eval_natCast, eval_ofNat,
    eval_X]
  field_simp [hn1]
  ring

/-- Exact first raw moment of `PaperLib.Polynomial.bernsteinKantorovich n`:
`(PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ t)).eval x =
  x + (1 - 2 * x) / (2 * (n + 1))`. -/
@[grind =]
theorem eval_bernsteinKantorovich_id (n : ℕ) (x : ℝ) :
    (bernsteinKantorovich n (fun t ↦ t)).eval x = x + (1 - 2 * x) / (2 * ((n : ℝ) + 1)) := by
  have hfun : (fun t : ℝ ↦ t) = (fun t ↦ t - x) + fun _ ↦ x := by ext t; simp
  have hint_sub : IntegrableOn (fun t : ℝ ↦ t - x) (Set.Icc (0 : ℝ) 1) :=
    (continuous_id.sub continuous_const).integrableOn_Icc
  have hint_const : IntegrableOn (fun _ : ℝ ↦ x) (Set.Icc (0 : ℝ) 1) :=
    continuous_const.integrableOn_Icc
  rw [hfun, bernsteinKantorovich_add hint_sub hint_const, eval_add,
    eval_bernsteinKantorovich_sub_one, bernsteinKantorovich_const, eval_C, add_comm]

/-- Exact second raw moment of `PaperLib.Polynomial.bernsteinKantorovich n`:
`(PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ t ^ 2)).eval x =
  (n * (n - 1) * x ^ 2 + 2 * n * x + 1 / 3) / (n + 1) ^ 2`. -/
@[grind =]
theorem eval_bernsteinKantorovich_sq (n : ℕ) (x : ℝ) :
    (bernsteinKantorovich n (fun t ↦ t ^ 2)).eval x =
      ((n : ℝ) * ((n : ℝ) - 1) * x ^ 2 + 2 * (n : ℝ) * x + 1 / 3) / ((n : ℝ) + 1) ^ 2 := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfun : (fun t : ℝ ↦ t ^ 2) =
      ((fun t ↦ (t - x) ^ 2) + fun t ↦ (2 * x) * (t - x)) + fun _ ↦ x ^ 2 := by
    ext t; simp; ring
  have hint2 : IntegrableOn (fun t : ℝ ↦ (t - x) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_id.sub continuous_const).pow 2).integrableOn_Icc
  have hint1 : IntegrableOn (fun t : ℝ ↦ (2 * x) * (t - x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).integrableOn_Icc
  have hint0 : IntegrableOn (fun _ : ℝ ↦ x ^ 2) (Set.Icc (0 : ℝ) 1) :=
    continuous_const.integrableOn_Icc
  rw [hfun, bernsteinKantorovich_add (hint2.add hint1) hint0, bernsteinKantorovich_add hint2 hint1,
    bernsteinKantorovich_const_mul, bernsteinKantorovich_const, eval_add, eval_add, eval_mul,
    eval_C, eval_C, eval_bernsteinKantorovich_sub_sq, eval_bernsteinKantorovich_sub_one]
  field_simp [hn1]
  ring

/-- Strict variance lower bound on `[0, 1]`:
`1 / (12 * (n + 1) ^ 2) ≤
  (PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x`. -/
theorem one_div_twelve_le_eval_bernsteinKantorovich_sub_sq {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 / (12 * ((n : ℝ) + 1) ^ 2) ≤ (bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x := by
  rw [eval_bernsteinKantorovich_sub_sq]
  have hn_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have hx_quarter : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
  have hx_nonneg : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) hn_pos]
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_sub, zero_add]
    nlinarith
  · have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [mul_nonneg hx_nonneg hm]

/-- Uniform variance upper bound on `[0, 1]`:
`(PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x ≤
  1 / (3 * (n + 1))`. -/
theorem eval_bernsteinKantorovich_sub_sq_le_one_div_three {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x ≤ 1 / (3 * ((n : ℝ) + 1)) := by
  rw [eval_bernsteinKantorovich_sub_sq]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx_quarter : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
  have hx_nonneg : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  rw [div_le_div_iff₀ (sq_pos_of_pos hn1) (mul_pos (by norm_num) hn1)]
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_sub, zero_add]
    nlinarith
  · have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul : x * (1 - x) * (((m + 1 : ℕ) : ℝ) - 1) ≤ (1 / 4) * (((m + 1 : ℕ) : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hx_quarter hm
    push_cast at hmul ⊢
    nlinarith [sq_nonneg (m : ℝ)]

/-- Sharp-order fourth-moment comparison on `[0, 1]`:
`(n + 1) * (PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ (t - x) ^ 4)).eval x ≤
  24 * (PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x`. -/
theorem mul_eval_bernsteinKantorovich_sub_pow_four_le {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((n : ℝ) + 1) * (bernsteinKantorovich n (fun t ↦ (t - x) ^ 4)).eval x ≤
      24 * (bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x := by
  rw [eval_bernsteinKantorovich_sub_pow_four, eval_bernsteinKantorovich_sub_sq]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let y : ℝ := x * (1 - x)
  have hy0 : 0 ≤ y := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hy1 : y ≤ 1 / 4 := by dsimp [y]; nlinarith [sq_nonneg (2 * x - 1)]
  have hpoly :
      3 * (n : ℝ) ^ 2 * y ^ 2 + 5 * (n : ℝ) * y * (1 - 4 * y) + y ^ 2 - y + 1 / 5 ≤
        24 * ((n : ℝ) + 1) * (y * ((n : ℝ) - 1) + 1 / 3) := by
    have hdiff :
        24 * ((n : ℝ) + 1) * (y * ((n : ℝ) - 1) + 1 / 3) -
          (3 * (n : ℝ) ^ 2 * y ^ 2 + 5 * (n : ℝ) * y * (1 - 4 * y) + y ^ 2 - y + 1 / 5) =
        (n : ℝ) ^ 2 * y * (24 - 3 * y) + (n : ℝ) * (8 - 5 * y + 20 * y ^ 2) +
          (39 / 5 - 23 * y - y ^ 2) := by ring
    have hnn1 : 0 ≤ (n : ℝ) ^ 2 * y * (24 - 3 * y) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hy0) (by linarith)
    have hnn2 : 0 ≤ (n : ℝ) * (8 - 5 * y + 20 * y ^ 2) :=
      mul_nonneg (Nat.cast_nonneg n) (by nlinarith [sq_nonneg y])
    have hnn3 : 0 ≤ 39 / 5 - 23 * y - y ^ 2 := by nlinarith
    linarith only [hdiff, hnn1, hnn2, hnn3]
  calc
    ((n : ℝ) + 1) *
        ((3 * (n : ℝ) ^ 2 * y ^ 2 + 5 * (n : ℝ) * y * (1 - 4 * y) + y ^ 2 - y + 1 / 5) /
          ((n : ℝ) + 1) ^ 4)
      = (3 * (n : ℝ) ^ 2 * y ^ 2 + 5 * (n : ℝ) * y * (1 - 4 * y) + y ^ 2 - y + 1 / 5) /
          ((n : ℝ) + 1) ^ 3 := by field_simp [hn1.ne']
    _ ≤ (24 * ((n : ℝ) + 1) * (y * ((n : ℝ) - 1) + 1 / 3)) / ((n : ℝ) + 1) ^ 3 :=
          div_le_div_of_nonneg_right hpoly (by positivity)
    _ = 24 * ((y * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2) := by field_simp [hn1.ne']

end Moments

section C2Bounds

private lemma abs_taylor_remainder_two_Icc {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) {x t : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |f t - f x - derivWithin f (Set.Icc (0 : ℝ) 1) x * (t - x)| ≤
      1 / 2 *
        sSup ((fun s ↦ |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) s|) '' Set.Icc (0 : ℝ) 1) *
        (t - x) ^ 2 := by
  let M₂ : ℝ :=
    sSup ((fun s ↦ |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) s|) '' Set.Icc (0 : ℝ) 1)
  by_cases htx : x = t
  · subst htx; simp
  · have huIcc_sub : Set.uIcc x t ⊆ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hx ht
    have huniq_Icc : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have huniq_u : UniqueDiffOn ℝ (Set.uIcc x t) := uniqueDiffOn_uIcc htx
    have hrem := taylor_integral_remainder (n := 1) (hf.mono huIcc_sub)
    have htaylor1 : taylorWithinEval f 1 (Set.uIcc x t) x t =
        f x + derivWithin f (Set.Icc (0 : ℝ) 1) x * (t - x) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one]
      have hd : derivWithin f (Set.uIcc x t) x = derivWithin f (Set.Icc (0 : ℝ) 1) x :=
        derivWithin_subset huIcc_sub (huniq_u x Set.left_mem_uIcc)
          ((hf.differentiableOn (by norm_num)) x hx)
      rw [hd]
      simp [smul_eq_mul]
      ring
    have hdiff_eq :
        f t - f x - derivWithin f (Set.Icc (0 : ℝ) 1) x * (t - x) =
          ∫ s in x..t, (t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s := by
      rw [sub_sub, ← htaylor1, hrem]
      simp [Nat.factorial, smul_eq_mul]
    have hcont2 : ContinuousOn (fun s ↦ |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) s|)
        (Set.Icc (0 : ℝ) 1) :=
      (hf.continuousOn_iteratedDerivWithin le_rfl huniq_Icc).abs
    have hbdd2 : BddAbove
        ((fun s ↦ |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) s|) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn hcont2).bddAbove
    have hiter_eq : ∀ s ∈ Set.uIcc x t,
        iteratedDerivWithin 2 f (Set.uIcc x t) s = iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) s :=
      fun s hs ↦ by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_subset huIcc_sub huniq_u huniq_Icc hf hs]
    rw [hdiff_eq]
    rcases lt_or_gt_of_ne htx with hlt | hgt
    · have hu_eq : Set.uIcc x t = Set.Icc x t := Set.uIcc_of_le hlt.le
      have hcont_sub :
          ContinuousOn (fun s ↦ |(t - s) * iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) s|)
            (Set.Icc x t) :=
        (((continuous_const (y := t)).sub continuous_id).continuousOn.mul
          ((hf.continuousOn_iteratedDerivWithin le_rfl huniq_Icc).mono (hu_eq ▸ huIcc_sub))).abs
      have hint1 : IntervalIntegrable
          (fun s ↦ |(t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s|) volume x t := by
        refine (hcont_sub.congr fun s hs ↦ ?_).intervalIntegrable_of_Icc hlt.le
        have hsu : s ∈ Set.uIcc x t := hu_eq ▸ hs
        simp [hiter_eq s hsu]
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ M₂ * (t - s)) volume x t :=
        (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable x t
      calc
        |∫ s in x..t, (t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s|
          ≤ ∫ s in x..t, |(t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s| :=
            intervalIntegral.abs_integral_le_integral_abs hlt.le
        _ ≤ ∫ s in x..t, M₂ * (t - s) := by
            refine intervalIntegral.integral_mono_on hlt.le hint1 hint2 fun s hs ↦ ?_
            have hsu : s ∈ Set.uIcc x t := hu_eq ▸ hs
            rw [hiter_eq s hsu, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), mul_comm]
            exact mul_le_mul_of_nonneg_right
              (le_csSup hbdd2 ⟨s, huIcc_sub hsu, rfl⟩) (sub_nonneg.mpr hs.2)
        _ = 1 / 2 * M₂ * (t - x) ^ 2 := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) t, integral_id]
            ring
    · have hu_eq : Set.uIcc x t = Set.Icc t x := by rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le]
      have hswap :
          (∫ s in x..t, (t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s) =
            -(∫ s in t..x, (t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s) :=
        intervalIntegral.integral_symm t x
      have hcont_sub :
          ContinuousOn (fun s ↦ |(t - s) * iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) s|)
            (Set.Icc t x) :=
        (((continuous_const (y := t)).sub continuous_id).continuousOn.mul
          ((hf.continuousOn_iteratedDerivWithin le_rfl huniq_Icc).mono (hu_eq ▸ huIcc_sub))).abs
      have hint1 : IntervalIntegrable
          (fun s ↦ |(t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s|) volume t x := by
        refine (hcont_sub.congr fun s hs ↦ ?_).intervalIntegrable_of_Icc hgt.le
        have hsu : s ∈ Set.uIcc x t := hu_eq ▸ hs
        simp [hiter_eq s hsu]
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ M₂ * (s - t)) volume t x :=
        (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t x
      calc
        |∫ s in x..t, (t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s|
          = |∫ s in t..x, (t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s| := by
            rw [hswap, abs_neg]
        _ ≤ ∫ s in t..x, |(t - s) * iteratedDerivWithin 2 f (Set.uIcc x t) s| :=
            intervalIntegral.abs_integral_le_integral_abs hgt.le
        _ ≤ ∫ s in t..x, M₂ * (s - t) := by
            refine intervalIntegral.integral_mono_on hgt.le hint1 hint2 fun s hs ↦ ?_
            have hsu : s ∈ Set.uIcc x t := hu_eq ▸ hs
            rw [hiter_eq s hsu, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1),
              mul_comm]
            exact mul_le_mul_of_nonneg_right
              (le_csSup hbdd2 ⟨s, huIcc_sub hsu, rfl⟩) (sub_nonneg.mpr hs.1)
        _ = 1 / 2 * M₂ * (t - x) ^ 2 := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) t, integral_id]
            ring

/-- Sharp pointwise quantitative `C²([0, 1])` error bound for
`PaperLib.Polynomial.bernsteinKantorovich n` for all `n : ℕ` and `x ∈ Set.Icc (0 : ℝ) 1`. -/
theorem abs_eval_bernsteinKantorovich_sub_le_c2 {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinKantorovich n f).eval x - f x| ≤
      |1 - 2 * x| / (2 * ((n : ℝ) + 1)) *
          sSup ((fun t ↦ |derivWithin f (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1) +
        1 / 2 * ((x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2) *
          sSup ((fun t ↦ |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) t|) ''
            Set.Icc (0 : ℝ) 1) := by
  let S₁ : Set ℝ := (fun t ↦ |derivWithin f (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1
  let S₂ : Set ℝ :=
    (fun t ↦ |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1
  let d₁ : ℝ := derivWithin f (Set.Icc (0 : ℝ) 1) x
  let R : ℝ → ℝ := fun t ↦ f t - f x - d₁ * (t - x)
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcont1 : ContinuousOn (fun t ↦ |derivWithin f (Set.Icc (0 : ℝ) 1) t|) (Set.Icc (0 : ℝ) 1) :=
    by
      simpa only [iteratedDerivWithin_one] using
        (hf.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huniq).abs
  have hd₁_le : |d₁| ≤ sSup S₁ :=
    le_csSup (isCompact_Icc.image_of_continuousOn hcont1).bddAbove ⟨x, hx, rfl⟩
  have hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1) := hf.continuousOn.integrableOn_Icc
  have hc_int : IntegrableOn (fun _ : ℝ ↦ f x) (Set.Icc (0 : ℝ) 1) :=
    continuous_const.integrableOn_Icc
  have hl_int : IntegrableOn (fun t : ℝ ↦ d₁ * (t - x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).integrableOn_Icc
  have hR_int : IntegrableOn R (Set.Icc (0 : ℝ) 1) := (hf_int.sub hc_int).sub hl_int
  have hR_abs_int : IntegrableOn (fun t ↦ |R t|) (Set.Icc (0 : ℝ) 1) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hR_int.norm
  have hq_int : IntegrableOn (fun t : ℝ ↦ 1 / 2 * sSup S₂ * (t - x) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).integrableOn_Icc
  have hdecomp : f = ((fun _ ↦ f x) + fun t ↦ d₁ * (t - x)) + R := by ext t; simp [R]
  have heval :
      (bernsteinKantorovich n f).eval x - f x =
        d₁ * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) + (bernsteinKantorovich n R).eval x := by
    nth_rw 1 [hdecomp]
    rw [bernsteinKantorovich_add (hc_int.add hl_int) hR_int,
      bernsteinKantorovich_add hc_int hl_int, bernsteinKantorovich_const,
      bernsteinKantorovich_const_mul, eval_add, eval_add, eval_C, eval_mul, eval_C,
      eval_bernsteinKantorovich_sub_one]
    ring
  have hR_le : |(bernsteinKantorovich n R).eval x| ≤
      1 / 2 * ((x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2) * sSup S₂ := by
    calc
      |(bernsteinKantorovich n R).eval x|
        ≤ (bernsteinKantorovich n (fun t ↦ |R t|)).eval x :=
          abs_eval_bernsteinKantorovich_le hR_int hx
      _ ≤ (bernsteinKantorovich n (fun t ↦ 1 / 2 * sSup S₂ * (t - x) ^ 2)).eval x :=
          eval_bernsteinKantorovich_mono hR_abs_int hq_int
            (fun t ht ↦ abs_taylor_remainder_two_Icc hf hx ht) hx
      _ = 1 / 2 * ((x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2) * sSup S₂ := by
          rw [bernsteinKantorovich_const_mul, eval_mul, eval_C, eval_bernsteinKantorovich_sub_sq]
          ring
  have hfirst_le : |d₁ * ((1 - 2 * x) / (2 * ((n : ℝ) + 1)))| ≤
      |1 - 2 * x| / (2 * ((n : ℝ) + 1)) * sSup S₁ := by
    have hn_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    rw [abs_mul, abs_div, abs_of_pos hn_pos, mul_comm]
    exact mul_le_mul_of_nonneg_left hd₁_le (div_nonneg (abs_nonneg _) hn_pos.le)
  rw [heval]
  exact (abs_add_le _ _).trans (add_le_add hfirst_le hR_le)

/-- Uniform Acu–Gonska quantitative `C²([0, 1])` error bound for
`PaperLib.Polynomial.bernsteinKantorovich n` when `1 ≤ n` and `x ∈ Set.Icc (0 : ℝ) 1`. -/
theorem abs_eval_bernsteinKantorovich_sub_le_acu_gonska {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinKantorovich n f).eval x - f x| ≤
      1 / (2 * (n : ℝ)) *
          sSup ((fun t ↦ |derivWithin f (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1) +
        8 / (9 * (n : ℝ)) *
          sSup ((fun t ↦ |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) t|) ''
            Set.Icc (0 : ℝ) 1) := by
  let M₁ : ℝ := sSup ((fun t ↦ |derivWithin f (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1)
  let M₂ : ℝ :=
    sSup ((fun t ↦ |iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1)
  have hM₁ : 0 ≤ M₁ := Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _
  have hM₂ : 0 ≤ M₂ := Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hc1 : |1 - 2 * x| / (2 * ((n : ℝ) + 1)) ≤ 1 / (2 * (n : ℝ)) := by
    have habs : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hc2 : 1 / 2 * ((x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2) ≤
      8 / (9 * (n : ℝ)) := by
    have hvar := eval_bernsteinKantorovich_sub_sq_le_one_div_three (n := n) hx
    rw [eval_bernsteinKantorovich_sub_sq] at hvar
    have hhalf : 1 / 2 * ((x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2) ≤
        1 / (6 * ((n : ℝ) + 1)) := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      calc
        1 / 2 * ((x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2)
          ≤ 1 / 2 * (1 / (3 * ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left hvar (by norm_num)
        _ = 1 / (6 * ((n : ℝ) + 1)) := by field_simp [hn1]; ring
    refine hhalf.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact (abs_eval_bernsteinKantorovich_sub_le_c2 hf n hx).trans
    (add_le_add (mul_le_mul_of_nonneg_right hc1 hM₁) (mul_le_mul_of_nonneg_right hc2 hM₂))

end C2Bounds

/-- Midpoint pinning of the discontinuous indicator `Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) 1`
under `PaperLib.Polynomial.bernsteinKantorovich n` for every `n : ℕ`. -/
theorem eval_bernsteinKantorovich_indicator_Icc_half_midpoint (n : ℕ) :
    (bernsteinKantorovich n (Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) 1)).eval (1 / 2) = 1 / 2 := by
  let g : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) 1
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) :=
    (integrableOn_const isCompact_Icc.measure_ne_top).indicator measurableSet_Icc
  have hg_refl_int : IntegrableOn (fun t ↦ g (1 - t)) (Set.Icc (0 : ℝ) 1) := by
    have hfun : (fun t : ℝ ↦ g (1 - t)) = Set.indicator (Set.Icc (1 / 2 : ℝ) 1) 1 := by
      ext t; dsimp [g]; by_cases ht : t ∈ Set.Icc (1 / 2 : ℝ) 1
      · have h1t : 1 - t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [Set.indicator_of_mem h1t, Set.indicator_of_mem ht]; rfl
      · have h1t : 1 - t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦
          ht ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Set.indicator_of_notMem h1t, Set.indicator_of_notMem ht]
    rw [hfun]
    exact (integrableOn_const isCompact_Icc.measure_ne_top).indicator measurableSet_Icc
  have hrefl : (bernsteinKantorovich n (fun t ↦ g (1 - t))).eval (1 / 2) =
      (bernsteinKantorovich n g).eval (1 / 2) := by
    rw [eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial,
      eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial]
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hb : (bernsteinPolynomial ℝ n (n - k)).eval (1 / 2 : ℝ) =
        (bernsteinPolynomial ℝ n k).eval (1 / 2 : ℝ) := by
      have hflip :=
        congrArg (_root_.Polynomial.eval (1 / 2 : ℝ)) (bernsteinPolynomial.flip ℝ n k hkn)
      simp only [eval_comp, eval_sub, eval_one, eval_X] at hflip
      norm_num at hflip
      exact hflip.symm
    have hint_eq :
        (∫ t in ((n - k : ℕ) : ℝ) / ((n : ℝ) + 1)..(((n - k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1),
          g (1 - t)) =
        ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), g t := by
      rw [intervalIntegral.integral_comp_sub_left g 1]
      have h1 : (1 : ℝ) - (((n - k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) =
          (k : ℝ) / ((n : ℝ) + 1) := by
        rw [Nat.cast_sub hkn]; field_simp [hn1]; ring
      have h2 : (1 : ℝ) - ((n - k : ℕ) : ℝ) / ((n : ℝ) + 1) =
          ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
        rw [Nat.cast_sub hkn]; field_simp [hn1]; ring
      rw [h1, h2]
    rw [hb, hint_eq]
  have hsum_ae : ∀ᵐ t : ℝ ∂volume, t ≠ (1 / 2 : ℝ) := volume.ae_ne (1 / 2 : ℝ)
  have hsum_eq :
      bernsteinKantorovich n (g + fun t ↦ g (1 - t)) = bernsteinKantorovich n 1 := by
    rw [bernsteinKantorovich_def, bernsteinKantorovich_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hint_ae :
        (∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1),
          (g + fun t ↦ g (1 - t)) t) =
        ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), (1 : ℝ → ℝ) t := by
      refine intervalIntegral.integral_congr_ae (hsum_ae.mono fun t ht ht_mem ↦ ?_)
      rw [Set.uIoc_of_le (div_le_div_of_nonneg_right (by linarith) hn1_pos.le)] at ht_mem
      have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg k) hn1_pos.le).trans ht_mem.1.le
      have ht1 : t ≤ 1 :=
        ht_mem.2.trans ((div_le_one hn1_pos).mpr (by exact_mod_cast Nat.succ_le_succ hkn))
      change Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (1 : ℝ → ℝ) t +
        Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (1 : ℝ → ℝ) (1 - t) = 1
      rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
      · have h1 : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht0, hlt.le⟩
        have h2 : 1 - t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; simp
      · exact False.elim (ht rfl)
      · have h1 : t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
        have h2 : 1 - t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; simp
    rw [hint_ae]
  have heval_sum := congrArg (_root_.Polynomial.eval (1 / 2 : ℝ)) hsum_eq
  rw [bernsteinKantorovich_add hg_int hg_refl_int, bernsteinKantorovich_one, eval_add, eval_one,
    hrefl] at heval_sum
  dsimp [g] at heval_sum
  linarith

end PaperLib.Polynomial

namespace PaperLib.Approximation

/-- Zeroth central moment
`(PaperLib.Approximation.bernsteinKantorovichPosLinearMap n).centralMoment 0 x = 1`. -/
@[grind =]
theorem bernsteinKantorovichPosLinearMap_centralMoment_zero (n : ℕ) (x : unitInterval) :
    (bernsteinKantorovichPosLinearMap n).centralMoment 0 x = 1 := by
  simp

private lemma bernsteinKantorovichPosLinearMap_centralMoment_eq_eval (n r : ℕ) (x : unitInterval) :
    (bernsteinKantorovichPosLinearMap n).centralMoment r x =
      (PaperLib.Polynomial.bernsteinKantorovich n (fun t ↦ (t - (x : ℝ)) ^ r)).eval (x : ℝ) := by
  rw [PositiveLinearMap.centralMoment_def]
  have hfun :
      ((ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)) ^ r) =
        ⟨unitInterval.domRestrict (fun t : ℝ ↦ (t - (x : ℝ)) ^ r),
          (((continuous_id.sub continuous_const).pow r).continuousOn).domRestrict⟩ := by
    ext t; simp
  rw [hfun]
  exact bernsteinKantorovichPosLinearMap_restrict n
    (((continuous_id.sub continuous_const).pow r).continuousOn) x

/-- Exact first central moment of `PaperLib.Approximation.bernsteinKantorovichPosLinearMap n` on
`unitInterval`. -/
@[simp, grind =]
theorem bernsteinKantorovichPosLinearMap_centralMoment_one (n : ℕ) (x : unitInterval) :
    (bernsteinKantorovichPosLinearMap n).centralMoment 1 x =
      (1 - 2 * (x : ℝ)) / (2 * ((n : ℝ) + 1)) := by
  rw [bernsteinKantorovichPosLinearMap_centralMoment_eq_eval]
  simpa only [pow_one] using PaperLib.Polynomial.eval_bernsteinKantorovich_sub_one n (x : ℝ)

/-- Exact second central moment of `PaperLib.Approximation.bernsteinKantorovichPosLinearMap n` on
`unitInterval`. -/
@[simp, grind =]
theorem bernsteinKantorovichPosLinearMap_centralMoment_two (n : ℕ) (x : unitInterval) :
    (bernsteinKantorovichPosLinearMap n).centralMoment 2 x =
      ((x : ℝ) * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2 := by
  rw [bernsteinKantorovichPosLinearMap_centralMoment_eq_eval,
    PaperLib.Polynomial.eval_bernsteinKantorovich_sub_sq]

/-- Exact fourth central moment of `PaperLib.Approximation.bernsteinKantorovichPosLinearMap n` on
`unitInterval`. -/
theorem bernsteinKantorovichPosLinearMap_centralMoment_four (n : ℕ) (x : unitInterval) :
    (bernsteinKantorovichPosLinearMap n).centralMoment 4 x =
      (3 * (n : ℝ) ^ 2 * ((x : ℝ) * (1 - x)) ^ 2 +
          5 * (n : ℝ) * ((x : ℝ) * (1 - x)) * (1 - 4 * ((x : ℝ) * (1 - x))) +
          ((x : ℝ) * (1 - x)) ^ 2 - (x : ℝ) * (1 - x) + 1 / 5) /
        ((n : ℝ) + 1) ^ 4 := by
  rw [bernsteinKantorovichPosLinearMap_centralMoment_eq_eval,
    PaperLib.Polynomial.eval_bernsteinKantorovich_sub_pow_four]

/-- Quantitative Shisha–Mond modulus-of-continuity bound for
`PaperLib.Approximation.bernsteinKantorovichPosLinearMap n`:
`|PaperLib.Approximation.bernsteinKantorovichPosLinearMap n f x - f x| ≤
  2 * ω(f, 1 / (√3 * √(n + 1)))`. -/
theorem abs_bernsteinKantorovichPosLinearMap_sub_le_two_mul_modulus (n : ℕ)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    |bernsteinKantorovichPosLinearMap n f x - f x| ≤
      2 * Metric.modulusOfContinuity f (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1))) := by
  let δ : ℝ := 1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_sq : δ ^ 2 = 1 / (3 * ((n : ℝ) + 1)) := by
    dsimp [δ]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn1.le]
  have hsm := (bernsteinKantorovichPosLinearMap n).abs_apply_sub_le_shishaMond_sq f x hδ_pos
  rw [bernsteinKantorovichPosLinearMap_one, one_apply, sub_self, abs_zero, mul_zero,
    zero_add, bernsteinKantorovichPosLinearMap_centralMoment_two, hδ_sq] at hsm
  have hvar : ((x : ℝ) * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2 ≤
      1 / (3 * ((n : ℝ) + 1)) := by
    simpa only [PaperLib.Polynomial.eval_bernsteinKantorovich_sub_sq] using
      PaperLib.Polynomial.eval_bernsteinKantorovich_sub_sq_le_one_div_three (n := n) x.property
  have hdiv : (((x : ℝ) * (1 - x) * ((n : ℝ) - 1) + 1 / 3) / ((n : ℝ) + 1) ^ 2) /
      (1 / (3 * ((n : ℝ) + 1))) ≤ 1 :=
    (div_le_one (by positivity)).mpr hvar
  exact hsm.trans (mul_le_mul_of_nonneg_right (by linarith) (Metric.modulusOfContinuity_nonneg f δ))

/-- Bohman–Korovkin uniform convergence of
`PaperLib.Approximation.bernsteinKantorovichPosLinearMap n f` to `f` in `C(unitInterval, ℝ)`. -/
theorem tendsto_bernsteinKantorovichPosLinearMap (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ bernsteinKantorovichPosLinearMap n f) atTop (𝓝 f) := by
  have hinv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine (PositiveLinearMap.forall_tendsto_iff_korovkin_Icc
    bernsteinKantorovichPosLinearMap).mpr ⟨?_, ?_, ?_⟩ f
  · simp
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine (by simpa using hinv1.const_mul (1 / 2 : ℝ) :
        Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)).congr fun n ↦ ?_
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn1]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hinv
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hcid : ContinuousOn (fun t : ℝ ↦ t) (Set.Icc (0 : ℝ) 1) := continuousOn_id
    have hτ : τ = ⟨unitInterval.domRestrict (fun t : ℝ ↦ t), hcid.domRestrict⟩ := by
      ext t; simp [τ]
    rw [sub_apply, Real.norm_eq_abs]
    have hx_eval : bernsteinKantorovichPosLinearMap n τ x =
        (x : ℝ) + (1 - 2 * (x : ℝ)) / (2 * ((n : ℝ) + 1)) := by
      rw [hτ, bernsteinKantorovichPosLinearMap_restrict n hcid x,
        PaperLib.Polynomial.eval_bernsteinKantorovich_id]
    rw [hx_eval, show τ x = (x : ℝ) from rfl, add_sub_cancel_left, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
    exact div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by linarith [x.property.2], by linarith [x.property.1]⟩) (by positivity)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
    have hinv : Tendsto (fun n : ℕ ↦ 4 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      refine (by simpa using hinv1.const_mul (4 : ℝ) :
        Tendsto (fun n : ℕ ↦ (4 : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)).congr fun n ↦ ?_
      ring
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hinv
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hτ2 : τ ^ 2 = ⟨unitInterval.domRestrict (fun t : ℝ ↦ t ^ 2),
        (continuous_pow 2).continuousOn.domRestrict⟩ := by ext t; simp [τ]
    rw [sub_apply, Real.norm_eq_abs]
    have hx_eval : bernsteinKantorovichPosLinearMap n (τ ^ 2) x =
        (((n : ℝ) * ((n : ℝ) - 1) * (x : ℝ) ^ 2 + 2 * (n : ℝ) * (x : ℝ) + 1 / 3) /
          ((n : ℝ) + 1) ^ 2) := by
      rw [hτ2, bernsteinKantorovichPosLinearMap_restrict n (continuous_pow 2).continuousOn x,
        PaperLib.Polynomial.eval_bernsteinKantorovich_sq]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hx_eval, show (τ ^ 2) x = (x : ℝ) ^ 2 by simp [τ],
      show (((n : ℝ) * ((n : ℝ) - 1) * (x : ℝ) ^ 2 + 2 * (n : ℝ) * (x : ℝ) + 1 / 3) /
          ((n : ℝ) + 1) ^ 2) - (x : ℝ) ^ 2 =
        ((-3 * (n : ℝ) - 1) * (x : ℝ) ^ 2 + 2 * (n : ℝ) * (x : ℝ) + 1 / 3) /
          ((n : ℝ) + 1) ^ 2 by field_simp [hn1.ne']; ring,
      abs_div, abs_of_pos (sq_pos_of_pos hn1), div_le_div_iff₀ (sq_pos_of_pos hn1) hn1]
    have hx0 : 0 ≤ (x : ℝ) := x.property.1
    have hx1 : (x : ℝ) ≤ 1 := x.property.2
    have hx2_le : (x : ℝ) ^ 2 ≤ 1 := by nlinarith
    have habs_num :
        |(-3 * (n : ℝ) - 1) * (x : ℝ) ^ 2 + 2 * (n : ℝ) * (x : ℝ) + 1 / 3| ≤
          3 * (n : ℝ) + 4 / 3 := by
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (x : ℝ)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Voronovskaya's second-order asymptotic theorem for
`PaperLib.Approximation.bernsteinKantorovichPosLinearMap` on `C(unitInterval, ℝ)`. -/
theorem tendsto_bernsteinKantorovichPosLinearMap_voronovskaya {x : unitInterval} {d₁ d₂ : ℝ}
    (f : C(unitInterval, ℝ))
    (hf : Tendsto (fun t : unitInterval ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bernsteinKantorovichPosLinearMap n f x - f x)) atTop
      (𝓝 ((1 - 2 * (x : ℝ)) / 2 * d₁ + (x : ℝ) * (1 - x) / 2 * d₂)) := by
  let α : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by dsimp [α]; positivity
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hc₀ : Tendsto (fun n ↦ α n * (bernsteinKantorovichPosLinearMap n 1 x - 1)) atTop (𝓝 0) := by
    simp
  have hc₁ : Tendsto (fun n ↦ α n * (bernsteinKantorovichPosLinearMap n).centralMoment 1 x) atTop
      (𝓝 ((1 - 2 * (x : ℝ)) / 2)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp [α]
    rw [bernsteinKantorovichPosLinearMap_centralMoment_one]
    field_simp [hn1]
  have hc₂ : Tendsto (fun n ↦ α n * (bernsteinKantorovichPosLinearMap n).centralMoment 2 x) atTop
      (𝓝 ((x : ℝ) * (1 - x))) := by
    let y : ℝ := (x : ℝ) * (1 - x)
    have hlim : Tendsto (fun n : ℕ ↦ y + (1 / 3 - 2 * y) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul (1 / 3 - 2 * y))
    refine hlim.congr fun n ↦ ?_
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp [α, y]
    rw [bernsteinKantorovichPosLinearMap_centralMoment_two]
    field_simp [hn1]
    ring
  have hc₄ : Tendsto (fun n ↦ α n * (bernsteinKantorovichPosLinearMap n).centralMoment 4 x) atTop
      (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ 8 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul 8
    refine squeeze_zero (fun n ↦ mul_nonneg (hα_pos n).le
      ((bernsteinKantorovichPosLinearMap n).centralMoment_four_nonneg x)) (fun n ↦ ?_) hupper
    dsimp [α]
    rw [bernsteinKantorovichPosLinearMap_centralMoment_eq_eval]
    refine (PaperLib.Polynomial.mul_eval_bernsteinKantorovich_sub_pow_four_le x.property).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (PaperLib.Polynomial.eval_bernsteinKantorovich_sub_sq_le_one_div_three (n := n) x.property)
      (by norm_num)).trans_eq ?_
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
    ring
  have hvor := PositiveLinearMap.tendsto_voronovskaya bernsteinKantorovichPosLinearMap hα_pos
    hc₀ hc₁ hc₂ hc₄ f hf
  rw [show 0 * f x + (1 - 2 * (x : ℝ)) / 2 * d₁ + (x : ℝ) * (1 - x) / 2 * d₂ =
      (1 - 2 * (x : ℝ)) / 2 * d₁ + (x : ℝ) * (1 - x) / 2 * d₂ by ring] at hvor
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / α n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    refine h1.congr fun n ↦ ?_
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp [α]
    field_simp [hn1]
    ring
  have hprod := hratio.mul hvor
  rw [one_mul] at hprod
  refine hprod.congr fun n ↦ ?_
  have hn1 : α n ≠ 0 := (hα_pos n).ne'
  field_simp [hn1]

/-- Nonvanishing endpoint variance witness: at `x = 0`,
`(PaperLib.Approximation.bernsteinKantorovichPosLinearMap n).centralMoment 2 0 =
  1 / (3 * (n + 1) ^ 2)` (in contrast to classical Bernstein operators whose second central moment
vanishes at `0` and `1`). -/
theorem bernsteinKantorovichPosLinearMap_centralMoment_two_zero (n : ℕ) :
    (bernsteinKantorovichPosLinearMap n).centralMoment 2 0 = 1 / (3 * ((n : ℝ) + 1) ^ 2) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [bernsteinKantorovichPosLinearMap_centralMoment_two]
  simp only [Set.Icc.coe_zero, zero_mul]
  field_simp [hn1]
  ring

/-- Strict positivity of the endpoint variance
`(PaperLib.Approximation.bernsteinKantorovichPosLinearMap n).centralMoment 2 0 > 0` for every
`n : ℕ`. -/
theorem bernsteinKantorovichPosLinearMap_centralMoment_two_zero_pos (n : ℕ) :
    0 < (bernsteinKantorovichPosLinearMap n).centralMoment 2 0 := by
  rw [bernsteinKantorovichPosLinearMap_centralMoment_two_zero]
  positivity

/-- Nonvanishing boundary drift witness: for `e_1 = ContinuousMap.restrict unitInterval (.id ℝ)`,
`n * (PaperLib.Approximation.bernsteinKantorovichPosLinearMap n e_1 0 - 0) → 1 / 2` as
`n → ∞`. -/
theorem tendsto_bernsteinKantorovichPosLinearMap_id_zero_drift :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (bernsteinKantorovichPosLinearMap n (ContinuousMap.restrict unitInterval (.id ℝ)) 0
        - 0))
      atTop (𝓝 (1 / 2)) := by
  let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  have hvor := tendsto_bernsteinKantorovichPosLinearMap_voronovskaya (x := 0) (d₁ := 1) (d₂ := 0) τ
    (tendsto_const_nhds.congr fun t ↦ by
      by_cases ht : (t : ℝ) = ((0 : unitInterval) : ℝ)
      · simp [ht]
      · simp only [ht, ↓reduceIte, τ, ContinuousMap.restrict_apply, ContinuousMap.id_apply]
        rw [Set.Icc.coe_zero,
          show (t : ℝ) - 0 - 1 * ((t : ℝ) - 0) - 0 / 2 * ((t : ℝ) - 0) ^ 2 = 0 by ring, zero_div])
  have hτ0 : τ 0 = 0 := rfl
  rwa [hτ0, show (1 - 2 * ((0 : unitInterval) : ℝ)) / 2 * 1 +
      ((0 : unitInterval) : ℝ) * (1 - ((0 : unitInterval) : ℝ)) / 2 * 0 = 1 / 2 by
      simp [Set.Icc.coe_zero]] at hvor

/-- Lebesgue integrability of the discontinuous indicator `Set.indicator (Set.Icc 0 (1 / 2)) 1` on
`Set.Icc (0 : ℝ) 1`. -/
theorem integrableOn_indicator_Icc_half :
    IntegrableOn (Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (1 : ℝ → ℝ)) (Set.Icc (0 : ℝ) 1) :=
  (integrableOn_const isCompact_Icc.measure_ne_top).indicator measurableSet_Icc

/-- Discontinuity witness: `Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) 1` is not continuous on
`Set.Icc (0 : ℝ) 1`. -/
theorem not_continuousOn_indicator_Icc_half :
    ¬ ContinuousOn (Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (1 : ℝ → ℝ)) (Set.Icc (0 : ℝ) 1) := by
  intro hcont
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hg_half : Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (1 : ℝ → ℝ) (1 / 2) = 1 :=
    Set.indicator_of_mem (by norm_num) 1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont (1 / 2) hhalf_mem) (1 / 2)
    (by norm_num)
  let y : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [y]; linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 4)],
      by dsimp [y]; linarith [min_le_right (δ / 2) (1 / 4)]⟩
  have hy_gt : (1 / 2 : ℝ) < y := by
    dsimp [y]; linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hy_dist : dist y (1 / 2) < δ := by
    rw [Real.dist_eq, show y - 1 / 2 = min (δ / 2) (1 / 4) by dsimp [y]; ring,
      abs_of_pos (lt_min (half_pos hδ_pos) (by norm_num))]
    linarith [min_le_left (δ / 2) (1 / 4)]
  have hgy : Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (1 : ℝ → ℝ) y = 0 :=
    Set.indicator_of_notMem (fun h ↦ by linarith [h.2]) 1
  have hlt := hδ hy_mem hy_dist
  rw [Real.dist_eq, hgy, hg_half] at hlt
  norm_num at hlt

end PaperLib.Approximation
