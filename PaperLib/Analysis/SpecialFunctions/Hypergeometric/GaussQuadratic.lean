module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Square

/-!
# Gauss's Quadratic Hypergeometric Transformation

This module establishes Gauss's quadratic transformation for the real ordinary hypergeometric
function `ordinaryHypergeometric` (`₂F₁`):

1. **Quadratic convergence domain**: for `|r| < 1`, the rational argument `4 * r / (1 + r) ^ 2`
   satisfies `|4 * r / (1 + r) ^ 2| < 1` if and only if `-3 + 2 * √2 < r`
   (`Real.abs_four_mul_div_one_add_sq_lt_one_iff`), which includes the entire half-open interval
   `Set.Ico 0 1` as well as `|r| < 1 / 6`.
2. **Polynomial specialization**: for `0 < b`, `m : ℕ`, and any `r : ℝ` with `1 + r ≠ 0`, both
   hypergeometric series terminate after `m + 1` terms and satisfy
   `(1 + r) ^ (2 * m) * ordinaryHypergeometric (-(m : ℝ)) b (2 * b) (4 * r / (1 + r) ^ 2) =`
   `ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) (r ^ 2)`
   (`Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic_neg_natCast`), proved via Euler's
   Beta integral representation and the Chu–Vandermonde summation formula.
3. **General real quadratic transformation and boundary sharpness**: extending the polynomial case
   in the upper parameter `a` by polynomial identity on `{-(m : ℝ) | m : ℕ}` and in `r` across
   `Set.Ioo (-3 + 2 * √2) 1` by analytic continuation gives
   `(1 + r) ^ (-2 * a) * ordinaryHypergeometric a b (2 * b) (4 * r / (1 + r) ^ 2) =`
   `ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (r ^ 2)`
   (`Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic`, together with the interval forms
   `_of_mem_Ioo` and `_of_nonneg`), while at `a = 1`, `b = 1 / 2`, and `r = -1 / 2` the left-hand
   series diverges (`tsum = 0`) whereas the right-hand side equals `4 / 3`
   (`Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic_sharp_neg_half`).

## Main declarations

* `Real.abs_four_mul_div_one_add_sq_lt_one_iff`.
* `Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic_neg_natCast`.
* `Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic`,
  `Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic_of_mem_Ioo`,
  `Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic_of_nonneg`.
* `Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic_sharp_neg_half`.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications, Vol. 71, Cambridge University Press, 1999, Theorem 3.1.1.
* Congwen Liu, Heng Xu, *Lipschitz continuity of the solutions to the Dirichlet problems for the
  invariant Laplacians*, arXiv:2304.07760 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped Nat Topology

namespace Real

private lemma ascPochhammer_eval_eq_prod (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval x = ∏ i ∈ range n, (x + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ascPochhammer_eval_pos_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  rw [ascPochhammer_eval_eq_prod]
  exact prod_pos fun i _ ↦ by positivity

private lemma ascPochhammer_eval_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  rw [ascPochhammer_eval_eq_prod]
  exact prod_nonneg fun i _ ↦ by positivity

private lemma ascPochhammer_eval_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (ascPochhammer ℝ n).eval x ≠ 0 :=
  (ascPochhammer_eval_pos_of_pos hx n).ne'

private lemma four_pow_mul_ascPochhammer_half_mul_factorial (l : ℕ) :
    (4 : ℝ) ^ l * (ascPochhammer ℝ l).eval (1 / 2) * (l ! : ℝ) = ((2 * l)! : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hstep : 2 * (l + 1) = 2 * l + 2 := by omega
    rw [hstep, Nat.factorial_succ (2 * l + 1), Nat.factorial_succ (2 * l), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    linear_combination (4 * ((1 / 2 : ℝ) + l) * (l + 1)) * ih

private lemma ascPochhammer_eval_rev_real (k : ℕ) (u : ℝ) :
    (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 - u - k) = (ascPochhammer ℝ k).eval u := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer ℝ (-u) k
  rw [neg_neg] at h1
  rw [h1, descPochhammer_eval_eq_ascPochhammer]
  congr 2
  ring

private lemma neg_natCast_ascPochhammer_div_factorial (m k : ℕ) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) / (k ! : ℝ) = (-1 : ℝ) ^ k * (m.choose k : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (m : ℝ) k, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  push_cast
  field_simp [hk_ne]

private lemma abs_ascPochhammer_eval_le (u : ℝ) (j : ℕ) :
    |(ascPochhammer ℝ j).eval u| ≤ (ascPochhammer ℝ j).eval |u| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    refine mul_le_mul ih ?_ (abs_nonneg _)
      (ascPochhammer_eval_nonneg_of_nonneg (abs_nonneg u) j)
    exact (abs_add_le u j).trans (by simp)

private lemma neg_one_pow_mul_ringChoose_neg_real (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_add_rpow_neg (c : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun j : ℕ ↦ (ascPochhammer ℝ j).eval c / (j ! : ℝ) * (-1 : ℝ) ^ j * r ^ j)
      ((1 + r) ^ (-c)) := by
  have hr_ball : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hr
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -c)).hasSum hr_ball
  rw [zero_add] at h
  refine h.congr_fun fun j ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  have hrc : Ring.choose (-c) j = (-1 : ℝ) ^ j * ((ascPochhammer ℝ j).eval c / (j ! : ℝ)) := by
    rw [← neg_one_pow_mul_ringChoose_neg_real, ← mul_assoc, hsign, one_mul]
  rw [hrc]
  ring

private lemma hasSum_one_sub_rpow_neg_abs (c : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun j : ℕ ↦ (ascPochhammer ℝ j).eval c / (j ! : ℝ) * r ^ j) ((1 - r) ^ (-c)) := by
  have hr_abs : |-r| < 1 := by rw [abs_neg, abs_of_nonneg hr0]; exact hr1
  have h := hasSum_one_add_rpow_neg c hr_abs
  rw [← sub_eq_add_neg] at h
  refine h.congr_fun fun j ↦ ?_
  have hmul : (-1 : ℝ) ^ j * (-r) ^ j = r ^ j := by
    rw [← mul_pow]
    congr 1
    ring
  rw [mul_assoc, hmul]

/-- On `|r| < 1`, the quadratic hypergeometric argument `4 * r / (1 + r) ^ 2` lies inside the open
unit interval `(-1, 1)` if and only if `-3 + 2 * √2 < r`. In particular, this holds for every
`r ∈ Set.Ico 0 1` and every `r` with `|r| < 1 / 6`. -/
theorem abs_four_mul_div_one_add_sq_lt_one_iff {r : ℝ} (hr : |r| < 1) :
    |4 * r / (1 + r) ^ 2| < 1 ↔ -3 + 2 * √2 < r := by
  have hr_lo : -1 < r := (abs_lt.mp hr).1
  have hr_hi : r < 1 := (abs_lt.mp hr).2
  have h1r : 0 < 1 + r := by linarith
  have h1r_sq : 0 < (1 + r) ^ 2 := sq_pos_of_pos h1r
  have hupper : 4 * r < (1 + r) ^ 2 := by
    have hsub : (1 + r) ^ 2 - 4 * r = (1 - r) ^ 2 := by ring
    linarith [sq_pos_of_pos (show 0 < 1 - r by linarith)]
  rw [abs_div, abs_of_pos h1r_sq, div_lt_one h1r_sq, abs_lt]
  constructor
  · rintro ⟨hlo, _⟩
    have hsq : 8 < (r + 3) ^ 2 := by linarith
    have hr3_pos : 0 < r + 3 := by linarith
    have hsqrt8 : √8 < r + 3 := by
      rw [← Real.sqrt_sq hr3_pos.le]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    have h8 : √(8 : ℝ) = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    linarith
  · intro hroot
    refine ⟨?_, hupper⟩
    have h8 : (2 * √2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have hpos : 0 < 2 * √2 := by positivity
    have hsq : (2 * √2) ^ 2 < (r + 3) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hpos.le two_ne_zero
    linarith

private lemma abs_four_mul_div_one_add_sq_lt_one_of_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |4 * r / (1 + r) ^ 2| < 1 := by
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  rw [abs_four_mul_div_one_add_sq_lt_one_iff hr_abs]
  have h2 : 2 * √2 < 3 := by
    have hsq : (2 * √2) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma abs_four_mul_div_one_add_sq_lt_one_of_abs_lt_inv_six {r : ℝ} (hr : |r| < 1 / 6) :
    |4 * r / (1 + r) ^ 2| < 1 := by
  have hr1 : |r| < 1 := hr.trans (by norm_num)
  rw [abs_four_mul_div_one_add_sq_lt_one_iff hr1]
  have h1 : -1 / 6 < r := by linarith [(abs_lt.mp hr).1]
  have h2 : 2 * √2 < 17 / 6 := by
    have hsq : (2 * √2) ^ 2 < (17 / 6 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma integrable_centered_pow_betaMeasure {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun t : ℝ ↦ (-1 + 2 * t) ^ n) (betaMeasure b b) := by
  let _ := isProbabilityMeasureBeta hb hb
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure b b] with t ht
  rw [Real.norm_eq_abs, abs_pow]
  have habs : |-1 + 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact pow_le_one₀ (abs_nonneg _) habs

private lemma integral_centered_odd_pow_betaMeasure (b : ℝ) (l : ℕ) :
    ∫ t : ℝ, (-1 + 2 * t) ^ (2 * l + 1) ∂betaMeasure b b = 0 := by
  have hmap := TauCeti.Probability.betaMeasure_map_one_sub b b
  have hint : ∫ t : ℝ, (-1 + 2 * t) ^ (2 * l + 1) ∂betaMeasure b b =
      -∫ t : ℝ, (-1 + 2 * t) ^ (2 * l + 1) ∂betaMeasure b b := by
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hfun : (fun t : ℝ ↦ (-1 + 2 * (1 - t)) ^ (2 * l + 1)) =
        fun t : ℝ ↦ -((-1 + 2 * t) ^ (2 * l + 1)) := by
      ext t
      rw [show -1 + 2 * (1 - t) = -(-1 + 2 * t) by ring, pow_succ,
        (even_two.mul_right l).neg_pow]
      ring
    rw [hfun, integral_neg]
  linarith

private lemma integral_centered_even_pow_betaMeasure {b : ℝ} (hb : 0 < b) (l : ℕ) :
    ∫ t : ℝ, (-1 + 2 * t) ^ (2 * l) ∂betaMeasure b b =
      (ascPochhammer ℝ l).eval (1 / 2) / (ascPochhammer ℝ l).eval (b + 1 / 2) := by
  have h1 : ∫ x : ℝ, x ^ l ∂betaMeasure (1 / 2) b =
      ∫ t : ℝ, ((-1 + 2 * t) ^ 2) ^ l ∂betaMeasure b b := by
    rw [← TauCeti.Probability.betaMeasure_map_centered_sq b,
      integral_map (by fun_prop) (by fun_prop)]
  have hpow : (fun t : ℝ ↦ (-1 + 2 * t) ^ (2 * l)) = fun t : ℝ ↦ ((-1 + 2 * t) ^ 2) ^ l := by
    ext t; rw [pow_mul]
  rw [hpow, ← h1, TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num) hb l,
    ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ← prod_div_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  ring

private lemma quad_coeff_even_sum {b : ℝ} (hb : 0 < b) (m k : ℕ) (hkm : k ≤ m) :
    (∑ l ∈ range (k + 1),
      if 2 * l ≤ m ∧ k - l ≤ m - 2 * l then
        (m.choose (2 * l) : ℝ) * (4 : ℝ) ^ l * ((m - 2 * l).choose (k - l) : ℝ) *
          ((ascPochhammer ℝ l).eval (1 / 2) / (ascPochhammer ℝ l).eval (b + 1 / 2))
      else 0) =
      ordinaryHypergeometricCoefficient (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) k := by
  have hb_half : 0 < b + 1 / 2 := by positivity
  have hterm : ∀ l ∈ range (k + 1),
      (if 2 * l ≤ m ∧ k - l ≤ m - 2 * l then
        (m.choose (2 * l) : ℝ) * (4 : ℝ) ^ l * ((m - 2 * l).choose (k - l) : ℝ) *
          ((ascPochhammer ℝ l).eval (1 / 2) / (ascPochhammer ℝ l).eval (b + 1 / 2))
      else 0) =
      (m.choose k : ℝ) *
        (((l ! : ℝ)⁻¹ * (ascPochhammer ℝ l).eval (-(k : ℝ)) *
          (ascPochhammer ℝ l).eval (-((m - k : ℕ) : ℝ)) *
          ((ascPochhammer ℝ l).eval (b + 1 / 2))⁻¹) • (1 : ℝ) ^ l) := by
    intro l hl
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    simp only [one_pow, smul_eq_mul, mul_one]
    by_cases hcond : 2 * l ≤ m ∧ k - l ≤ m - 2 * l
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hlmk : l ≤ m - k := by omega
      have hc1 : ((m.choose (2 * l) * (2 * l)! * (m - 2 * l)! : ℕ) : ℝ) = (m ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hcond.1
      have hc2 : (((m - 2 * l).choose (k - l) * (k - l)! * (m - k - l)! : ℕ) : ℝ) =
          ((m - 2 * l)! : ℝ) := by
        rw [show m - k - l = m - 2 * l - (k - l) by omega]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hcond.2
      have hc3 : ((m.choose k * k ! * (m - k)! : ℕ) : ℝ) = (m ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
      have hc4 : ((k.choose l * l ! * (k - l)! : ℕ) : ℝ) = (k ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlk
      have hc5 : (((m - k).choose l * l ! * (m - k - l)! : ℕ) : ℝ) = ((m - k)! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlmk
      push_cast at hc1 hc2 hc3 hc4 hc5
      have h4l := four_pow_mul_ascPochhammer_half_mul_factorial l
      have hpk := neg_natCast_ascPochhammer_div_factorial k l
      have hpmk := neg_natCast_ascPochhammer_div_factorial (m - k) l
      have hl_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      have h2l_ne : ((2 * l)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * l).factorial_ne_zero
      have hkl_ne : ((k - l)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - l).factorial_ne_zero
      have hmkl_ne : ((m - k - l)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - k - l).factorial_ne_zero
      have hpb_ne : (ascPochhammer ℝ l).eval (b + 1 / 2) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_pos hb_half l
      rw [div_eq_iff hl_ne] at hpk hpmk
      rw [hpk, hpmk]
      have hsign : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
        rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
      have hprod1 : (m.choose (2 * l) : ℝ) * ((2 * l)! : ℝ) *
          (((m - 2 * l).choose (k - l) : ℝ) * ((k - l)! : ℝ) * ((m - k - l)! : ℝ)) =
          (m ! : ℝ) := by rw [hc2, hc1]
      have hprod2 : (m.choose k : ℝ) * ((k.choose l : ℝ) * (l ! : ℝ) * ((k - l)! : ℝ)) *
          (((m - k).choose l : ℝ) * (l ! : ℝ) * ((m - k - l)! : ℝ)) = (m ! : ℝ) := by
        rw [hc4, hc5, hc3]
      set D : ℝ := (ascPochhammer ℝ l).eval (b + 1 / 2)
      set P : ℝ := (ascPochhammer ℝ l).eval (1 / 2)
      have hden_ne : ((2 * l)! : ℝ) * ((k - l)! : ℝ) * ((m - k - l)! : ℝ) * (l ! : ℝ) * D ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2l_ne hkl_ne) hmkl_ne) hl_ne) hpb_ne
      apply mul_right_cancel₀ hden_ne
      have hlhs : (m.choose (2 * l) : ℝ) * 4 ^ l * ((m - 2 * l).choose (k - l) : ℝ) * (P / D) *
          (((2 * l)! : ℝ) * ((k - l)! : ℝ) * ((m - k - l)! : ℝ) * (l ! : ℝ) * D) =
          (m ! : ℝ) * ((2 * l)! : ℝ) := by
        calc (m.choose (2 * l) : ℝ) * 4 ^ l * ((m - 2 * l).choose (k - l) : ℝ) * (P / D) *
              (((2 * l)! : ℝ) * ((k - l)! : ℝ) * ((m - k - l)! : ℝ) * (l ! : ℝ) * D)
            = ((m.choose (2 * l) : ℝ) * ((2 * l)! : ℝ) *
                (((m - 2 * l).choose (k - l) : ℝ) * ((k - l)! : ℝ) * ((m - k - l)! : ℝ))) *
                (4 ^ l * P * (l ! : ℝ)) * (D / D) := by ring
          _ = (m ! : ℝ) * ((2 * l)! : ℝ) := by rw [hprod1, h4l, div_self hpb_ne, mul_one]
      have hrhs : (m.choose k : ℝ) *
          ((l ! : ℝ)⁻¹ * ((-1 : ℝ) ^ l * (k.choose l : ℝ) * (l ! : ℝ)) *
            ((-1 : ℝ) ^ l * ((m - k).choose l : ℝ) * (l ! : ℝ)) * D⁻¹) *
          (((2 * l)! : ℝ) * ((k - l)! : ℝ) * ((m - k - l)! : ℝ) * (l ! : ℝ) * D) =
          (m ! : ℝ) * ((2 * l)! : ℝ) := by
        calc (m.choose k : ℝ) *
              ((l ! : ℝ)⁻¹ * ((-1 : ℝ) ^ l * (k.choose l : ℝ) * (l ! : ℝ)) *
                ((-1 : ℝ) ^ l * ((m - k).choose l : ℝ) * (l ! : ℝ)) * D⁻¹) *
              (((2 * l)! : ℝ) * ((k - l)! : ℝ) * ((m - k - l)! : ℝ) * (l ! : ℝ) * D)
            = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * ((2 * l)! : ℝ) *
                ((m.choose k : ℝ) * ((k.choose l : ℝ) * (l ! : ℝ) * ((k - l)! : ℝ)) *
                  (((m - k).choose l : ℝ) * (l ! : ℝ) * ((m - k - l)! : ℝ))) *
                ((l ! : ℝ)⁻¹ * (l ! : ℝ)) * (D⁻¹ * D) := by ring
          _ = (m ! : ℝ) * ((2 * l)! : ℝ) := by
              rw [hsign, hprod2, inv_mul_cancel₀ hl_ne, inv_mul_cancel₀ hpb_ne]; ring
      rw [hlhs, hrhs]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      have hlt : m - k < l := by omega
      rw [ascPochhammer_eval_neg_natCast_of_lt hlt]
      ring
  rw [sum_congr rfl hterm, ← mul_sum]
  have hchu : ∑ l ∈ range (k + 1),
      (((l ! : ℝ)⁻¹ * (ascPochhammer ℝ l).eval (-(k : ℝ)) *
        (ascPochhammer ℝ l).eval (-((m - k : ℕ) : ℝ)) *
        ((ascPochhammer ℝ l).eval (b + 1 / 2))⁻¹) • (1 : ℝ) ^ l) =
      ordinaryHypergeometric (-(k : ℝ)) (-((m - k : ℕ) : ℝ)) (b + 1 / 2) (1 : ℝ) := by
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (k + 1))]
    intro l hl
    have h0 : (ascPochhammer ℝ l).eval (-(k : ℝ)) = 0 :=
      ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hl; omega)
    simp [h0]
  rw [hchu, ordinaryHypergeometric_neg_natCast_one k (-((m - k : ℕ) : ℝ))
    (fun j _ ↦ by positivity)]
  have hrev := ascPochhammer_eval_rev_real k (-(m : ℝ) - b + 1 / 2)
  have harg : 1 - (-(m : ℝ) - b + 1 / 2) - (k : ℝ) = b + 1 / 2 - -((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm]; ring
  rw [harg] at hrev
  have hmk := neg_natCast_ascPochhammer_div_factorial m k
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hpb_ne : (ascPochhammer ℝ k).eval (b + 1 / 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_pos hb_half k
  rw [div_eq_iff hk_ne] at hmk
  simp only [ordinaryHypergeometricCoefficient]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  set D : ℝ := (ascPochhammer ℝ k).eval (b + 1 / 2)
  apply mul_right_cancel₀ (mul_ne_zero hk_ne hpb_ne)
  calc (m.choose k : ℝ) * ((ascPochhammer ℝ k).eval (b + 1 / 2 - -((m - k : ℕ) : ℝ)) / D) *
        ((k ! : ℝ) * D)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (m.choose k : ℝ) *
          (ascPochhammer ℝ k).eval (b + 1 / 2 - -((m - k : ℕ) : ℝ)) * (k ! : ℝ) * (D / D) := by
        rw [hsign, div_self hpb_ne]; field_simp [hpb_ne]
    _ = ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (k ! : ℝ)) *
          ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (b + 1 / 2 - -((m - k : ℕ) : ℝ))) := by
        rw [div_self hpb_ne]; ring
    _ = (ascPochhammer ℝ k).eval (-(m : ℝ)) *
          (ascPochhammer ℝ k).eval (-(m : ℝ) - b + 1 / 2) := by
        rw [← hmk, hrev]
    _ = (k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (-(m : ℝ)) *
          (ascPochhammer ℝ k).eval (-(m : ℝ) - b + 1 / 2) * D⁻¹ * ((k ! : ℝ) * D) := by
        have h1 : (k ! : ℝ)⁻¹ * (k ! : ℝ) = 1 := inv_mul_cancel₀ hk_ne
        have h2 : D⁻¹ * D = 1 := inv_mul_cancel₀ hpb_ne
        calc (ascPochhammer ℝ k).eval (-(m : ℝ)) *
              (ascPochhammer ℝ k).eval (-(m : ℝ) - b + 1 / 2)
            = (ascPochhammer ℝ k).eval (-(m : ℝ)) *
                (ascPochhammer ℝ k).eval (-(m : ℝ) - b + 1 / 2) *
                ((k ! : ℝ)⁻¹ * (k ! : ℝ)) * (D⁻¹ * D) := by rw [h1, h2]; ring
          _ = _ := by ring

private lemma quad_neg_natCast_of_abs_lt {b r : ℝ} (hb : 0 < b) (m : ℕ)
    (hr : |r| < 1) (hq : |4 * r / (1 + r) ^ 2| < 1) :
    (1 + r) ^ (-2 * (-(m : ℝ))) *
        ordinaryHypergeometric (-(m : ℝ)) b (2 * b) (4 * r / (1 + r) ^ 2) =
      ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) (r ^ 2) := by
  let x : ℝ := 4 * r / (1 + r) ^ 2
  have h1r : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral (-(m : ℝ)) hb
    (by linarith : b < 2 * b) hq
  rw [ordinaryHypergeometric_symm (-(m : ℝ)) b (2 * b) x, heuler]
  have h2bb : 2 * b - b = b := by ring
  rw [h2bb]
  have hbeta_eq : Real.Gamma (2 * b) / (Real.Gamma b * Real.Gamma b) *
      (∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (b - 1) * (1 - x * t) ^ (-(-(m : ℝ)))) =
      ∫ t : ℝ, (1 - x * t) ^ m ∂betaMeasure b b := by
    rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hb hb,
      smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hpref : Real.Gamma (2 * b) / (Real.Gamma b * Real.Gamma b) = 1 / beta b b := by
      simp only [ProbabilityTheory.beta, show b + b = 2 * b by ring]
      field_simp [(Real.Gamma_pos_of_pos hb).ne', (Real.Gamma_pos_of_pos (by positivity)).ne']
    rw [hpref]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [smul_eq_mul, neg_neg, Real.rpow_natCast]
  rw [hbeta_eq, show -2 * -(m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul, ← integral_const_mul]
  have hfun_eq : (fun t : ℝ ↦ ((1 + r) ^ 2) ^ m * (1 - x * t) ^ m) =
      fun t : ℝ ↦ ((-2 * r) * (-1 + 2 * t) + (1 + r ^ 2)) ^ m := by
    ext t
    rw [← mul_pow]
    congr 1
    dsimp only [x]
    have hne : (1 + r) ^ 2 ≠ 0 := (sq_pos_of_pos h1r).ne'
    field_simp [hne]
    ring
  rw [hfun_eq]
  have hexp : (fun t : ℝ ↦ ((-2 * r) * (-1 + 2 * t) + (1 + r ^ 2)) ^ m) =
      fun t : ℝ ↦ ∑ n ∈ range (m + 1),
        ((-2 * r) ^ n * (1 + r ^ 2) ^ (m - n) * (m.choose n : ℝ)) * (-1 + 2 * t) ^ n := by
    ext t
    rw [add_pow]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hexp, MeasureTheory.integral_finsetSum _ fun n _ ↦
    (integrable_centered_pow_betaMeasure hb n).const_mul _]
  simp_rw [integral_const_mul]
  have heven_split : ∑ n ∈ range (m + 1),
      ((-2 * r) ^ n * (1 + r ^ 2) ^ (m - n) * (m.choose n : ℝ)) *
        (∫ t : ℝ, (-1 + 2 * t) ^ n ∂betaMeasure b b) =
      ∑ l ∈ range (m + 1),
        if 2 * l ≤ m then
          (m.choose (2 * l) : ℝ) * (4 : ℝ) ^ l * (r ^ 2) ^ l * (1 + r ^ 2) ^ (m - 2 * l) *
            ((ascPochhammer ℝ l).eval (1 / 2) / (ascPochhammer ℝ l).eval (b + 1 / 2))
        else 0 := by
    rw [← sum_filter_of_ne (p := Even)]
    · rw [← sum_filter]
      symm
      refine sum_nbij (fun l ↦ 2 * l) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [mem_filter, Finset.mem_range] at hl ⊢
        exact ⟨by omega, even_two_mul l⟩
      · intro l₁ _ l₂ _ h; simp only [] at h; omega
      · intro n hn
        simp only [mem_coe, mem_filter, Finset.mem_range] at hn
        obtain ⟨l, rfl⟩ := hn.2
        exact ⟨l, mem_coe.mpr (mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩),
          by ring⟩
      · intro l hl
        simp only [mem_filter, Finset.mem_range] at hl
        rw [integral_centered_even_pow_betaMeasure hb l,
          show (-2 * r) ^ (2 * l) = (4 : ℝ) ^ l * (r ^ 2) ^ l by
            rw [pow_mul, ← mul_pow]; congr 1; ring]
        ring
    · intro n _ hne
      rcases Nat.even_or_odd n with hev | ⟨l, rfl⟩
      · exact hev
      · exfalso; apply hne
        rw [integral_centered_odd_pow_betaMeasure b l, mul_zero]
  rw [heven_split]
  have hinner : ∀ l ∈ range (m + 1),
      (if 2 * l ≤ m then
        (m.choose (2 * l) : ℝ) * (4 : ℝ) ^ l * (r ^ 2) ^ l * (1 + r ^ 2) ^ (m - 2 * l) *
          ((ascPochhammer ℝ l).eval (1 / 2) / (ascPochhammer ℝ l).eval (b + 1 / 2))
      else 0) =
      ∑ k ∈ range (m + 1),
        (if 2 * l ≤ m ∧ k - l ≤ m - 2 * l ∧ l ≤ k then
          (m.choose (2 * l) : ℝ) * (4 : ℝ) ^ l * ((m - 2 * l).choose (k - l) : ℝ) *
            ((ascPochhammer ℝ l).eval (1 / 2) / (ascPochhammer ℝ l).eval (b + 1 / 2))
        else 0) * (r ^ 2) ^ k := by
    intro l _
    by_cases h2l : 2 * l ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2l h,
        show (1 + r ^ 2) = r ^ 2 + 1 by ring, add_pow]
      simp only [one_pow, mul_one]
      rw [mul_sum, sum_mul]
      have hfilt : ∑ k ∈ range (m + 1),
          (if 2 * l ≤ m ∧ k - l ≤ m - 2 * l ∧ l ≤ k then
            (m.choose (2 * l) : ℝ) * 4 ^ l * ((m - 2 * l).choose (k - l) : ℝ) *
              ((ascPochhammer ℝ l).eval (1 / 2) / (ascPochhammer ℝ l).eval (b + 1 / 2))
          else 0) * (r ^ 2) ^ k =
          ∑ k ∈ (range (m + 1)).filter (fun k ↦ 2 * l ≤ m ∧ k - l ≤ m - 2 * l ∧ l ≤ k),
            (m.choose (2 * l) : ℝ) * 4 ^ l * ((m - 2 * l).choose (k - l) : ℝ) *
              ((ascPochhammer ℝ l).eval (1 / 2) / (ascPochhammer ℝ l).eval (b + 1 / 2)) *
              (r ^ 2) ^ k := by
        rw [sum_filter]
        refine sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      rw [hfilt]
      refine sum_nbij (fun i ↦ l + i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range, mem_filter] at hi ⊢
        exact ⟨by omega, h2l, by omega, by omega⟩
      · intro i₁ _ i₂ _ h; simp only [] at h; omega
      · intro k hk
        simp only [mem_coe, mem_filter, Finset.mem_range] at hk
        exact ⟨k - l, mem_coe.mpr (Finset.mem_range.mpr (by omega)), by simp only []; omega⟩
      · intro i _
        rw [Nat.add_sub_cancel_left, pow_add]
        ring
    · simp [h2l]
  rw [sum_congr rfl hinner, sum_comm]
  have hrhs : ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) (r ^ 2) =
      ∑ k ∈ range (m + 1),
        ordinaryHypergeometricCoefficient (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) k *
          (r ^ 2) ^ k := by
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (m + 1))]
    · refine sum_congr rfl fun k _ ↦ by simp [ordinaryHypergeometricCoefficient, smul_eq_mul]
    · intro k hk
      have h0 : (ascPochhammer ℝ k).eval (-(m : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hk; omega)
      simp [h0]
  rw [hrhs]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← sum_mul, ← quad_coeff_even_sum hb m k hkm]
  congr 1
  rw [← sum_filter_of_ne (p := fun l ↦ l ≤ k)]
  · have hsub : (range (m + 1)).filter (fun l ↦ l ≤ k) = range (k + 1) := by
      ext l; simp only [mem_filter, Finset.mem_range]; omega
    rw [hsub]
    refine sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    simp [hlk]
  · intro l _ hne
    by_contra hlk
    apply hne
    simp [hlk]

/-- Polynomial specialization of Gauss's quadratic transformation: for `0 < b`, `m : ℕ`, and any
real `r` with `1 + r ≠ 0`, both hypergeometric series terminate after `m + 1` terms and satisfy
`(1 + r) ^ (2 * m) * ₂F₁(-m, b; 2 * b; 4 * r / (1 + r) ^ 2) =`
`₂F₁(-m, -m - b + 1 / 2; b + 1 / 2; r ^ 2)`. -/
theorem one_add_rpow_mul_ordinaryHypergeometric_quadratic_neg_natCast {b r : ℝ} (hb : 0 < b)
    (m : ℕ) (hr : 1 + r ≠ 0) :
    (1 + r) ^ (-2 * (-(m : ℝ))) *
        ordinaryHypergeometric (-(m : ℝ)) b (2 * b) (4 * r / (1 + r) ^ 2) =
      ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) (r ^ 2) := by
  let P : ℝ[X] := ∑ n ∈ range (m + 1),
    C (ordinaryHypergeometricCoefficient (-(m : ℝ)) b (2 * b) n * 4 ^ n) *
      X ^ n * (1 + X) ^ (2 * (m - n))
  let Q : ℝ[X] := ∑ k ∈ range (m + 1),
    C (ordinaryHypergeometricCoefficient (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) k) *
      X ^ (2 * k)
  have hP_eval : ∀ t : ℝ, 1 + t ≠ 0 →
      P.eval t = (1 + t) ^ (-2 * (-(m : ℝ))) *
        ordinaryHypergeometric (-(m : ℝ)) b (2 * b) (4 * t / (1 + t) ^ 2) := by
    intro t ht
    have htrunc : ordinaryHypergeometric (-(m : ℝ)) b (2 * b) (4 * t / (1 + t) ^ 2) =
        ∑ n ∈ range (m + 1),
          ordinaryHypergeometricCoefficient (-(m : ℝ)) b (2 * b) n *
            (4 * t / (1 + t) ^ 2) ^ n := by
      rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (m + 1))]
      · refine sum_congr rfl fun n _ ↦ by simp [ordinaryHypergeometricCoefficient, smul_eq_mul]
      · intro n hn
        have h0 : (ascPochhammer ℝ n).eval (-(m : ℝ)) = 0 :=
          ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hn; omega)
        simp [h0]
    rw [htrunc, show -2 * -(m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      mul_sum]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
    refine sum_congr rfl fun n hn ↦ ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hpow : (1 + t) ^ (2 * m) = (1 + t) ^ (2 * (m - n)) * ((1 + t) ^ 2) ^ n := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hne : ((1 + t) ^ 2) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero 2 ht)
    rw [div_pow, mul_pow, hpow]
    field_simp [hne]
  have hQ_eval : ∀ t : ℝ,
      Q.eval t = ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) (t ^ 2) := by
    intro t
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (m + 1))]
    · simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      refine sum_congr rfl fun k _ ↦ by
        simp [ordinaryHypergeometricCoefficient, smul_eq_mul, pow_mul]
    · intro k hk
      have h0 : (ascPochhammer ℝ k).eval (-(m : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hk; omega)
      simp [h0]
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q ?_
    refine (Set.Ioo_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).mono fun t ht ↦ ?_
    have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; linarith [ht.2]
    have ht_q : |4 * t / (1 + t) ^ 2| < 1 :=
      abs_four_mul_div_one_add_sq_lt_one_of_nonneg ht.1.le (by linarith [ht.2])
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    change P.eval t = Q.eval t
    rw [hP_eval t ht1, hQ_eval t]
    exact quad_neg_natCast_of_abs_lt hb m ht_abs ht_q
  rw [← hP_eval r hr, ← hQ_eval r, hPQ]

private def quadLhsCoeffPoly (b : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ n ∈ range (k + 1),
    C ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval (2 * b))⁻¹ *
      (4 : ℝ) ^ n * (((k - n)! : ℝ)⁻¹ * (-1 : ℝ) ^ (k - n))) *
      (ascPochhammer ℝ n * (ascPochhammer ℝ (k - n)).comp (C 2 * X + C (2 * (n : ℝ))))

private def quadRhsCoeffPoly (b : ℝ) (k : ℕ) : ℝ[X] :=
  if Even k then
    C (((k / 2)! : ℝ)⁻¹ * ((ascPochhammer ℝ (k / 2)).eval (b + 1 / 2))⁻¹) *
      (ascPochhammer ℝ (k / 2) * (ascPochhammer ℝ (k / 2)).comp (X + C (-b + 1 / 2)))
  else 0

private lemma eval_quadLhsCoeffPoly (b a : ℝ) (k : ℕ) :
    (quadLhsCoeffPoly b k).eval a =
      ∑ n ∈ range (k + 1),
        ordinaryHypergeometricCoefficient a b (2 * b) n * (4 : ℝ) ^ n *
          ((ascPochhammer ℝ (k - n)).eval (2 * a + 2 * n) / ((k - n)! : ℝ) *
            (-1 : ℝ) ^ (k - n)) := by
  simp only [quadLhsCoeffPoly, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    ordinaryHypergeometricCoefficient]
  refine sum_congr rfl fun n _ ↦ ?_
  ring

private lemma eval_quadRhsCoeffPoly (b a : ℝ) (k : ℕ) :
    (quadRhsCoeffPoly b k).eval a =
      if Even k then
        ordinaryHypergeometricCoefficient a (a - b + 1 / 2) (b + 1 / 2) (k / 2)
      else 0 := by
  dsimp only [quadRhsCoeffPoly]
  split_ifs with hk
  · simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, ordinaryHypergeometricCoefficient]
    have harg : a + (-b + 1 / 2) = a - b + 1 / 2 := by ring
    rw [harg]
    ring
  · simp

private lemma quad_lhs_hasSum_of_abs_lt_inv_six (a b : ℝ) {r : ℝ} (hr : |r| < 1 / 6) :
    HasSum (fun k : ℕ ↦ (quadLhsCoeffPoly b k).eval a * r ^ k)
      ((1 + r) ^ (-2 * a) *
        ordinaryHypergeometric a b (2 * b) (4 * r / (1 + r) ^ 2)) := by
  have hr1 : |r| < 1 := hr.trans (by norm_num)
  have h1r : 0 < 1 + r := by linarith [(abs_lt.mp hr1).1]
  have hq : |4 * r / (1 + r) ^ 2| < 1 := abs_four_mul_div_one_add_sq_lt_one_of_abs_lt_inv_six hr
  let g : ℕ × ℕ → ℝ := fun p ↦
    ordinaryHypergeometricCoefficient a b (2 * b) p.1 * (4 : ℝ) ^ p.1 *
      ((ascPochhammer ℝ p.2).eval (2 * a + 2 * p.1) / (p.2 ! : ℝ) * (-1 : ℝ) ^ p.2) *
      r ^ (p.1 + p.2)
  have hrow : ∀ n : ℕ, HasSum (fun j : ℕ ↦ g (n, j))
      (ordinaryHypergeometricCoefficient a b (2 * b) n *
        (4 * r / (1 + r) ^ 2) ^ n * (1 + r) ^ (-2 * a)) := by
    intro n
    have hbin := (hasSum_one_add_rpow_neg (2 * a + 2 * n) hr1).mul_left
      (ordinaryHypergeometricCoefficient a b (2 * b) n * (4 : ℝ) ^ n * r ^ n)
    have hpow_eq : (1 + r) ^ (-(2 * a + 2 * (n : ℝ))) =
        (1 + r) ^ (-2 * a) * ((1 + r) ^ 2) ^ (-(n : ℤ)) := by
      rw [show -(2 * a + 2 * (n : ℝ)) = -2 * a + (((2 : ℤ) * -(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_add h1r, Real.rpow_intCast, zpow_mul]
      rfl
    have htarget : ordinaryHypergeometricCoefficient a b (2 * b) n * (4 : ℝ) ^ n * r ^ n *
        (1 + r) ^ (-(2 * a + 2 * (n : ℝ))) =
        ordinaryHypergeometricCoefficient a b (2 * b) n *
          (4 * r / (1 + r) ^ 2) ^ n * (1 + r) ^ (-2 * a) := by
      rw [hpow_eq, div_pow, mul_pow, zpow_neg, zpow_natCast]
      ring
    rw [htarget] at hbin
    refine hbin.congr_fun fun j ↦ ?_
    dsimp only [g]
    rw [pow_add]
    ring
  have hg_abs_le : ∀ n j : ℕ, |g (n, j)| ≤
      |ordinaryHypergeometricCoefficient a b (2 * b) n| * (4 : ℝ) ^ n * |r| ^ n *
        ((ascPochhammer ℝ j).eval (2 * |a| + 2 * n) / (j ! : ℝ) * |r| ^ j) := by
    intro n j
    dsimp only [g]
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
      abs_of_pos (Nat.cast_pos.mpr j.factorial_pos : (0 : ℝ) < j !), pow_add]
    have hpoch : |(ascPochhammer ℝ j).eval (2 * a + 2 * n)| ≤
        (ascPochhammer ℝ j).eval (2 * |a| + 2 * n) := by
      refine (abs_ascPochhammer_eval_le _ j).trans ?_
      rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod]
      induction j with
      | zero => simp
      | succ j ih =>
        rw [prod_range_succ, prod_range_succ]
        have hstep : |2 * a + 2 * (n : ℝ)| + (j : ℝ) ≤ 2 * |a| + 2 * (n : ℝ) + (j : ℝ) := by
          have htri : |2 * a + 2 * (n : ℝ)| ≤ 2 * |a| + 2 * (n : ℝ) := by
            calc |2 * a + 2 * (n : ℝ)| ≤ |2 * a| + |2 * (n : ℝ)| := abs_add_le _ _
              _ = 2 * |a| + 2 * (n : ℝ) := by
                rw [abs_mul, abs_of_pos two_pos,
                  abs_of_nonneg (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)]
          linarith
        exact mul_le_mul ih hstep (by positivity) (prod_nonneg fun i _ ↦ by positivity)
    calc |(n ! : ℝ)⁻¹| * |(ascPochhammer ℝ n).eval a| * |(ascPochhammer ℝ n).eval b| *
          |((ascPochhammer ℝ n).eval (2 * b))⁻¹| * 4 ^ n *
          (|(ascPochhammer ℝ j).eval (2 * a + 2 * n)| / (j ! : ℝ)) * (|r| ^ n * |r| ^ j)
        ≤ |(n ! : ℝ)⁻¹| * |(ascPochhammer ℝ n).eval a| * |(ascPochhammer ℝ n).eval b| *
            |((ascPochhammer ℝ n).eval (2 * b))⁻¹| * 4 ^ n *
            ((ascPochhammer ℝ j).eval (2 * |a| + 2 * n) / (j ! : ℝ)) * (|r| ^ n * |r| ^ j) := by
          gcongr
      _ = |(n ! : ℝ)⁻¹| * |(ascPochhammer ℝ n).eval a| * |(ascPochhammer ℝ n).eval b| *
            |((ascPochhammer ℝ n).eval (2 * b))⁻¹| * 4 ^ n * |r| ^ n *
            ((ascPochhammer ℝ j).eval (2 * |a| + 2 * n) / (j ! : ℝ) * |r| ^ j) := by ring
  have hrow_abs : ∀ n : ℕ, Summable (fun j : ℕ ↦ |g (n, j)|) := by
    intro n
    have hsum := (hasSum_one_sub_rpow_neg_abs (2 * |a| + 2 * n) (abs_nonneg r) hr1).summable
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hg_abs_le n)
      (hsum.mul_left (|ordinaryHypergeometricCoefficient a b (2 * b) n| * (4 : ℝ) ^ n * |r| ^ n))
  have houter_abs : Summable (fun n : ℕ ↦ ∑' j : ℕ, |g (n, j)|) := by
    have h1mr : 0 < 1 - |r| := by linarith
    have hw_lt : 4 * |r| / (1 - |r|) ^ 2 < 1 := by
      have hsq : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos h1mr
      rw [div_lt_one hsq]
      nlinarith [abs_nonneg r]
    have hhg_sum : Summable (fun n : ℕ ↦
        ‖ordinaryHypergeometricCoefficient a b (2 * b) n‖ * (4 * |r| / (1 - |r|) ^ 2) ^ n) := by
      have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b (2 * b)
      have hmem : (4 * |r| / (1 - |r|) ^ 2) ∈
          Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b (2 * b)).radius :=
        Metric.eball_subset_eball hrad (by
          rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero,
            abs_of_nonneg (div_nonneg (by positivity) (sq_nonneg (1 - |r|)))]
          exact ENNReal.ofReal_lt_one.mpr hw_lt)
      refine ((ordinaryHypergeometricSeries ℝ a b (2 * b)).summable_norm_apply hmem).congr
        fun n ↦ ?_
      rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
        norm_of_nonneg (div_nonneg (by positivity) (sq_nonneg (1 - |r|)))]
    refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun j ↦ abs_nonneg _) (fun n ↦ ?_)
      (hhg_sum.mul_left ((1 - |r|) ^ (-2 * |a|)))
    have hdom := (hasSum_one_sub_rpow_neg_abs (2 * |a| + 2 * n) (abs_nonneg r) hr1).mul_left
      (|ordinaryHypergeometricCoefficient a b (2 * b) n| * (4 : ℝ) ^ n * |r| ^ n)
    have hle : ∑' j : ℕ, |g (n, j)| ≤
        |ordinaryHypergeometricCoefficient a b (2 * b) n| * (4 : ℝ) ^ n * |r| ^ n *
          (1 - |r|) ^ (-(2 * |a| + 2 * (n : ℝ))) := by
      rw [← hdom.tsum_eq]
      exact (hrow_abs n).tsum_le_tsum (hg_abs_le n) hdom.summable
    refine hle.trans_eq ?_
    have hpow_eq : (1 - |r|) ^ (-(2 * |a| + 2 * (n : ℝ))) =
        (1 - |r|) ^ (-2 * |a|) * ((1 - |r|) ^ 2) ^ (-(n : ℤ)) := by
      have hexp : -(2 * |a| + 2 * (n : ℝ)) =
          -2 * |a| + (((2 : ℤ) * -(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_add h1mr, Real.rpow_intCast, zpow_mul]
      rfl
    rw [hpow_eq, div_pow, mul_pow, zpow_neg, zpow_natCast, Real.norm_eq_abs]
    ring
  have hg_abs : Summable (fun p : ℕ × ℕ ↦ |g p|) :=
    (summable_prod_of_nonneg fun p ↦ abs_nonneg (g p)).mpr ⟨hrow_abs, houter_abs⟩
  have hg_sum : Summable g := hg_abs.of_abs
  have htotal : ∑' p : ℕ × ℕ, g p =
      (1 + r) ^ (-2 * a) * ordinaryHypergeometric a b (2 * b) (4 * r / (1 + r) ^ 2) := by
    rw [hg_sum.tsum_prod]
    have houter : HasSum (fun n : ℕ ↦ ∑' j : ℕ, g (n, j))
        ((1 + r) ^ (-2 * a) * ordinaryHypergeometric a b (2 * b) (4 * r / (1 + r) ^ 2)) := by
      have hhg := (hasSum_ordinaryHypergeometric a b (2 * b)
        (by simpa [Real.norm_eq_abs] using hq)).mul_left ((1 + r) ^ (-2 * a))
      refine hhg.congr_fun fun n ↦ ?_
      rw [(hrow n).tsum_eq]
      ring
    exact houter.tsum_eq
  let e : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.val, s.1 - s.2.val)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun ⟨k, ⟨n, hn⟩⟩ ↦ by
        dsimp only
        have hk : n + (k - n) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hn)
        exact Sigma.ext hk ((Fin.heq_ext_iff (congrArg (· + 1) hk)).mpr rfl)
      right_inv := fun ⟨n, j⟩ ↦ by simp }
  have hsigma : Summable (fun s : Σ k : ℕ, Fin (k + 1) ↦ g (e s)) :=
    (e.summable_iff).mpr hg_sum
  have hdiag : HasSum (fun k : ℕ ↦ ∑' n : Fin (k + 1), g (e ⟨k, n⟩)) (∑' p : ℕ × ℕ, g p) := by
    have heq_sum : ∑' k : ℕ, ∑' n : Fin (k + 1), g (e ⟨k, n⟩) = ∑' p : ℕ × ℕ, g p := by
      rw [← hsigma.tsum_sigma, e.tsum_eq g]
    rw [← heq_sum]
    exact hsigma.sigma.hasSum
  rw [htotal] at hdiag
  refine hdiag.congr_fun fun k ↦ ?_
  rw [tsum_fintype, eval_quadLhsCoeffPoly, sum_mul]
  symm
  change ∑ i : Fin (k + 1), g (i.val, k - i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ g (n, k - n))]
  refine sum_congr rfl fun n hn ↦ ?_
  have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  dsimp only [g]
  rw [Nat.add_sub_of_le hnk]

private lemma quad_rhs_hasSum_of_abs_lt_inv_six (a : ℝ) {b r : ℝ} (hr : |r| < 1 / 6) :
    HasSum (fun k : ℕ ↦ (quadRhsCoeffPoly b k).eval a * r ^ k)
      (ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (r ^ 2)) := by
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_eq_abs]
    have hr1 : |r| < 1 := hr.trans (by norm_num)
    exact pow_lt_one₀ (abs_nonneg r) hr1 two_ne_zero
  have heven : HasSum (fun j : ℕ ↦ (quadRhsCoeffPoly b (2 * j)).eval a * r ^ (2 * j))
      (ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (r ^ 2)) := by
    refine (hasSum_ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) hr2).congr_fun fun j ↦ ?_
    rw [eval_quadRhsCoeffPoly, ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul j) h,
      Nat.mul_div_right j two_pos, pow_mul]
  have hodd : HasSum (fun j : ℕ ↦ (quadRhsCoeffPoly b (2 * j + 1)).eval a * r ^ (2 * j + 1)) 0 :=
    hasSum_zero.congr_fun fun j ↦ by
      rw [eval_quadRhsCoeffPoly,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_two_mul_add_one j), zero_mul]
  have hcomb := heven.even_add_odd (f := fun k : ℕ ↦ (quadRhsCoeffPoly b k).eval a * r ^ k) hodd
  simpa only [add_zero] using hcomb

private lemma quadCoeffPoly_eq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    quadLhsCoeffPoly b k = quadRhsCoeffPoly b k := by
  refine Polynomial.eq_of_infinite_eval_eq (quadLhsCoeffPoly b k) (quadRhsCoeffPoly b k) ?_
  have hinf : Set.Infinite (Set.range (fun m : ℕ ↦ -(m : ℝ))) :=
    Set.infinite_range_of_injective fun m₁ m₂ h ↦ by
      have h' : (m₁ : ℝ) = (m₂ : ℝ) := neg_inj.mp h
      exact Nat.cast_injective h'
  refine hinf.mono ?_
  rintro a ⟨m, rfl⟩
  change (quadLhsCoeffPoly b k).eval (-(m : ℝ)) = (quadRhsCoeffPoly b k).eval (-(m : ℝ))
  let p₁ : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun j ↦ (quadLhsCoeffPoly b j).eval (-(m : ℝ))
  let p₂ : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun j ↦ (quadRhsCoeffPoly b j).eval (-(m : ℝ))
  let f : ℝ → ℝ := fun r ↦ (1 + r) ^ (-2 * (-(m : ℝ))) *
    ordinaryHypergeometric (-(m : ℝ)) b (2 * b) (4 * r / (1 + r) ^ 2)
  let g : ℝ → ℝ := fun r ↦
    ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - b + 1 / 2) (b + 1 / 2) (r ^ 2)
  let R : NNReal := ⟨1 / 7, by norm_num⟩
  have hR_pos : (0 : ENNReal) < (R : ENNReal) :=
    ENNReal.coe_pos.mpr (by change (0 : ℝ) < 1 / 7; norm_num)
  have hR_lt : (R : ℝ) < 1 / 6 := by change (1 / 7 : ℝ) < 1 / 6; norm_num
  have hball : ∀ {y : ℝ}, y ∈ Metric.eball (0 : ℝ) (R : ENNReal) → |y| < 1 / 6 := by
    intro y hy
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_coe_iff] at hy
    · exact hy.trans hR_lt
    · exact abs_nonneg y
  have hp₁ : HasFPowerSeriesOnBall f p₁ 0 (R : ENNReal) := by
    refine ⟨?_, hR_pos, fun {y} hy ↦ ?_⟩
    · refine p₁.le_radius_of_tendsto (r := R) (l := 0) ?_
      have hsum : HasSum (fun j : ℕ ↦ (quadLhsCoeffPoly b j).eval (-(m : ℝ)) * (R : ℝ) ^ j)
          (f (R : ℝ)) :=
        quad_lhs_hasSum_of_abs_lt_inv_six (-(m : ℝ)) b
          (by rw [abs_of_nonneg R.coe_nonneg]; exact hR_lt)
      have h0 : Tendsto (fun j : ℕ ↦ ‖(quadLhsCoeffPoly b j).eval (-(m : ℝ)) * (R : ℝ) ^ j‖)
          atTop (𝓝 0) := by
        simpa only [norm_zero, Nat.cofinite_eq_atTop] using
          hsum.summable.tendsto_cofinite_zero.norm
      refine h0.congr fun j ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg R.coe_nonneg, ← Real.norm_eq_abs]
    · have hsum := quad_lhs_hasSum_of_abs_lt_inv_six (-(m : ℝ)) b (hball hy)
      rw [zero_add]
      refine hsum.congr_fun fun j ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hp₂ : HasFPowerSeriesOnBall g p₂ 0 (R : ENNReal) := by
    refine ⟨?_, hR_pos, fun {y} hy ↦ ?_⟩
    · refine p₂.le_radius_of_tendsto (r := R) (l := 0) ?_
      have hsum : HasSum (fun j : ℕ ↦ (quadRhsCoeffPoly b j).eval (-(m : ℝ)) * (R : ℝ) ^ j)
          (g (R : ℝ)) :=
        quad_rhs_hasSum_of_abs_lt_inv_six (-(m : ℝ))
          (by rw [abs_of_nonneg R.coe_nonneg]; exact hR_lt)
      have h0 : Tendsto (fun j : ℕ ↦ ‖(quadRhsCoeffPoly b j).eval (-(m : ℝ)) * (R : ℝ) ^ j‖)
          atTop (𝓝 0) := by
        simpa only [norm_zero, Nat.cofinite_eq_atTop] using
          hsum.summable.tendsto_cofinite_zero.norm
      refine h0.congr fun j ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg R.coe_nonneg, ← Real.norm_eq_abs]
    · have hsum := quad_rhs_hasSum_of_abs_lt_inv_six (-(m : ℝ)) (b := b) (hball hy)
      rw [zero_add]
      refine hsum.congr_fun fun j ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hfg : ∀ᶠ r in 𝓝 (0 : ℝ), f r = g r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 6 by norm_num)] with r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    have hr1 : |r| < 1 := hr.trans (by norm_num)
    exact quad_neg_natCast_of_abs_lt hb m hr1
      (abs_four_mul_div_one_add_sq_lt_one_of_abs_lt_inv_six hr)
  have hpeq : p₁ = p₂ :=
    hp₁.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hp₂.hasFPowerSeriesAt hfg
  have hkeq := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p k (fun _ ↦ (1 : ℝ))) hpeq
  simpa only [p₁, p₂, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
    mul_one] using hkeq

private lemma quad_of_abs_lt_inv_six (a : ℝ) {b r : ℝ} (hb : 0 < b) (hr : |r| < 1 / 6) :
    (1 + r) ^ (-2 * a) * ordinaryHypergeometric a b (2 * b) (4 * r / (1 + r) ^ 2) =
      ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (r ^ 2) := by
  have h1 := quad_lhs_hasSum_of_abs_lt_inv_six a b hr
  have h2 := quad_rhs_hasSum_of_abs_lt_inv_six a (b := b) hr
  have hcongr : (fun k : ℕ ↦ (quadLhsCoeffPoly b k).eval a * r ^ k) =
      fun k : ℕ ↦ (quadRhsCoeffPoly b k).eval a * r ^ k := by
    ext k; rw [quadCoeffPoly_eq hb k]
  rw [hcongr] at h1
  exact h1.unique h2

private lemma analyticAt_rpow_const_of_pos {c x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun t : ℝ ↦ t ^ c) x := by
  have h1 : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (Real.log t * c)) x :=
    AnalyticAt.comp (g := Real.exp) (f := fun t : ℝ ↦ Real.log t * c)
      (analyticAt_rexp (x := Real.log x * c))
      ((analyticAt_log hx).mul (analyticAt_const (v := c)))
  refine h1.congr ?_
  filter_upwards [IsOpen.mem_nhds isOpen_Ioi hx] with t ht
  exact (Real.rpow_def_of_pos ht c).symm

/-- **Gauss's quadratic hypergeometric transformation**: for real parameters `a, b, r` with `0 < b`,
`|r| < 1`, and `|4 * r / (1 + r) ^ 2| < 1` (equivalently `-3 + 2 * √2 < r < 1`),
`(1 + r) ^ (-2 * a) * ₂F₁(a, b; 2 * b; 4 * r / (1 + r) ^ 2) =`
`₂F₁(a, a - b + 1 / 2; b + 1 / 2; r ^ 2)`. -/
theorem one_add_rpow_mul_ordinaryHypergeometric_quadratic (a : ℝ) {b r : ℝ} (hb : 0 < b)
    (hr : |r| < 1) (hq : |4 * r / (1 + r) ^ 2| < 1) :
    (1 + r) ^ (-2 * a) * ordinaryHypergeometric a b (2 * b) (4 * r / (1 + r) ^ 2) =
      ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (r ^ 2) := by
  let U : Set ℝ := Ioo (-3 + 2 * √2) 1
  have h2sqrt : 2 * √2 < 3 := by
    have hsq : (2 * √2) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h0U : (0 : ℝ) ∈ U := ⟨by linarith, by norm_num⟩
  have hrU : r ∈ U := ⟨(abs_four_mul_div_one_add_sq_lt_one_iff hr).mp hq, (abs_lt.mp hr).2⟩
  have hU_abs : ∀ t ∈ U, |t| < 1 := by
    intro t ht
    have hlo : -1 < -3 + 2 * √2 := by
      have hsq : (2 : ℝ) ^ 2 < (2 * √2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ (-2 * a) *
    ordinaryHypergeometric a b (2 * b) (4 * t / (1 + t) ^ 2)
  let g : ℝ → ℝ := fun t ↦
    ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (t ^ 2)
  have hf : AnalyticOnNhd ℝ f U := by
    intro t ht
    have ht1 : |t| < 1 := hU_abs t ht
    have h1t : 0 < 1 + t := by linarith [(abs_lt.mp ht1).1]
    have hqt : |4 * t / (1 + t) ^ 2| < 1 :=
      (abs_four_mul_div_one_add_sq_lt_one_iff ht1).mpr ht.1
    have hpow : AnalyticAt ℝ (fun u : ℝ ↦ (1 + u) ^ (-2 * a)) t :=
      (analyticAt_rpow_const_of_pos (c := -2 * a) h1t).comp (analyticAt_const.add analyticAt_id)
    have harg : AnalyticAt ℝ (fun u : ℝ ↦ 4 * u / (1 + u) ^ 2) t :=
      (analyticAt_const.mul analyticAt_id).div
        ((analyticAt_const.add analyticAt_id).pow 2) (sq_pos_of_pos h1t).ne'
    have hhg : AnalyticAt ℝ (ordinaryHypergeometric a b (2 * b) : ℝ → ℝ) (4 * t / (1 + t) ^ 2) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b (2 * b) _
        (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hqt)
    exact hpow.mul (AnalyticAt.comp (g := ordinaryHypergeometric a b (2 * b))
      (f := fun u : ℝ ↦ 4 * u / (1 + u) ^ 2) hhg harg)
  have hg : AnalyticOnNhd ℝ g U := by
    intro t ht
    have ht1 : |t| < 1 := hU_abs t ht
    have ht2 : |t ^ 2| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg t) ht1 two_ne_zero
    have hhg : AnalyticAt ℝ
        (ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) : ℝ → ℝ) (t ^ 2) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a (a - b + 1 / 2) (b + 1 / 2) _
        (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact ht2)
    exact AnalyticAt.comp (g := ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2))
      (f := fun u : ℝ ↦ u ^ 2) hhg ((analyticAt_id (𝕜 := ℝ)).pow 2)
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), f t = g t := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 6 by norm_num))] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact quad_of_abs_lt_inv_six a hb ht
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Ioo h0U hfreq hrU

/-- Interval form of Gauss's quadratic hypergeometric transformation on `Set.Ioo (-3 + 2 * √2) 1`.
-/
theorem one_add_rpow_mul_ordinaryHypergeometric_quadratic_of_mem_Ioo (a : ℝ) {b r : ℝ} (hb : 0 < b)
    (hr : r ∈ Ioo (-3 + 2 * √2) 1) :
    (1 + r) ^ (-2 * a) * ordinaryHypergeometric a b (2 * b) (4 * r / (1 + r) ^ 2) =
      ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (r ^ 2) := by
  have hr1 : |r| < 1 := by
    have hlo : -1 < -3 + 2 * √2 := by
      have hsq : (2 : ℝ) ^ 2 < (2 * √2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
  exact one_add_rpow_mul_ordinaryHypergeometric_quadratic a hb hr1
    ((abs_four_mul_div_one_add_sq_lt_one_iff hr1).mpr hr.1)

/-- Nonnegative-radius specialization of Gauss's quadratic transformation for `r ∈ Set.Ico 0 1`,
where `0 ≤ 4 * r / (1 + r) ^ 2 < 1` automatically holds. -/
theorem one_add_rpow_mul_ordinaryHypergeometric_quadratic_of_nonneg (a : ℝ) {b r : ℝ} (hb : 0 < b)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 + r) ^ (-2 * a) * ordinaryHypergeometric a b (2 * b) (4 * r / (1 + r) ^ 2) =
      ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (r ^ 2) :=
  one_add_rpow_mul_ordinaryHypergeometric_quadratic a hb
    (by rw [abs_of_nonneg hr0]; exact hr1)
    (abs_four_mul_div_one_add_sq_lt_one_of_nonneg hr0 hr1)

/-- Sharpness of the quadratic convergence condition `|4 * r / (1 + r) ^ 2| < 1`
(`-3 + 2 * √2 < r`): at `a = 1`, `b = 1 / 2`, and `r = -1 / 2` (which satisfies `|r| < 1` but
`4 * r / (1 + r) ^ 2 = -8`), the left-hand hypergeometric series diverges (`tsum = 0`) while the
right-hand side equals `4 / 3 ≠ 0`. -/
theorem one_add_rpow_mul_ordinaryHypergeometric_quadratic_sharp_neg_half :
    |(-1 / 2 : ℝ)| < 1 ∧
      ¬ |4 * (-1 / 2 : ℝ) / (1 + (-1 / 2 : ℝ)) ^ 2| < 1 ∧
      (1 + (-1 / 2 : ℝ)) ^ (-2 * (1 : ℝ)) *
          ordinaryHypergeometric (1 : ℝ) (1 / 2) (2 * (1 / 2))
            (4 * (-1 / 2 : ℝ) / (1 + (-1 / 2 : ℝ)) ^ 2) = 0 ∧
      ordinaryHypergeometric (1 : ℝ) (1 - 1 / 2 + 1 / 2) (1 / 2 + 1 / 2) ((-1 / 2 : ℝ) ^ 2) =
        4 / 3 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have harg : 4 * (-1 / 2 : ℝ) / (1 + (-1 / 2 : ℝ)) ^ 2 = -8 := by norm_num
    rw [harg, show (2 * (1 / 2 : ℝ)) = 1 by norm_num]
    have hnot : ¬ Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 / 2) 1 n * (-8 : ℝ) ^ n) := by
      intro hsum
      have htend : Tendsto (fun n : ℕ ↦
          ‖ordinaryHypergeometricCoefficient (1 : ℝ) (1 / 2) 1 n * (-8 : ℝ) ^ n‖)
          cofinite (𝓝 0) := by
        simpa only [norm_zero] using hsum.tendsto_cofinite_zero.norm
      have hge : ∀ n : ℕ, 1 ≤ ‖ordinaryHypergeometricCoefficient (1 : ℝ) (1 / 2) 1 n *
          (-8 : ℝ) ^ n‖ := by
        intro n
        have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by simp
        have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hcoeff : ordinaryHypergeometricCoefficient (1 : ℝ) (1 / 2) 1 n =
            (ascPochhammer ℝ n).eval (1 / 2) / (n ! : ℝ) := by
          simp only [ordinaryHypergeometricCoefficient, h1]
          field_simp [hfac_ne]
        rw [hcoeff, norm_mul, norm_pow, Real.norm_eq_abs, abs_div,
          abs_of_pos (ascPochhammer_eval_pos_of_pos (by norm_num) n),
          abs_of_pos (Nat.cast_pos.mpr n.factorial_pos), Real.norm_eq_abs, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have hbound : (n ! : ℝ) ≤ (ascPochhammer ℝ n).eval (1 / 2) * (8 : ℝ) ^ n := by
          clear h1 hfac_ne hcoeff
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval, pow_succ]
            have hstep : ((n + 1 : ℕ) : ℝ) ≤ ((1 / 2 : ℝ) + n) * 8 := by push_cast; linarith
            calc ((n + 1 : ℕ) : ℝ) * (n ! : ℝ)
                ≤ (((1 / 2 : ℝ) + n) * 8) * ((ascPochhammer ℝ n).eval (1 / 2) * 8 ^ n) :=
                  mul_le_mul hstep ih (by positivity) (by positivity)
              _ = _ := by ring
        rw [div_mul_eq_mul_div, one_le_div (Nat.cast_pos.mpr n.factorial_pos)]
        exact hbound
      have hle : (1 : ℝ) ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds htend hge
      linarith
    have hzero : ordinaryHypergeometric (1 : ℝ) (1 / 2) 1 (-8 : ℝ) = 0 := by
      rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
      exact tsum_eq_zero_of_not_summable (by simpa [ordinaryHypergeometricCoefficient, smul_eq_mul]
        using hnot)
    rw [hzero, mul_zero]
  · have harg : (1 - 1 / 2 + 1 / 2 : ℝ) = 1 ∧ (1 / 2 + 1 / 2 : ℝ) = 1 ∧
        ((-1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    rw [harg.1, harg.2.1, harg.2.2]
    have hsum := hasSum_ordinaryHypergeometric (1 : ℝ) 1 1 (z := (1 / 4 : ℝ)) (by norm_num)
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) (4 / 3) := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)
      rwa [show (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num] at h
    refine hsum.unique (hgeom.congr_fun fun n ↦ ?_)
    have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    field_simp [hfac_ne]

end Real

end
