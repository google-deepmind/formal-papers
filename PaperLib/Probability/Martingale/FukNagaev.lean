module

public import PaperLib.Probability.Martingale.DzhaparidzeVanZanten

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Martingale Fuk–Nagaev Concentration Inequality

This module establishes the martingale Fuk–Nagaev concentration inequality for exponents $p \ge 2$,
following Fan–Grama–Liu (2017, Corollary 2.5):

1. **Elementary scalar exponential inequalities**: for $p \ge 2$, $l > 0$, $y > 0$, and $t \le y$,
   quadratic control $\exp(l t) \le 1 + l t + K_p l^2 t^2$ with
   $K_p = (e^p - 1 - p) / p^2 \le e^p / 4$ on $\{l t \le p\}$, and $p$-th power control
   $\exp(l t) \le (\exp(l y) / y^p) t^p$ on $\{p / l \le t \le y\}$.
2. **Martingale Fuk–Nagaev inequalities**: one-sided upper-tail bounds
   `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_le_fukNagaev` (deterministic
   a.e. conditional variance and $p$-th moment bounds) and
   `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_le_fukNagaev_essSup`
   (`MeasureTheory.essSup` form), together with lower-tail and two-sided corollaries.
3. **Non-vacuity and sharpness witnesses**: a nontrivial skewed Bernoulli witness on `Bool` with
   strictly positive tail probability bounded strictly below $1$, and sharpness counterexamples
   demonstrating failure when conditional centering or the $p$-th moment tail bound is dropped.

## Main declarations

* `MeasureTheory.exp_sub_one_sub_le_quadConst_mul_sq`,
  `MeasureTheory.quadConst_le_exp_div_four`,
  `MeasureTheory.quadConst_le_exp_div_five`,
  `MeasureTheory.exp_mul_le_one_add_mul_add_quadConst`,
  `MeasureTheory.exp_mul_le_exp_mul_div_rpow_mul_rpow`,
  `MeasureTheory.exp_mul_le_trunc_fukNagaev`: scalar exponential majorants for $p \ge 2$.
* `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_le_fukNagaev`,
  `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_le_fukNagaev_essSup`,
  `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_le_neg_le_fukNagaev`,
  `MeasureTheory.IsMartingaleDifference.measureReal_abs_martingaleSum_ge_le_fukNagaev`:
  martingale Fuk–Nagaev tail inequalities for $p \ge 2$.
* `MeasureTheory.exists_nontrivial_fukNagaev_bool`,
  `MeasureTheory.exists_not_isMartingaleDifference_fukNagaev_fails_bool`,
  `MeasureTheory.exists_fukNagaev_without_moment_term_fails_bool`: non-vacuity and sharpness
  witnesses on `Bool`.

## References

* Yuchen Fang, Javad Lavaei, Sen Na, *High Probability Complexity Bounds of Trust-Region
  Stochastic Sequential Quadratic Programming with Heavy-Tailed Noise*, arXiv:2503.19091 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Real Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Elementary scalar exponential inequalities for p ≥ 2 -/

section ScalarExponential

private lemma exp_two_lt : rexp 2 < 7.4 := by
  have h1 : rexp 1 < 2.7182818286 := Real.exp_one_lt_d9
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith [exp_pos 1]

private lemma exp_two_gt : (7.38 : ℝ) < rexp 2 := by
  have h1 : (2.718 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith [exp_pos 1]

private lemma exp_le_of_nonneg_le_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rexp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 4 := by
  have hb := Real.exp_bound (x := x) (by rwa [abs_of_nonneg hx0]) (n := 3) (by norm_num)
  rw [abs_of_nonneg hx0] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num [Nat.factorial_succ] at hb; nlinarith [(abs_sub_le_iff.mp hb).1, pow_nonneg hx0 3]

private lemma exp_le_of_nonneg_le_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rexp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 19 := by
  have hb := Real.exp_bound (x := x) (by rwa [abs_of_nonneg hx0]) (n := 4) (by norm_num)
  rw [abs_of_nonneg hx0] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num [Nat.factorial_succ] at hb; nlinarith [(abs_sub_le_iff.mp hb).1, pow_nonneg hx0 4]

private lemma exp_ge_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ rexp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [Nat.factorial_succ] at h; linarith

private lemma exp_neg_le_div {x : ℝ} (hx : 0 ≤ x) : rexp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  rw [exp_neg, one_div]; exact inv_anti₀ (by positivity) (exp_ge_one_add_of_nonneg hx)

private lemma one_sub_le_exp_neg (a : ℝ) :
    1 - a ≤ rexp (-a) := by linarith [add_one_le_exp (-a)]

/-- For every `p ≥ 2` and `u ≤ p`,
`Real.exp u - 1 - u ≤ ((Real.exp p - 1 - p) / p ^ 2) * u ^ 2`. -/
theorem exp_sub_one_sub_le_quadConst_mul_sq {p u : ℝ} (hp : 2 ≤ p) (hu : u ≤ p) :
    rexp u - 1 - u ≤ ((rexp p - 1 - p) / p ^ 2) * u ^ 2 := by
  have hp_pos : 0 < p := by linarith
  have hK_ge : (1 / 2 : ℝ) ≤ (rexp p - 1 - p) / p ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hp_pos)]; linarith [exp_ge_one_add_of_nonneg hp_pos.le]
  rcases le_or_gt u 0 with hu0 | hu_pos
  · linarith [Real.exp_le_one_add_add_sq_div_two_of_nonpos hu0,
      mul_le_mul_of_nonneg_right hK_ge (sq_nonneg u)]
  · have hs : ∀ x : ℝ, 0 < x →
        HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial (n + 2) : ℝ)) ((rexp x - 1 - x) / x ^ 2) :=
      fun x hx ↦ by
        have hexp : HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (rexp x) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
        have h2 : HasSum (fun n : ℕ ↦ x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
            (rexp x - 1 - x) := by
          simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hexp
        refine (h2.div_const (x ^ 2)).congr_fun fun n ↦ ?_; rw [pow_add]; field_simp [hx.ne']
    exact (div_le_iff₀ (sq_pos_of_pos hu_pos)).mp <| hasSum_le
      (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_pos.le hu n) (by positivity))
      (hs u hu_pos) (hs p hp_pos)

/-- Upper bound `(Real.exp p - 1 - p) / p ^ 2 ≤ Real.exp p / 4` for `2 ≤ p`. -/
theorem quadConst_le_exp_div_four {p : ℝ} (hp : 2 ≤ p) :
    (rexp p - 1 - p) / p ^ 2 ≤ rexp p / 4 := by
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
    (div_le_div_of_nonneg_left (exp_pos p).le (by norm_num) hp2)

/-- Tighter upper bound `(Real.exp p - 1 - p) / p ^ 2 ≤ Real.exp p / 5` for `2 ≤ p`. -/
theorem quadConst_le_exp_div_five {p : ℝ} (hp : 2 ≤ p) :
    (rexp p - 1 - p) / p ^ 2 ≤ rexp p / 5 := by
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)]
  rcases le_or_gt p (9 / 4 : ℝ) with hple | hpgt
  · have hbd : rexp (1 / 4 : ℝ) ≤ 1.35 :=
      (exp_le_of_nonneg_le_three (by norm_num) (by norm_num)).trans (by norm_num)
    have hexp_le : rexp p ≤ 10 := calc
      rexp p ≤ rexp (9 / 4 : ℝ) := exp_le_exp.mpr hple
      _ = rexp 2 * rexp (1 / 4 : ℝ) := by rw [← exp_add]; norm_num
      _ ≤ 7.4 * 1.35 := mul_le_mul exp_two_lt.le hbd (exp_pos _).le (by norm_num)
      _ ≤ 10 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 4 ≤ p ^ 2) (exp_pos p).le]
  · nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 5 ≤ p ^ 2) (exp_pos p).le]

/-- For `p ≥ 2`, `l > 0`, and `t` with `l * t ≤ p`,
`Real.exp (l * t) ≤ 1 + l * t + ((Real.exp p - 1 - p) / p ^ 2) * l ^ 2 * t ^ 2`. -/
theorem exp_mul_le_one_add_mul_add_quadConst {p l t : ℝ} (hp : 2 ≤ p) (hlt : l * t ≤ p) :
    rexp (l * t) ≤ 1 + l * t + ((rexp p - 1 - p) / p ^ 2) * l ^ 2 * t ^ 2 := by
  have h := exp_sub_one_sub_le_quadConst_mul_sq hp hlt
  linarith [show ((rexp p - 1 - p) / p ^ 2) * (l * t) ^ 2 =
    ((rexp p - 1 - p) / p ^ 2) * l ^ 2 * t ^ 2 by ring]

/-- For `p > 0`, `l > 0`, `y > 0`, and `p / l ≤ t ≤ y`,
`Real.exp (l * t) ≤ (Real.exp (l * y) / y ^ p) * t ^ p`. -/
theorem exp_mul_le_exp_mul_div_rpow_mul_rpow {p l y t : ℝ} (hp : 0 < p) (hl : 0 < l)
    (hpt : p / l ≤ t) (hty : t ≤ y) :
    rexp (l * t) ≤ (rexp (l * y) / y ^ p) * t ^ p := by
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hp hl) hpt
  have hy_pos : 0 < y := lt_of_lt_of_le ht_pos hty
  let g : ℝ → ℝ := fun s ↦ l * s - p * Real.log s
  have hg_deriv : ∀ s ∈ Set.Icc (p / l) y, HasDerivAt g (l - p / s) s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hp hl) hs.1
    rw [show l - p / s = l * 1 - p * s⁻¹ by rw [mul_one, div_eq_mul_inv]]
    exact ((hasDerivAt_id s).const_mul l).sub ((hasDerivAt_log hs_pos.ne').const_mul p)
  have hg_mono : MonotoneOn g (Set.Icc (p / l) y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (p / l) y)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' := interior_subset hs
    rw [(hg_deriv s hs').deriv, sub_nonneg, div_le_iff₀ (lt_of_lt_of_le (div_pos hp hl) hs'.1)]
    nlinarith [(div_le_iff₀ hl).mp hs'.1]
  have hexp := exp_le_exp.mpr (hg_mono ⟨hpt, hty⟩ ⟨hpt.trans hty, le_rfl⟩ hty)
  have hpt_rw : ∀ s : ℝ, 0 < s → rexp (l * s - p * Real.log s) = rexp (l * s) / s ^ p :=
    fun s hs ↦ by rw [exp_sub, rpow_def_of_pos hs, mul_comm p (Real.log s)]
  rw [hpt_rw t ht_pos, hpt_rw y hy_pos, div_le_iff₀ (rpow_pos_of_pos ht_pos p)] at hexp
  simpa [div_mul_eq_mul_div] using hexp

/-- Combined pointwise exponential bound for `p ≥ 2`, `l > 0`, `y > 0`, and all `t ≤ y`:
`Real.exp (l * t) ≤ 1 + l * t + K_p * l ^ 2 * t ^ 2 + r`, where
`r = if l * y ≤ p then 0 else (Real.exp (l * y) / y ^ p) * |t| ^ p`. -/
theorem exp_mul_le_trunc_fukNagaev {p l y t : ℝ} (hp : 2 ≤ p) (hl : 0 < l) (hy : 0 < y)
    (hty : t ≤ y) :
    rexp (l * t) ≤ 1 + l * t + ((rexp p - 1 - p) / p ^ 2) * l ^ 2 * t ^ 2 +
      if l * y ≤ p then 0 else (rexp (l * y) / y ^ p) * |t| ^ p := by
  have hK_nn : 0 ≤ (rexp p - 1 - p) / p ^ 2 :=
    div_nonneg (by linarith [add_one_le_exp p]) (sq_nonneg p)
  by_cases hly : l * y ≤ p
  · simp only [hly, ↓reduceIte, add_zero]
    exact exp_mul_le_one_add_mul_add_quadConst hp ((mul_le_mul_of_nonneg_left hty hl.le).trans hly)
  · simp only [hly, ↓reduceIte]
    by_cases hlt : l * t ≤ p
    · linarith [exp_mul_le_one_add_mul_add_quadConst hp hlt,
        (by positivity : 0 ≤ (rexp (l * y) / y ^ p) * |t| ^ p)]
    · push Not at hlt
      have hpt : p / l ≤ t := (div_le_iff₀ hl).mpr (by linarith)
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by linarith) hl) hpt
      have h1 := exp_mul_le_exp_mul_div_rpow_mul_rpow (by linarith) hl hpt hty
      rw [abs_of_pos ht_pos]
      linarith [mul_nonneg hl.le ht_pos.le,
        mul_nonneg (mul_nonneg hK_nn (sq_nonneg l)) (sq_nonneg t)]

end ScalarExponential

/-! ### Real optimization lemma for Fuk–Nagaev constants -/

section Optimization

private lemma quadConst_pos {p : ℝ} (hp : 2 ≤ p) : 0 < (rexp p - 1 - p) / p ^ 2 :=
  div_pos (by nlinarith [exp_ge_one_add_of_nonneg (by linarith : 0 ≤ p)])
    (sq_pos_of_pos (by linarith))

private lemma quadConst_factor_ge_25 {p : ℝ} (hp : 2 ≤ p) :
    25 * (4 * ((rexp p - 1 - p) / p ^ 2)) ≤ (p + 2) ^ 2 * rexp p := by
  rw [show 25 * (4 * ((rexp p - 1 - p) / p ^ 2)) = 100 * (rexp p - 1 - p) / p ^ 2 by ring,
    div_le_iff₀ (sq_pos_of_pos (by linarith)),
    show (p + 2) ^ 2 * rexp p * p ^ 2 = p ^ 2 * (p + 2) ^ 2 * rexp p by ring]
  rcases le_or_gt p (43 / 20 : ℝ) with h1 | h1
  · have hpp : 64 ≤ p ^ 2 * (p + 2) ^ 2 := by nlinarith [show 4 ≤ p ^ 2 by nlinarith]
    have hbd_sub : rexp (p - 2) ≤ 1 + 1.1 * (p - 2) := by
      have hb := exp_le_of_nonneg_le_three (x := p - 2) (by linarith) (by linarith)
      have hsq : (p - 2) ^ 2 ≤ (3 / 20) * (p - 2) := by nlinarith
      have hcu : (p - 2) ^ 3 ≤ (3 / 20) ^ 2 * (p - 2) := by nlinarith [sq_nonneg (p - 2)]
      linarith
    have hexp_p : rexp p ≤ 7.4 * (1 + 1.1 * (p - 2)) := by
      conv_lhs => rw [show p = 2 + (p - 2) by ring, exp_add]
      exact mul_le_mul exp_two_lt.le hbd_sub (exp_pos _).le (by norm_num)
    exact (by nlinarith : 100 * (rexp p - 1 - p) ≤ 64 * rexp p).trans
      (mul_le_mul_of_nonneg_right hpp (exp_pos p).le)
  · rcases le_or_gt p (58 / 25 : ℝ) with h2 | h2
    · have hpp : (79.6 : ℝ) ≤ p ^ 2 * (p + 2) ^ 2 := by
        nlinarith [show (46225 / 10000 : ℝ) ≤ p ^ 2 by nlinarith,
          show (172225 / 10000 : ℝ) ≤ (p + 2) ^ 2 by nlinarith]
      have hbd : rexp (8 / 25 : ℝ) ≤ 1.45 :=
        (exp_le_of_nonneg_le_four (by norm_num) (by norm_num)).trans (by norm_num)
      have hexp_le : rexp p ≤ 11 := calc
        rexp p ≤ rexp (58 / 25 : ℝ) := exp_le_exp.mpr h2
        _ = rexp 2 * rexp (8 / 25 : ℝ) := by rw [← exp_add]; norm_num
        _ ≤ 7.4 * 1.45 := mul_le_mul exp_two_lt.le hbd (exp_pos _).le (by norm_num)
        _ ≤ 11 := by norm_num
      exact (by linarith : 100 * (rexp p - 1 - p) ≤ 79.6 * rexp p).trans
        (mul_le_mul_of_nonneg_right hpp (exp_pos p).le)
    · have hpp : 100 ≤ p ^ 2 * (p + 2) ^ 2 := by
        nlinarith [show (53824 / 10000 : ℝ) ≤ p ^ 2 by nlinarith,
          show (186624 / 10000 : ℝ) ≤ (p + 2) ^ 2 by nlinarith]
      exact (by linarith : 100 * (rexp p - 1 - p) ≤ 100 * rexp p).trans
        (mul_le_mul_of_nonneg_right hpp (exp_pos p).le)

private lemma two_mul_V_ge {p v : ℝ} (hp : 2 ≤ p) (hv : 0 ≤ v) :
    max (50 : ℝ) (2 * (p + 2) ^ 2) * ((rexp p - 1 - p) / p ^ 2) * v ≤
      2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v) := by
  set K := (rexp p - 1 - p) / p ^ 2
  have h1 : 50 * K ≤ (1 / 2 : ℝ) * (p + 2) ^ 2 * rexp p := by linarith [quadConst_factor_ge_25 hp]
  have h2 : 2 * (p + 2) ^ 2 * K ≤ (1 / 2 : ℝ) * (p + 2) ^ 2 * rexp p := by
    nlinarith [quadConst_le_exp_div_four hp, sq_nonneg (p + 2)]
  have hmax : max (50 : ℝ) (2 * (p + 2) ^ 2) * K ≤ (1 / 2 : ℝ) * (p + 2) ^ 2 * rexp p := by
    rcases le_total (50 : ℝ) (2 * (p + 2) ^ 2) with h | h <;>
      [rw [max_eq_right h]; rw [max_eq_left h]] <;> assumption
  calc max (50 : ℝ) (2 * (p + 2) ^ 2) * K * v
      ≤ (1 / 2 : ℝ) * (p + 2) ^ 2 * rexp p * v := mul_le_mul_of_nonneg_right hmax hv
    _ = 2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v) := by ring

private lemma mul_log_one_add_inv_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * Real.log (1 + 1 / a) ≤ b * Real.log (1 + 1 / b) := by
  let g : ℝ → ℝ := fun u ↦ u * Real.log (1 + 1 / u)
  have hg_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt g (Real.log (1 + 1 / u) - 1 / (u + 1)) u :=
    fun u hu ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have hinv : HasDerivAt (fun s : ℝ ↦ 1 + 1 / s) (-(u ^ 2)⁻¹) u := by
        convert ((hasDerivAt_id u).fun_inv hu_pos.ne').const_add (1 : ℝ) using 1
        · ext s; simp [one_div]
        · simp [neg_div]
      rw [show Real.log (1 + 1 / u) - 1 / (u + 1) =
          1 * Real.log (1 + 1 / u) + u * (-(u ^ 2)⁻¹ / (1 + 1 / u)) by
        field_simp [hu_pos.ne', show (u + 1 : ℝ) ≠ 0 by linarith]; ring]
      exact (hasDerivAt_id u).mul (hinv.log (by positivity))
  refine (monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      exact (hg_deriv u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hg_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
      have hu_pos : 0 < u := lt_trans ha hu.1
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 1 / u)
      have hrew : 1 - (1 + 1 / u)⁻¹ = 1 / (u + 1) := by
        field_simp [hu_pos.ne', show (u + 1 : ℝ) ≠ 0 by linarith]; ring
      linarith)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma one_add_div_rpow_ge {a p : ℝ} (ha : 0 < a) (hp : a ≤ p) :
    (1 + 1 / a) ^ a ≤ (1 + 1 / p) ^ p := by
  have hp_pos : 0 < p := ha.trans_le hp
  rw [rpow_def_of_pos (by positivity), rpow_def_of_pos (by positivity), exp_le_exp,
    mul_comm _ a, mul_comm _ p]
  exact mul_log_one_add_inv_mono ha hp

private lemma one_add_two_div_rpow_ge_four {p : ℝ} (hp : 2 ≤ p) : (4 : ℝ) ≤ (1 + 2 / p) ^ p := by
  have hp_pos : 0 < p := by linarith
  have h1 : (2 : ℝ) ≤ (1 + 1 / (p / 2)) ^ (p / 2) :=
    (show (2 : ℝ) = (1 + 1 / 1 : ℝ) ^ (1 : ℝ) by norm_num).trans_le
      (one_add_div_rpow_ge zero_lt_one (by linarith))
  rw [show (1 + 1 / (p / 2) : ℝ) = 1 + 2 / p by field_simp [hp_pos.ne']] at h1
  calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
    _ ≤ ((1 + 2 / p) ^ (p / 2)) ^ (2 : ℝ) := rpow_le_rpow (by norm_num) h1 (by norm_num)
    _ = (1 + 2 / p) ^ p := by rw [← rpow_mul (by positivity), show p / 2 * 2 = p by ring]

private lemma one_add_two_div_rpow_lt_exp_two {p : ℝ} (hp : 0 < p) : (1 + 2 / p) ^ p < rexp 2 := by
  rw [rpow_def_of_pos (by positivity), exp_lt_exp]
  have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 2 / p)
    (by linarith [div_pos zero_lt_two hp] : (1 + 2 / p : ℝ) ≠ 1)
  have : p * Real.log (1 + 2 / p) < p * (2 / p) := mul_lt_mul_of_pos_left (by linarith) hp
  linarith [show p * (2 / p) = 2 by field_simp [hp.ne']]

private lemma quad_concavity_min {a b u M : ℝ} (hau : a ≤ u) (hub : u ≤ b) :
    min (a * (M - a)) (b * (M - b)) ≤ u * (M - u) := by
  have h : 0 ≤ (u - a) * (b - u) := mul_nonneg (sub_nonneg.mpr hau) (sub_nonneg.mpr hub)
  rcases le_or_gt (a * (M - a)) (b * (M - b)) with hle | hgt
  · rw [min_eq_left hle]; rcases eq_or_lt_of_le hau with rfl | _ <;> [rfl; nlinarith]
  · rw [min_eq_right hgt.le]; rcases eq_or_lt_of_le hub with rfl | _ <;> [rfl; nlinarith]

private lemma exp_half_gt : (1.645 : ℝ) < rexp (1 / 2 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [Nat.factorial_succ] at h; linarith

private lemma exp_neg_one_lt_037 : rexp (-1 : ℝ) < 0.37 := by
  have he : (2.718 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
  rw [exp_neg, inv_eq_one_div, div_lt_iff₀ (exp_pos 1)]; linarith

private lemma exp_neg_div_50_ge {l1 u a c : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (hc : l1 ^ 2 ≤ 50 * a * c) : 1 - c ≤ rexp (-(l1 ^ 2 / (50 * u))) := by
  have h1 : l1 ^ 2 / (50 * u) ≤ l1 ^ 2 / (50 * a) :=
    div_le_div_of_nonneg_left (sq_nonneg l1) (by positivity) (by linarith)
  have h2 : l1 ^ 2 / (50 * a) ≤ c := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (one_sub_le_exp_neg c).trans (exp_le_exp.mpr (by linarith))

private lemma case_y_one_l2 {p v w l1 l2 : ℝ} (hp : 2 ≤ p) (hv : 0 < v) (hw : 0 < w)
    (hl1_eq : l1 = Real.log (1 / w))
    (hl2_eq : l2 = 1 / (2 * ((rexp p - 1 - p) / p ^ 2) * v))
    (hl2_le : l2 ≤ l1) :
    w + rexp (-l2 + ((rexp p - 1 - p) / p ^ 2) * l2 ^ 2 * v +
        (if l2 ≤ p then 0 else rexp l2 * w)) ≤
      rexp (-1 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v))) + (1 + 2 / p) ^ p * w := by
  set K := (rexp p - 1 - p) / p ^ 2; set V := (1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v
  have hK_pos : 0 < K := quadConst_pos hp
  have hl2_pos : 0 < l2 := by rw [hl2_eq]; positivity
  have h2V : 50 * K * v ≤ 2 * V :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left 50 _) hK_pos.le)
      hv.le).trans (two_mul_V_ge hp hv.le)
  have hquad : -l2 + K * l2 ^ 2 * v = -(l2 / 2) := by
    rw [hl2_eq]; field_simp [hK_pos.ne', hv.ne']; ring
  have h_inv2V : -(l2 / 25) ≤ -1 / (2 * V) := by
    have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity) h2V
    have h2 : 1 / (50 * K * v) = l2 / 25 := by rw [hl2_eq]; field_simp [hK_pos.ne', hv.ne']; ring
    rw [neg_div]; linarith
  have hw_le_C : w ≤ (1 + 2 / p) ^ p * w :=
    le_mul_of_one_le_left hw.le (by linarith [one_add_two_div_rpow_ge_four hp])
  by_cases hl2_p : l2 ≤ p
  · simp only [hl2_p, ↓reduceIte, add_zero]; rw [hquad]
    linarith [exp_le_exp.mpr (by linarith : -(l2 / 2) ≤ -1 / (2 * V))]
  · simp only [hl2_p, ↓reduceIte]; push Not at hl2_p; rw [hquad]
    have hw_exp : w = rexp (-l1) := by rw [hl1_eq, one_div, Real.log_inv, neg_neg, exp_log hw]
    rw [show rexp l2 * w = rexp (l2 - l1) by rw [hw_exp, ← exp_add, sub_eq_add_neg]]
    have hexp_le1 : rexp (l2 - l1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    rcases le_or_gt (50 / 23 : ℝ) l2 with hl2_ge | hl2_lt
    · linarith [exp_le_exp.mpr (by linarith : -(l2 / 2) + rexp (l2 - l1) ≤ -1 / (2 * V))]
    · rcases le_or_gt (5 / 2 : ℝ) l1 with hl1_ge | hl1_lt
      · have hsub : rexp (l2 - l1) ≤ 4 / 5 :=
          (exp_le_exp.mpr (by linarith : l2 - l1 ≤ -(1 / 4 : ℝ))).trans
            ((exp_neg_le_div (by norm_num)).trans (by norm_num))
        linarith [exp_le_exp.mpr (by linarith : -(l2 / 2) + rexp (l2 - l1) ≤ -1 / (2 * V))]
      · have h25_lt : rexp (5 / 2 : ℝ) < 13 := by
          have h12 := exp_le_of_nonneg_le_three (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, exp_add]
          nlinarith [exp_two_lt, exp_pos (1 / 2 : ℝ)]
        have hw_gt : (1 / 13 : ℝ) < w := by
          rw [hw_exp, exp_neg, inv_eq_one_div, lt_div_iff₀ (exp_pos _)]
          nlinarith [exp_lt_exp.mpr hl1_lt]
        have hCw : (3 / 13 : ℝ) ≤ ((1 + 2 / p) ^ p - 1) * w := by
          nlinarith [one_add_two_div_rpow_ge_four hp]
        have hV_lb : (1 - 2 / 23 : ℝ) ≤ rexp (-1 / (2 * V)) :=
          (one_sub_le_exp_neg (2 / 23 : ℝ)).trans (exp_le_exp.mpr (by linarith))
        have h_lhs1 : rexp (-(l2 / 2) + rexp (l2 - l1)) ≤ 1 := by rw [exp_le_one_iff]; linarith
        linarith

private lemma case_y_one_l1_gt_p {p l1 u : ℝ} (hp : 2 ≤ p) (hl1_p : p < l1) (hl1_lt : l1 < 11 / 2)
    (hu_pos : 0 < u) (hu_le : u ≤ l1 / 2) :
    rexp (-l1) * rexp (1 + u) ≤ 3 * rexp (-l1) + rexp (-(l1 ^ 2 / (50 * u))) := by
  set w := rexp (-l1); have hw_pos : 0 < w := exp_pos _
  have hl1_gt2 : 2 < l1 := by linarith
  have he1 : rexp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have exp_1_add_bd : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → u ≤ a →
      rexp 1 * (1 + a + a ^ 2 / 2 + a ^ 3 / 4) ≤ b → rexp (1 + u) ≤ b :=
    fun a b ha0 ha1 hua hb ↦ by
      have ha := exp_le_of_nonneg_le_three ha0 ha1
      have hle := (exp_le_exp.mpr (by linarith : 1 + u ≤ 1 + a)).trans_eq (exp_add 1 a)
      linarith [mul_le_mul_of_nonneg_left ha (exp_pos 1).le]
  rcases le_or_gt u (1 / 11 : ℝ) with hu1 | hu1
  · have h3 := exp_1_add_bd (1 / 11) 3 (by norm_num) (by norm_num) hu1 (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left h3 hw_pos.le, exp_pos (-(l1 ^ 2 / (50 * u)))]
  · rcases le_or_gt u (1 / 6 : ℝ) with hu2 | hu2
    · have h_sub := exp_1_add_bd (1 / 6) 3.22 (by norm_num) (by norm_num) hu2 (by nlinarith)
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg l1) (by positivity)
        (by linarith : 50 * (1 / 11 : ℝ) ≤ 50 * u)
      have hq : l1 ^ 2 / (50 * (1 / 11 : ℝ)) ≤ l1 + 1.2 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      have h54 : rexp (5 / 4 : ℝ) ≤ 3.5 := by
        have h14 := exp_le_of_nonneg_le_three (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        have hmul := mul_le_mul he1.le h14 (exp_pos _).le (by norm_num)
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, exp_add]; linarith
      have h_rhs1 : (1 / 3.5 : ℝ) ≤ rexp (-1.2 : ℝ) := by
        rw [exp_neg, inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one (exp_pos _)
          ((exp_le_exp.mpr (by norm_num)).trans h54)
      have h_rhs2 : w * rexp (-1.2) ≤ rexp (-(l1 ^ 2 / (50 * u))) := by
        rw [show w * rexp (-1.2) = rexp (-(l1 + 1.2)) by dsimp [w]; rw [← exp_add]; ring_nf,
          exp_le_exp]; linarith
      nlinarith
    · rcases le_or_gt u (1 / 3 : ℝ) with hu3 | hu3
      · have h_sub := exp_1_add_bd (1 / 3) 3.81 (by norm_num) (by norm_num) hu3 (by nlinarith)
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg l1) (by positivity)
          (by linarith : 50 * (1 / 6 : ℝ) ≤ 50 * u)
        have hq : l1 ^ 2 / (50 * (1 / 6 : ℝ)) ≤ l1 := by rw [div_le_iff₀ (by norm_num)]; nlinarith
        have h_rhs : w ≤ rexp (-(l1 ^ 2 / (50 * u))) := by dsimp [w]; rw [exp_le_exp]; linarith
        nlinarith
      · rcases le_or_gt u 1 with hu4 | hu4
        · have h_sub : rexp (1 + u) ≤ 7.4 :=
            (exp_le_exp.mpr (by linarith : 1 + u ≤ 2)).trans exp_two_lt.le
          rcases le_or_gt l1 (5 / 2 : ℝ) with hl1_a | hl1_a
          · have hw_bd : w ≤ 1 / 7.38 := by
              dsimp [w]; rw [exp_neg, inv_eq_one_div]
              exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
                (exp_two_gt.le.trans (exp_le_exp.mpr hl1_gt2.le))
            have hdiv := div_le_div_of_nonneg_left (sq_nonneg l1) (by positivity)
              (by linarith : 50 * (1 / 3 : ℝ) ≤ 50 * u)
            have hq : l1 ^ 2 / (50 * (1 / 3 : ℝ)) ≤ 3 / 8 := by
              rw [div_le_iff₀ (by norm_num)]; nlinarith
            have h2 : rexp (3 / 8 : ℝ) ≤ 1.47 :=
              (exp_le_of_nonneg_le_three (by norm_num) (by norm_num)).trans (by norm_num)
            have h3 : (0.68 : ℝ) ≤ rexp (-(3 / 8 : ℝ)) := by
              rw [exp_neg, inv_eq_one_div, le_div_iff₀ (exp_pos _)]; linarith
            have h_rhs : (0.68 : ℝ) ≤ rexp (-(l1 ^ 2 / (50 * u))) :=
              h3.trans (exp_le_exp.mpr (by linarith))
            nlinarith
          · rcases le_or_gt l1 3 with hl1_b | hl1_b
            · have h12 : (12 : ℝ) < rexp (5 / 2 : ℝ) := by
                rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, exp_add]
                nlinarith [exp_two_gt, exp_half_gt]
              have hw_bd : w ≤ 1 / 12 := by
                dsimp [w]; rw [exp_neg, inv_eq_one_div]
                exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
                  (h12.le.trans (exp_le_exp.mpr hl1_a.le))
              have h_rhs := exp_neg_div_50_ge (by norm_num : (0 : ℝ) < 1 / 3) hu3.le
                (by nlinarith : l1 ^ 2 ≤ 50 * (1 / 3 : ℝ) * (27 / 50))
              nlinarith
            · have hdiv := div_le_div_of_nonneg_left (sq_nonneg l1) (by positivity)
                (by linarith : 50 * (1 / 3 : ℝ) ≤ 50 * u)
              have hq : l1 ^ 2 / (50 * (1 / 3 : ℝ)) ≤ l1 - 3 / 2 := by
                rw [div_le_iff₀ (by norm_num)]; nlinarith
              have h_44 : (4.4 : ℝ) ≤ rexp (3 / 2 : ℝ) := by
                have he : (2.718 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
                rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, exp_add]; nlinarith [exp_half_gt]
              have h_rhs : w * 4.4 ≤ rexp (-(l1 ^ 2 / (50 * u))) := by
                calc w * 4.4 ≤ rexp (-l1) * rexp (3 / 2) := mul_le_mul_of_nonneg_left h_44 hw_pos.le
                  _ = rexp (3 / 2 - l1) := by rw [← exp_add]; ring_nf
                  _ ≤ rexp (-(l1 ^ 2 / (50 * u))) := by rw [exp_le_exp]; linarith
              nlinarith
        · have h_lhs : w * rexp (1 + u) ≤ rexp (1 - l1 / 2) := by
            dsimp [w]; rw [← exp_add, exp_le_exp]; linarith
          have hg : ∀ c : ℝ, l1 ^ 2 ≤ 50 * 1 * c → 1 - c ≤ rexp (-(l1 ^ 2 / (50 * u))) :=
            fun _ hc ↦ exp_neg_div_50_ge zero_lt_one hu4.le hc
          rcases le_or_gt l1 (5 / 2 : ℝ) with hl1_a | hl1_a
          · have h25 : rexp (5 / 2 : ℝ) < 13 := by
              have h12 := exp_le_of_nonneg_le_three (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
              rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, exp_add]
              nlinarith [exp_two_lt, exp_pos (1 / 2 : ℝ)]
            have hw_lb : (3 / 13 : ℝ) ≤ 3 * w := by
              dsimp [w]; rw [exp_neg, inv_eq_one_div, mul_one_div, le_div_iff₀ (exp_pos _)]
              nlinarith [(exp_le_exp.mpr hl1_a).trans h25.le]
            have h1_le : rexp (1 - l1 / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
            linarith [hg (1 / 8) (by nlinarith)]
          · rcases le_or_gt l1 3 with hl1_b | hl1_b
            · have h_bd : rexp (1 - l1 / 2) ≤ 4 / 5 :=
                (exp_le_exp.mpr (by linarith : 1 - l1 / 2 ≤ -(1 / 4 : ℝ))).trans
                  ((exp_neg_le_div (by norm_num)).trans (by norm_num))
              linarith [hg (9 / 50) (by nlinarith)]
            · rcases le_or_gt l1 4 with hl1_c | hl1_c
              · have h_bd : rexp (1 - l1 / 2) ≤ 2 / 3 :=
                  (exp_le_exp.mpr (by linarith : 1 - l1 / 2 ≤ -(1 / 2 : ℝ))).trans
                    ((exp_neg_le_div (by norm_num)).trans (by norm_num))
                linarith [hg (16 / 50) (by nlinarith)]
              · have h_bd : rexp (1 - l1 / 2) ≤ 0.37 :=
                  (exp_le_exp.mpr (by linarith)).trans exp_neg_one_lt_037.le
                linarith [hg (121 / 200) (by nlinarith)]

private lemma case_y_one_l1 {p v w l1 l2 : ℝ} (hp : 2 ≤ p) (hv : 0 < v) (hw : 0 < w)
    (hw_ge : (1 / 32 : ℝ) * (p / (p + 2)) ^ p ≤ w) (hw_lt : w < (p / (p + 2)) ^ p)
    (hl1_eq : l1 = Real.log (1 / w))
    (hl2_eq : l2 = 1 / (2 * ((rexp p - 1 - p) / p ^ 2) * v))
    (hl1_le : l1 ≤ l2) :
    w + rexp (-l1 + ((rexp p - 1 - p) / p ^ 2) * l1 ^ 2 * v +
        (if l1 ≤ p then 0 else rexp l1 * w)) ≤
      rexp (-1 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v))) + (1 + 2 / p) ^ p * w := by
  have hp_pos : 0 < p := by linarith
  set K := (rexp p - 1 - p) / p ^ 2; set V := (1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v
  set u := K * l1 ^ 2 * v
  have hK_pos : 0 < K := quadConst_pos hp
  have hC4 : (4 : ℝ) ≤ (1 + 2 / p) ^ p := one_add_two_div_rpow_ge_four hp
  have hB_eq : (p / (p + 2)) ^ p = ((1 + 2 / p) ^ p)⁻¹ := by
    rw [← inv_rpow (by positivity), show (1 + 2 / p)⁻¹ = p / (p + 2) by field_simp [hp_pos.ne']]
  have hw_inv_gt4 : 4 < 1 / w := by
    rw [one_div, lt_inv_comm₀ (by norm_num) hw]
    exact hw_lt.trans_le (hB_eq ▸ inv_anti₀ (by norm_num) hC4)
  have hl1_pos : 0 < l1 := by rw [hl1_eq]; exact Real.log_pos (by linarith)
  have hl1_lt : l1 < 11 / 2 := by
    have h35 : (32 : ℝ) < rexp (7 / 2 : ℝ) := by
      have he : (2.718 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (7.387 : ℝ) < rexp 1 * rexp 1 := by nlinarith [exp_pos 1]
      have h3 : (20.07 : ℝ) < rexp 1 * rexp 1 * rexp 1 := by nlinarith [exp_pos 1]
      rw [show (7 / 2 : ℝ) = 1 + 1 + 1 + 1 / 2 by norm_num, exp_add, exp_add, exp_add]
      nlinarith [exp_half_gt]
    have h1 : 1 / w ≤ 32 * (1 + 2 / p) ^ p := by
      rw [one_div, inv_le_iff_one_le_mul₀ hw]; rw [hB_eq] at hw_ge
      calc (1 : ℝ) = (1 / 32) * ((1 + 2 / p) ^ p)⁻¹ * (32 * (1 + 2 / p) ^ p) := by
            field_simp [(by positivity : (0 : ℝ) < (1 + 2 / p) ^ p)]
        _ ≤ w * (32 * (1 + 2 / p) ^ p) := mul_le_mul_of_nonneg_right hw_ge (by positivity)
        _ = 32 * (1 + 2 / p) ^ p * w := mul_comm _ _
    have h2 : 32 * (1 + 2 / p) ^ p < rexp (7 / 2 : ℝ) * rexp 2 :=
      mul_lt_mul' h35.le (one_add_two_div_rpow_lt_exp_two hp_pos) (by positivity) (by positivity)
    rw [← exp_add, show (7 / 2 : ℝ) + 2 = 11 / 2 by norm_num] at h2
    rw [hl1_eq]; exact (Real.log_lt_log (by positivity) (h1.trans_lt h2)).trans_eq (Real.log_exp _)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le : u ≤ l1 / 2 := by
    have h2 : l1 ≤ 1 / (2 * K * v) := hl1_le.trans_eq hl2_eq
    rw [le_div_iff₀ (by positivity)] at h2
    calc u = (K * l1 * v) * l1 := by dsimp [u]; ring
      _ ≤ (1 / 2) * l1 := mul_le_mul_of_nonneg_right (by linarith) hl1_pos.le
      _ = l1 / 2 := by ring
  have hexp_V : rexp (-(l1 ^ 2 / (50 * u))) ≤ rexp (-1 / (2 * V)) := by
    have h2V : 50 * K * v ≤ 2 * V :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left 50 _) hK_pos.le)
        hv.le).trans (two_mul_V_ge hp hv.le)
    have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity) h2V
    have h2 : 1 / (50 * K * v) = l1 ^ 2 / (50 * u) := by
      dsimp [u]; field_simp [hK_pos.ne', hl1_pos.ne', hv.ne']
    rw [exp_le_exp, neg_div]; linarith
  have hw_exp : w = rexp (-l1) := by rw [hl1_eq, one_div, Real.log_inv, neg_neg, exp_log hw]
  have hexp_l1w : rexp l1 * w = 1 := by rw [hw_exp, ← exp_add, add_neg_cancel, exp_zero]
  have h_Cw : 3 * w ≤ ((1 + 2 / p) ^ p - 1) * w := by nlinarith
  by_cases hl1_p : l1 ≤ p
  · simp only [hl1_p, ↓reduceIte, add_zero]
    rw [show -l1 + K * l1 ^ 2 * v = -l1 + u by rfl, exp_add, ← hw_exp]
    rcases le_or_gt u 1 with hu1 | hu1
    · have h_e : rexp u ≤ 3 := (exp_le_exp.mpr hu1).trans (by linarith [Real.exp_one_lt_d9])
      linarith [mul_le_mul_of_nonneg_left h_e hw.le, exp_pos (-1 / (2 * V))]
    · have h_lhs : w * rexp u ≤ 0.37 := by
        rw [hw_exp, ← exp_add]; exact (exp_le_exp.mpr (by linarith)).trans exp_neg_one_lt_037.le
      have h_rhs := (exp_neg_div_50_ge zero_lt_one hu1.le
        (by nlinarith : l1 ^ 2 ≤ 50 * 1 * (121 / 200))).trans hexp_V
      nlinarith
  · simp only [hl1_p, ↓reduceIte, hexp_l1w]; push Not at hl1_p
    rw [show -l1 + K * l1 ^ 2 * v + 1 = -l1 + (1 + u) by dsimp [u]; ring, exp_add]
    have hmain := case_y_one_l1_gt_p hp hl1_p hl1_lt hu_pos hu_le
    rw [← hw_exp] at hmain ⊢; linarith

private lemma case_y_one_opt {p v w : ℝ} (hp : 2 ≤ p) (hv : 0 < v) (hw : 0 < w)
    (hw_ge : (1 / 32 : ℝ) * (p / (p + 2)) ^ p ≤ w) (hw_lt : w < (p / (p + 2)) ^ p) :
    ∃ y > 0, ∃ l > 0,
      w / y ^ p + rexp (-l * 1 + ((rexp p - 1 - p) / p ^ 2) * l ^ 2 * v +
          (if l * y ≤ p then 0 else (rexp (l * y) / y ^ p) * w)) ≤
        rexp (-1 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v))) + (1 + 2 / p) ^ p * w := by
  have hp_pos : 0 < p := by linarith
  set l1 := Real.log (1 / w); set l2 := 1 / (2 * ((rexp p - 1 - p) / p ^ 2) * v)
  have hK_pos : 0 < (rexp p - 1 - p) / p ^ 2 := quadConst_pos hp
  have hB_eq : (p / (p + 2)) ^ p = ((1 + 2 / p) ^ p)⁻¹ := by
    rw [← inv_rpow (by positivity), show (1 + 2 / p)⁻¹ = p / (p + 2) by field_simp [hp_pos.ne']]
  have hw_inv_gt4 : 4 < 1 / w := by
    rw [one_div, lt_inv_comm₀ (by norm_num) hw]
    exact hw_lt.trans_le (hB_eq ▸ inv_anti₀ (by norm_num) (one_add_two_div_rpow_ge_four hp))
  refine ⟨1, zero_lt_one, min l1 l2,
    lt_min (Real.log_pos (by linarith)) (by dsimp [l2]; positivity), ?_⟩
  simp only [one_rpow, div_one, mul_one]
  rcases le_total l1 l2 with hl | hl
  · rw [min_eq_left hl]; exact case_y_one_l1 hp hv hw hw_ge hw_lt rfl rfl hl
  · rw [min_eq_right hl]; exact case_y_one_l2 hp hv hw rfl rfl hl

private lemma c_ratio_mul_w_div_y_rpow {p y w : ℝ} (hp : 0 < p) (hy_eq : y = (p + 1) / (p + 2)) :
    (1 + 1 / p) ^ p * (w / y ^ p) = (1 + 2 / p) ^ p * w := by
  have hy_pos : 0 < y := by rw [hy_eq]; positivity
  have hmul' : (1 + 2 / p) * y = 1 + 1 / p := by
    rw [hy_eq]; field_simp [hp.ne', (by linarith : p + 2 ≠ 0)]
  calc (1 + 1 / p) ^ p * (w / y ^ p) = ((1 + 2 / p) * y) ^ p * (w / y ^ p) := by rw [hmul']
    _ = (1 + 2 / p) ^ p * y ^ p * (w / y ^ p) := by rw [mul_rpow (by positivity) hy_pos.le]
    _ = (1 + 2 / p) ^ p * w := by field_simp [(rpow_pos_of_pos hy_pos p).ne']

private lemma case_y_small_l2 {p v w y l1 l2 : ℝ} (hp : 2 ≤ p) (hv : 0 < v) (hw : 0 < w)
    (hy_eq : y = (p + 1) / (p + 2))
    (hl1_eq : l1 = (1 / y) * Real.log (y ^ p / w))
    (hl2_eq : l2 = 1 / (2 * ((rexp p - 1 - p) / p ^ 2) * v))
    (hl2_le : l2 ≤ l1) :
    w / y ^ p + rexp (-l2 + ((rexp p - 1 - p) / p ^ 2) * l2 ^ 2 * v +
        (if l2 * y ≤ p then 0 else (rexp (l2 * y) / y ^ p) * w)) ≤
      rexp (-1 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v))) + (1 + 2 / p) ^ p * w := by
  have hp_pos : 0 < p := by linarith
  have hy_pos : 0 < y := by rw [hy_eq]; positivity
  set K := (rexp p - 1 - p) / p ^ 2; set V := (1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v
  have hK_pos : 0 < K := quadConst_pos hp
  have hl2_pos : 0 < l2 := by rw [hl2_eq]; positivity
  have h2V : 50 * K * v ≤ 2 * V :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left 50 _) hK_pos.le)
      hv.le).trans (two_mul_V_ge hp hv.le)
  have hquad : -l2 + K * l2 ^ 2 * v = -(l2 / 2) := by
    rw [hl2_eq]; field_simp [hK_pos.ne', hv.ne']; ring
  have h_negV : -(l2 / 25) ≤ -1 / (2 * V) := by
    have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity) h2V
    have h2 : 1 / (50 * K * v) = l2 / 25 := by rw [hl2_eq]; field_simp [hK_pos.ne', hv.ne']; ring
    rw [neg_div]; linarith
  have h94 : (9 / 4 : ℝ) ≤ (1 + 1 / p) ^ p :=
    (show (9 / 4 : ℝ) = (1 + 1 / 2 : ℝ) ^ (2 : ℝ) by norm_num).trans_le
      (one_add_div_rpow_ge (by norm_num) hp)
  have hC_ratio : w / y ^ p ≤ (1 + 2 / p) ^ p * w := by
    rw [← c_ratio_mul_w_div_y_rpow hp_pos hy_eq]
    exact le_mul_of_one_le_left (div_nonneg hw.le (rpow_nonneg hy_pos.le p)) (by linarith)
  by_cases hl2_p : l2 * y ≤ p
  · simp only [hl2_p, ↓reduceIte, add_zero]; rw [hquad]
    linarith [exp_le_exp.mpr (by linarith : -(l2 / 2) ≤ -1 / (2 * V))]
  · simp only [hl2_p, ↓reduceIte]; push Not at hl2_p; rw [hquad]
    have hl2_gt : (50 / 23 : ℝ) < l2 := by
      have h1 : p / y < l2 := (div_lt_iff₀ hy_pos).mpr hl2_p
      have h2 : (8 / 3 : ℝ) ≤ p / y := by
        rw [hy_eq, div_div_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      linarith
    have hcw_le1 : (rexp (l2 * y) / y ^ p) * w ≤ 1 := by
      have hly_le : l2 * y ≤ Real.log (y ^ p / w) := calc
        l2 * y ≤ l1 * y := mul_le_mul_of_nonneg_right hl2_le hy_pos.le
        _ = Real.log (y ^ p / w) := by rw [hl1_eq]; field_simp [hy_pos.ne']
      have hexp : rexp (l2 * y) ≤ y ^ p / w :=
        (exp_le_exp.mpr hly_le).trans_eq (exp_log (div_pos (rpow_pos_of_pos hy_pos p) hw))
      calc (rexp (l2 * y) / y ^ p) * w ≤ ((y ^ p / w) / y ^ p) * w :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hexp (rpow_nonneg hy_pos.le p)) hw.le
        _ = 1 := by field_simp [(rpow_pos_of_pos hy_pos p).ne', hw.ne']
    linarith [exp_le_exp.mpr (by linarith : -(l2 / 2) + (rexp (l2 * y) / y ^ p) * w ≤ -1 / (2 * V))]

private lemma case_y_small_l1_subcase2 {p l1 u : ℝ} (hp : 2 ≤ p)
    (hl1_y_gt : 17 / 4 < l1 * ((p + 1) / (p + 2)))
    (hu_pos : 0 < u) (hu_le : u ≤ l1 / 2)
    (hthresh : (if p < 3 then (1 / 5 : ℝ) else 3 / 10) <
      (if l1 * ((p + 1) / (p + 2)) ≤ p then (0 : ℝ) else 1) - l1 / (p + 2) + u) :
    l1 ^ 2 ≤ max (50 : ℝ) (2 * (p + 2) ^ 2) * u *
      (l1 - u - if l1 * ((p + 1) / (p + 2)) ≤ p then 0 else 1) := by
  set y := (p + 1) / (p + 2); set D := max (50 : ℝ) (2 * (p + 2) ^ 2)
  have hy_pos : 0 < y := by positivity
  have hy_ge_34 : (3 / 4 : ℝ) ≤ y := by dsimp [y]; rw [le_div_iff₀ (by positivity)]; linarith
  have hD50 : 50 ≤ D := le_max_left _ _; have hD2 : 2 * (p + 2) ^ 2 ≤ D := le_max_right _ _
  have hl1_gt : 17 / 4 < l1 := by
    have : l1 * y < l1 := mul_lt_of_lt_one_right
      (by by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hy_pos.le])
      (by dsimp [y]; rw [div_lt_one (by positivity)]; linarith)
    linarith
  have hl1_pos : 0 < l1 := by linarith
  by_cases hly : l1 * y ≤ p
  · have hly' : l1 * ((p + 1) / (p + 2)) ≤ p := hly
    have hc : (if l1 * ((p + 1) / (p + 2)) ≤ p then (0 : ℝ) else 1) = 0 := by simp [hly']
    rw [hc] at hthresh ⊢
    have hu_gt : l1 / (p + 2) < u := by
      have : (0 : ℝ) ≤ if p < 3 then (1 / 5 : ℝ) else 3 / 10 := by split_ifs <;> norm_num
      linarith
    have hD_mul := mul_le_mul
      (mul_le_mul hD2 hu_gt.le (div_nonneg hl1_pos.le (by positivity)) (by positivity))
      (by linarith : l1 / 2 ≤ l1 - u) (by positivity) (by positivity)
    rw [show 2 * (p + 2) ^ 2 * (l1 / (p + 2)) * (l1 / 2) = (p + 2) * l1 ^ 2 by
      field_simp [(by linarith : p + 2 ≠ 0)]] at hD_mul
    nlinarith [sq_nonneg l1]
  · have hly' : ¬ l1 * ((p + 1) / (p + 2)) ≤ p := hly
    have hc : (if l1 * ((p + 1) / (p + 2)) ≤ p then (0 : ℝ) else 1) = 1 := by simp [hly']
    rw [hc] at hthresh ⊢; push Not at hly
    set thresh : ℝ := if p < 3 then (1 / 5 : ℝ) else 3 / 10
    set a := l1 / (p + 2) + thresh - 1; set b := l1 / 2
    have hmin := quad_concavity_min (M := l1 - 1) (by linarith : a ≤ u) hu_le
    rw [mul_assoc, show u * (l1 - u - 1) = u * (l1 - 1 - u) by ring]
    have hb_bd : l1 ^ 2 ≤ D * (b * (l1 - 1 - b)) := by
      have h2 : 50 * (b * (l1 / 4)) ≤ D * (b * (l1 - 1 - b)) :=
        mul_le_mul hD50 (mul_le_mul_of_nonneg_left (by dsimp [b]; linarith) (by positivity))
          (by positivity) (by positivity)
      have h3 : l1 ^ 2 ≤ 50 * (b * (l1 / 4)) := by dsimp [b]; nlinarith
      linarith
    have hla_ge : (27 / 40 : ℝ) * l1 ≤ l1 - 1 - a := by
      have h1 : l1 - 1 - a = l1 * y - thresh := by
        dsimp [a, y]; field_simp [(by linarith : p + 2 ≠ 0)]; ring
      have hth_le : thresh ≤ 3 / 10 := by dsimp [thresh]; split_ifs <;> norm_num
      have h34 : (3 / 4 : ℝ) * l1 ≤ l1 * y := by nlinarith
      rw [h1]; nlinarith
    have h_ly_div : l1 / (p + 2) = (l1 * y) / (p + 1) := by
      dsimp [y]; field_simp [(by linarith : p + 2 ≠ 0), (by linarith : p + 1 ≠ 0)]
    have ha_bd : l1 ^ 2 ≤ D * (a * (l1 - 1 - a)) := by
      have step : ∀ c : ℝ, 0 ≤ c → c * (l1 / (p + 2)) ≤ a → 1 ≤ 2 * c * (27 / 40) * (p + 2) →
          l1 ^ 2 ≤ D * (a * (l1 - 1 - a)) := fun c hc hca hcp ↦ by
        have ha_nn : 0 ≤ a := le_trans (mul_nonneg hc (div_nonneg hl1_pos.le (by positivity))) hca
        have h_mul := mul_le_mul hD2 (mul_le_mul hca hla_ge (by positivity) ha_nn)
          (by positivity) (by positivity)
        rw [show 2 * (p + 2) ^ 2 * (c * (l1 / (p + 2)) * ((27 / 40) * l1)) =
          (2 * c * (27 / 40) * (p + 2)) * l1 ^ 2 by field_simp [(by linarith : p + 2 ≠ 0)]]
          at h_mul
        nlinarith [sq_nonneg l1]
      rcases lt_or_ge p 3 with hp3 | hp3
      · have hth : thresh = 1 / 5 := by dsimp [thresh]; split_ifs <;> [rfl; linarith]
        have h17_16 : (17 / 16 : ℝ) ≤ l1 / (p + 2) := by
          rw [h_ly_div, le_div_iff₀ (by positivity)]; nlinarith
        exact step (1 / 5) (by norm_num) (by dsimp [a]; rw [hth]; linarith) (by nlinarith)
      · have hth : thresh = 3 / 10 := by dsimp [thresh]; split_ifs <;> [linarith; rfl]
        rcases lt_or_ge p 4 with hp4 | hp4
        · have h17_20 : (17 / 20 : ℝ) ≤ l1 / (p + 2) := by
            rw [h_ly_div, le_div_iff₀ (by positivity)]; nlinarith
          exact step (3 / 17) (by norm_num) (by dsimp [a]; rw [hth]; linarith) (by nlinarith)
        · have h4_5 : (4 / 5 : ℝ) ≤ l1 / (p + 2) := by
            rw [h_ly_div, le_div_iff₀ (by positivity)]; have : p < l1 * y := hly; nlinarith
          exact step (1 / 8) (by norm_num) (by dsimp [a]; rw [hth]; linarith) (by nlinarith)
    rcases le_total (a * (l1 - 1 - a)) (b * (l1 - 1 - b)) with h | h
    · rw [min_eq_left h] at hmin; exact ha_bd.trans (mul_le_mul_of_nonneg_left hmin (by positivity))
    · rw [min_eq_right h] at hmin
      exact hb_bd.trans (mul_le_mul_of_nonneg_left hmin (by positivity))

private lemma case_y_small_l1 {p v w y l1 l2 : ℝ} (hp : 2 ≤ p) (hv : 0 < v) (hw : 0 < w)
    (hw_lt : w < (1 / 32 : ℝ) * (p / (p + 2)) ^ p)
    (hy_eq : y = (p + 1) / (p + 2)) (hl1_eq : l1 = (1 / y) * Real.log (y ^ p / w))
    (hl2_eq : l2 = 1 / (2 * ((rexp p - 1 - p) / p ^ 2) * v)) (hl1_le : l1 ≤ l2) :
    w / y ^ p + rexp (-l1 + ((rexp p - 1 - p) / p ^ 2) * l1 ^ 2 * v +
        (if l1 * y ≤ p then 0 else (rexp (l1 * y) / y ^ p) * w)) ≤
      rexp (-1 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v))) + (1 + 2 / p) ^ p * w := by
  have hp_pos : 0 < p := by linarith
  have hy_pos : 0 < y := by rw [hy_eq]; positivity
  set K := (rexp p - 1 - p) / p ^ 2; set V := (1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v
  set u := K * l1 ^ 2 * v; set D := max (50 : ℝ) (2 * (p + 2) ^ 2)
  have hK_pos : 0 < K := quadConst_pos hp
  have hD_pos : 0 < D := by positivity
  have hl1_y_eq : l1 * y = Real.log (y ^ p / w) := by rw [hl1_eq]; field_simp [hy_pos.ne']
  have h94 : (9 / 4 : ℝ) ≤ (1 + 1 / p) ^ p :=
    (show (9 / 4 : ℝ) = (1 + 1 / 2 : ℝ) ^ (2 : ℝ) by norm_num).trans_le
      (one_add_div_rpow_ge (by norm_num) hp)
  have hl1_y_gt : 17 / 4 < l1 * y := by
    have h425 : rexp (17 / 4 : ℝ) < 72 := by
      have he : rexp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hq := exp_le_of_nonneg_le_three (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      rw [show (17 / 4 : ℝ) = 1 + 1 + 1 + 1 + 1 / 4 by norm_num, exp_add, exp_add, exp_add, exp_add]
      have h2 : rexp 1 * rexp 1 < 7.3891 := by nlinarith [exp_pos 1]
      have h4 : rexp 1 * rexp 1 * rexp 1 * rexp 1 < 54.61 := by nlinarith [exp_pos 1]
      nlinarith [exp_pos (1 / 4 : ℝ)]
    have h1 : (y / (p / (p + 2))) ^ p = (1 + 1 / p) ^ p := by
      congr 1; rw [hy_eq]; field_simp [hp_pos.ne', (by linarith : p + 2 ≠ 0)]
    have hdiv : 32 * (y / (p / (p + 2))) ^ p = 32 * (y ^ p / (p / (p + 2)) ^ p) := by
      rw [div_rpow hy_pos.le (by positivity)]
    have hmul2 : 32 * (y ^ p / (p / (p + 2)) ^ p) < y ^ p / w := by
      rw [lt_div_iff₀ hw, show 32 * (y ^ p / (p / (p + 2)) ^ p) * w =
        (32 * w / (p / (p + 2)) ^ p) * y ^ p by ring]
      have hpy_pos : 0 < (p / (p + 2)) ^ p := rpow_pos_of_pos (by positivity) p
      simpa using mul_lt_mul_of_pos_right
        ((div_lt_one hpy_pos).mpr (by linarith : 32 * w < (p / (p + 2)) ^ p))
        (rpow_pos_of_pos hy_pos p)
    rw [h1] at hdiv; rw [hl1_y_eq, ← Real.log_exp (17 / 4 : ℝ)]
    exact Real.log_lt_log (exp_pos _) (by linarith)
  have hl1_pos : 0 < l1 := by
    by_contra h; push Not at h; linarith [mul_nonpos_of_nonpos_of_nonneg h hy_pos.le]
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le : u ≤ l1 / 2 := by
    have h2 : l1 ≤ 1 / (2 * K * v) := hl1_le.trans_eq hl2_eq
    rw [le_div_iff₀ (by positivity)] at h2
    calc u = (K * l1 * v) * l1 := by dsimp [u]; ring
      _ ≤ (1 / 2) * l1 := mul_le_mul_of_nonneg_right (by linarith) hl1_pos.le
      _ = l1 / 2 := by ring
  have h_negV : -(l1 ^ 2 / (D * u)) ≤ -1 / (2 * V) := by
    have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity) (two_mul_V_ge hp hv.le)
    have h2 : 1 / (D * K * v) = l1 ^ 2 / (D * u) := by
      dsimp [u]; field_simp [hD_pos.ne', hK_pos.ne', hl1_pos.ne', hv.ne']
    rw [neg_div]; linarith
  have hw_yp : w / y ^ p = rexp (-(l1 * y)) := by
    rw [hl1_y_eq, ← Real.log_inv, exp_log (by positivity), inv_div]
  have hcw_val : (rexp (l1 * y) / y ^ p) * w = 1 := by
    rw [hl1_y_eq, exp_log (div_pos (rpow_pos_of_pos hy_pos p) hw)]
    field_simp [(rpow_pos_of_pos hy_pos p).ne', hw.ne']
  set cw : ℝ := if l1 * y ≤ p then 0 else 1
  have h_if : (if l1 * y ≤ p then (0 : ℝ) else (rexp (l1 * y) / y ^ p) * w) = cw := by
    dsimp [cw]; split_ifs <;> simp [hcw_val]
  rw [h_if]
  have h_sub_eq : -l1 + K * l1 ^ 2 * v + cw = -(l1 * y) + (cw - l1 / (p + 2) + u) := by
    have : l1 * y + l1 / (p + 2) = l1 := by
      rw [hy_eq]; field_simp [(by linarith : p + 2 ≠ 0)]; ring
    dsimp [u]; linarith
  set thresh : ℝ := if p < 3 then (1 / 5 : ℝ) else 3 / 10
  have h_C_eq := c_ratio_mul_w_div_y_rpow (w := w) hp_pos hy_eq
  rcases le_or_gt (cw - l1 / (p + 2) + u) thresh with hle | hgt
  · have hexp_th : rexp (cw - l1 / (p + 2) + u) ≤ (1 + 1 / p) ^ p - 1 := by
      have h1 := exp_le_exp.mpr hle
      rcases lt_or_ge p 3 with hp3 | hp3
      · have he5 : rexp (1 / 5 : ℝ) ≤ 5 / 4 :=
          (exp_le_of_nonneg_le_three (by norm_num) (by norm_num)).trans (by norm_num)
        rw [show thresh = 1 / 5 by dsimp [thresh]; split_ifs <;> [rfl; linarith]] at h1; linarith
      · have he10 : rexp (3 / 10 : ℝ) ≤ 37 / 27 :=
          (exp_le_of_nonneg_le_three (by norm_num) (by norm_num)).trans (by norm_num)
        have h64 : (64 / 27 : ℝ) ≤ (1 + 1 / p) ^ p :=
          (show (64 / 27 : ℝ) = (1 + 1 / 3 : ℝ) ^ (3 : ℝ) by norm_num).trans_le
            (one_add_div_rpow_ge (by norm_num) hp3)
        rw [show thresh = 3 / 10 by dsimp [thresh]; split_ifs <;> [linarith; rfl]] at h1; linarith
    have hexp_lhs : w / y ^ p + rexp (-l1 + K * l1 ^ 2 * v + cw) ≤ (1 + 2 / p) ^ p * w := by
      rw [show -l1 + K * l1 ^ 2 * v + cw = -(l1 * y) + (cw - l1 / (p + 2) + u) from h_sub_eq,
        exp_add, ← hw_yp, ← h_C_eq]
      linarith [mul_le_mul_of_nonneg_left hexp_th (div_nonneg hw.le (rpow_nonneg hy_pos.le p))]
    linarith [exp_pos (-1 / (2 * V))]
  · have hq := case_y_small_l1_subcase2 hp (by rwa [← hy_eq]) hu_pos hu_le
      (by simpa [thresh, cw, hy_eq] using hgt)
    have hle_exp : -l1 + K * l1 ^ 2 * v + cw ≤ -(l1 ^ 2 / (D * u)) := by
      rw [le_neg, div_le_iff₀ (by positivity)]; dsimp [u, cw] at hq ⊢; rw [hy_eq]; linarith
    have hexp_V : rexp (-l1 + K * l1 ^ 2 * v + cw) ≤ rexp (-1 / (2 * V)) :=
      exp_le_exp.mpr (by linarith)
    have hw_le_C : w / y ^ p ≤ (1 + 2 / p) ^ p * w := by
      rw [← h_C_eq]
      exact le_mul_of_one_le_left (div_nonneg hw.le (rpow_nonneg hy_pos.le p)) (by linarith)
    linarith

private lemma case_y_small_opt {p v w : ℝ} (hp : 2 ≤ p) (hv : 0 < v) (hw : 0 < w)
    (hw_lt : w < (1 / 32 : ℝ) * (p / (p + 2)) ^ p) :
    ∃ y > 0, ∃ l > 0,
      w / y ^ p + rexp (-l * 1 + ((rexp p - 1 - p) / p ^ 2) * l ^ 2 * v +
          (if l * y ≤ p then 0 else (rexp (l * y) / y ^ p) * w)) ≤
        rexp (-1 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v))) + (1 + 2 / p) ^ p * w := by
  have hp_pos : 0 < p := by linarith
  set y := (p + 1) / (p + 2)
  have hy_pos : 0 < y := by positivity
  set l1 := (1 / y) * Real.log (y ^ p / w); set l2 := 1 / (2 * ((rexp p - 1 - p) / p ^ 2) * v)
  have hK_pos : 0 < (rexp p - 1 - p) / p ^ 2 := quadConst_pos hp
  have hy_gt : (p / (p + 2)) ^ p < y ^ p :=
    rpow_lt_rpow (by positivity) (div_lt_div_of_pos_right (by linarith) (by positivity)) hp_pos
  have h1_lt : 1 < y ^ p / w := by
    rw [one_lt_div hw]; linarith [rpow_pos_of_pos (by positivity : 0 < p / (p + 2)) p]
  refine ⟨y, hy_pos, min l1 l2,
    lt_min (mul_pos (one_div_pos.mpr hy_pos) (Real.log_pos h1_lt)) (by dsimp [l2]; positivity), ?_⟩
  simp only [mul_one]
  rcases le_total l1 l2 with hl | hl
  · rw [min_eq_left hl]; exact case_y_small_l1 hp hv hw hw_lt rfl rfl rfl hl
  · rw [min_eq_right hl]; exact case_y_small_l2 hp hv hw rfl rfl rfl hl

private lemma fukNagaev_real_opt {p v w x : ℝ} (hp : 2 ≤ p) (hv : 0 < v) (hw : 0 < w)
    (hx : 0 < x) (hC : (1 + 2 / p) ^ p * w / x ^ p < 1) :
    ∃ y > 0, ∃ l > 0,
      w / y ^ p + rexp (-l * x + ((rexp p - 1 - p) / p ^ 2) * l ^ 2 * v +
          (if l * y ≤ p then 0 else (rexp (l * y) / y ^ p) * w)) ≤
        rexp (-x ^ 2 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v))) +
          (1 + 2 / p) ^ p * w / x ^ p := by
  have hp_pos : 0 < p := by linarith
  set v' := v / x ^ 2; set w' := w / x ^ p
  have hv' : 0 < v' := div_pos hv (sq_pos_of_pos hx)
  have hw' : 0 < w' := div_pos hw (rpow_pos_of_pos hx p)
  have hB_eq : (p / (p + 2)) ^ p = ((1 + 2 / p) ^ p)⁻¹ := by
    rw [← inv_rpow (by positivity), show (1 + 2 / p)⁻¹ = p / (p + 2) by field_simp [hp_pos.ne']]
  have hw'_lt : w' < (p / (p + 2)) ^ p := by
    rw [hB_eq, ← one_div, lt_div_iff₀ (by positivity)]
    calc w' * (1 + 2 / p) ^ p = (1 + 2 / p) ^ p * w / x ^ p := by dsimp [w']; ring
      _ < 1 := hC
  rcases (lt_or_ge w' ((1 / 32 : ℝ) * (p / (p + 2)) ^ p)).elim
      (case_y_small_opt hp hv' hw') (fun hge ↦ case_y_one_opt hp hv' hw' hge hw'_lt) with
    ⟨y', hy', l', hl', hineq⟩
  refine ⟨y' * x, mul_pos hy' hx, l' / x, div_pos hl' hx, ?_⟩
  have hx_p : x ^ p ≠ 0 := (rpow_pos_of_pos hx p).ne'
  rw [show w / (y' * x) ^ p = w' / y' ^ p by
      rw [mul_rpow hy'.le hx.le]; dsimp [w']; field_simp [hx_p],
    show -(l' / x) * x = -l' * 1 by field_simp [hx.ne'],
    show ((rexp p - 1 - p) / p ^ 2) * (l' / x) ^ 2 * v =
      ((rexp p - 1 - p) / p ^ 2) * l' ^ 2 * v' by dsimp [v']; field_simp [hx.ne'],
    show (l' / x) * (y' * x) = l' * y' by field_simp [hx.ne'],
    show (rexp (l' * y') / (y' * x) ^ p) * w = (rexp (l' * y') / y' ^ p) * w' by
      rw [mul_rpow hy'.le hx.le]; dsimp [w']; field_simp [hx_p],
    show -x ^ 2 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v)) =
      -1 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v')) by dsimp [v']; field_simp [hx.ne'],
    show (1 + 2 / p) ^ p * w / x ^ p = (1 + 2 / p) ^ p * w' by dsimp [w']; ring]
  exact hineq

end Optimization

/-! ### Martingale Fuk–Nagaev concentration inequalities -/

section MartingaleFukNagaev

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma integrable_sq_of_integrable_abs_rpow {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p) (hsm : AEStronglyMeasurable f μ)
    (hint : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    Integrable (fun ω ↦ (f ω) ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono (hsm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (add_nonneg zero_le_one (rpow_nonneg (abs_nonneg _) p))]
  by_cases h1 : |f ω| ≤ 1
  · have hsq : (f ω) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (f ω)]
    linarith [rpow_nonneg (abs_nonneg (f ω)) p]
  · push Not at h1
    have hsq : (f ω) ^ 2 ≤ |f ω| ^ p := by
      rw [← sq_abs, ← rpow_natCast |f ω| 2]
      exact rpow_le_rpow_of_exponent_le h1.le (by norm_num; exact hp)
    linarith

private lemma measureReal_le_exp_neg_of_exp_mgf_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {E : Set Ω} {c : ℝ} (hE : MeasurableSet E)
    (hZ_int : Integrable (fun ω ↦ rexp (Z ω)) μ) (hZ_mgf : ∫ ω, rexp (Z ω) ∂μ ≤ 1)
    (hE_le : ∀ᵐ ω ∂μ, ω ∈ E → c ≤ Z ω) : μ.real E ≤ rexp (-c) := by
  have hle : rexp c * μ.real E ≤ 1 := calc
    rexp c * μ.real E = ∫ ω, E.indicator (fun _ ↦ rexp c) ω ∂μ := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, rexp (Z ω) ∂μ := by
      refine integral_mono_ae ((integrable_const _).indicator hE) hZ_int ?_
      filter_upwards [hE_le] with ω hω
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h, exp_le_exp]; exact hω h
      · rw [Set.indicator_of_notMem h]; exact (exp_pos _).le
    _ ≤ 1 := hZ_mgf
  calc μ.real E = rexp (-c) * (rexp c * μ.real E) := by
        rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    _ ≤ rexp (-c) * 1 := mul_le_mul_of_nonneg_left hle (exp_pos _).le
    _ = rexp (-c) := mul_one _

private lemma fukNagaev_exp_mgf_le_one {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) {p : ℝ} (hp : 2 ≤ p)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ p) μ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ)
    {y l : ℝ} (hy : 0 < y) (hl : 0 < l) :
    let K := (rexp p - 1 - p) / p ^ 2
    let cw : ℝ := if l * y ≤ p then 0 else rexp (l * y) / y ^ p
    let ξ' : ℕ → Ω → ℝ := fun k ω ↦ if ξ k ω ≤ y then ξ k ω else 0
    let A : ℕ → Ω → ℝ := fun k ω ↦
      K * l ^ 2 * μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω +
        cw * μ[fun ω' ↦ |ξ k ω'| ^ p | ℱ k] ω
    let Z : Ω → ℝ := fun ω ↦ rexp (l * martingaleSum ξ' n ω - ∑ k ∈ Finset.range n, A k ω)
    Integrable Z μ ∧ ∫ ω, Z ω ∂μ ≤ 1 := by
  intro K cw ξ' A Z
  have hK_nn : 0 ≤ K := div_nonneg (by linarith [add_one_le_exp p]) (sq_nonneg p)
  have hcw_nn : 0 ≤ cw := by dsimp [cw]; split_ifs <;> positivity
  have hξ'_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ' k) := fun k ↦
    (hξ.stronglyMeasurable_succ k).ite
      (measurableSet_le (hξ.stronglyMeasurable_succ k).measurable measurable_const)
      stronglyMeasurable_zero
  have hξ'_le_y : ∀ k ω, ξ' k ω ≤ y := fun k ω ↦ by
    dsimp [ξ']; split_ifs with h <;> [exact h; exact hy.le]
  have hξ'_abs_le : ∀ k ω, |ξ' k ω| ≤ |ξ k ω| := fun k ω ↦ by
    dsimp [ξ']; split_ifs <;> [exact le_rfl; exact abs_zero.trans_le (abs_nonneg _)]
  have hξ'_int : ∀ k, Integrable (ξ' k) μ := fun k ↦
    (hξ.integrable k).mono ((hξ'_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simp only [Real.norm_eq_abs]; exact hξ'_abs_le k ω)
  have hA_sm : ∀ k, StronglyMeasurable[ℱ k] (A k) := fun k ↦
    (stronglyMeasurable_condExp.const_mul _).add (stronglyMeasurable_condExp.const_mul _)
  have hA_nn : ∀ k, 0 ≤ᵐ[μ] A k := fun k ↦ by
    filter_upwards [condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (ξ k ω)),
      condExp_nonneg (ae_of_all _ fun ω ↦ rpow_nonneg (abs_nonneg (ξ k ω)) p)] with ω h1 h2
    exact add_nonneg (mul_nonneg (mul_nonneg hK_nn (sq_nonneg l)) h1) (mul_nonneg hcw_nn h2)
  have hexp_int_fn : ∀ k, Integrable (fun ω ↦ rexp (l * ξ' k ω)) μ := fun k ↦
    (integrable_const (rexp (l * y))).mono'
      ((continuous_exp.comp_stronglyMeasurable
        (((hξ'_sm k).mono (ℱ.le (k + 1))).const_mul l)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
        exact mul_le_mul_of_nonneg_left (hξ'_le_y k ω) hl.le)
  have hexp_cond : ∀ k < n, μ[fun ω ↦ rexp (l * ξ' k ω) | ℱ k] ≤ᵐ[μ] fun ω ↦ rexp (A k ω) :=
    fun k hk ↦ by
      have h_ub_int : Integrable (fun ω ↦
          ((1 : ℝ) + l * ξ' k ω) + K * l ^ 2 * (ξ k ω) ^ 2 + cw * |ξ k ω| ^ p) μ :=
        (((integrable_const (1 : ℝ)).add ((hξ'_int k).const_mul l)).add
          ((hsq k hk).const_mul (K * l ^ 2))).add ((hmom k hk).const_mul cw)
      have h_pt : (fun ω ↦ rexp (l * ξ' k ω)) ≤ᵐ[μ]
          fun ω ↦ ((1 : ℝ) + l * ξ' k ω) + K * l ^ 2 * (ξ k ω) ^ 2 + cw * |ξ k ω| ^ p := by
        refine ae_of_all _ fun ω ↦ ?_
        have hsc := exp_mul_le_trunc_fukNagaev hp hl hy (hξ'_le_y k ω)
        have hsq_le : (ξ' k ω) ^ 2 ≤ (ξ k ω) ^ 2 := by
          rw [← sq_abs (ξ' k ω), ← sq_abs (ξ k ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hξ'_abs_le k ω) 2
        have hrp_le : |ξ' k ω| ^ p ≤ |ξ k ω| ^ p :=
          rpow_le_rpow (abs_nonneg _) (hξ'_abs_le k ω) (by linarith)
        have hcw_eq : (if l * y ≤ p then 0 else rexp (l * y) / y ^ p * |ξ' k ω| ^ p) =
            cw * |ξ' k ω| ^ p := by dsimp [cw]; split_ifs <;> simp
        rw [hcw_eq] at hsc
        have h1 := mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hK_nn (sq_nonneg l))
        have h2 := mul_le_mul_of_nonneg_left hrp_le hcw_nn
        change rexp (l * ξ' k ω) ≤
          1 + l * ξ' k ω + K * l ^ 2 * (ξ' k ω) ^ 2 + cw * |ξ' k ω| ^ p at hsc
        linarith
      have h_mono := condExp_mono (m := ℱ k) (hexp_int_fn k) h_ub_int h_pt
      have h_ce_neg : μ[ξ' k | ℱ k] ≤ᵐ[μ] 0 := by
        have hle : ∀ ω, ξ' k ω ≤ ξ k ω := fun ω ↦ by
          dsimp [ξ']; split_ifs with h <;> [exact le_rfl; exact hy.le.trans (not_le.mp h).le]
        exact (condExp_mono (m := ℱ k) (hξ'_int k) (hξ.integrable k)
          (ae_of_all _ hle)).trans_eq (hξ.condExp_ae_eq_zero k)
      have h12_int := (integrable_const (1 : ℝ)).add ((hξ'_int k).const_mul l)
      have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
      filter_upwards [h_mono,
        condExp_add (h12_int.add ((hsq k hk).const_mul (K * l ^ 2)))
          ((hmom k hk).const_mul cw) (ℱ k),
        condExp_add h12_int ((hsq k hk).const_mul (K * l ^ 2)) (ℱ k),
        condExp_add (integrable_const (1 : ℝ)) ((hξ'_int k).const_mul l) (ℱ k),
        condExp_smul l (ξ' k) (ℱ k),
        condExp_smul (K * l ^ 2) (fun ω' ↦ (ξ k ω') ^ 2) (ℱ k),
        condExp_smul cw (fun ω' ↦ |ξ k ω'| ^ p) (ℱ k), h_ce_neg] with
        ω hm ha3 ha2 ha1 hs1 hs2 hs3 hce
      simp only [Pi.add_def, Pi.smul_def, smul_eq_mul, hc1] at hm ha3 ha2 ha1 hs1 hs2 hs3
      have hle1 : μ[fun ω' ↦ rexp (l * ξ' k ω') | ℱ k] ω ≤ 1 + A k ω := by
        have hmul : l * μ[ξ' k | ℱ k] ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl.le hce
        dsimp [A] at *; linarith
      exact hle1.trans (by linarith [add_one_le_exp (A k ω)])
  let Zm : ℕ → Ω → ℝ := fun m ω ↦ rexp (l * martingaleSum ξ' m ω - ∑ k ∈ Finset.range m, A k ω)
  have hZ_ind : ∀ m ≤ n,
      StronglyMeasurable[ℱ m] (Zm m) ∧ Integrable (Zm m) μ ∧ ∫ ω, Zm m ω ∂μ ≤ 1 := by
    intro m hm
    induction m with
    | zero =>
      rw [show Zm 0 = fun _ ↦ 1 from by ext ω; simp [Zm]]
      exact ⟨stronglyMeasurable_const, integrable_const 1, by simp⟩
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨hZm_sm, hZm_int, hZm_mgf⟩
      have hZ_sm : StronglyMeasurable[ℱ (m + 1)] (Zm (m + 1)) := by
        have hS_sm : StronglyMeasurable[ℱ (m + 1)] (martingaleSum ξ' (m + 1)) := by
          rw [show martingaleSum ξ' (m + 1) = ∑ k ∈ Finset.range (m + 1), ξ' k by
            ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
          exact Finset.stronglyMeasurable_sum _ fun k hk ↦
            (hξ'_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
        have hA_sum_sm :
            StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ ∑ k ∈ Finset.range (m + 1), A k ω) :=
          Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
            (hA_sm k).mono (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hk)))
        exact continuous_exp.comp_stronglyMeasurable ((hS_sm.const_mul l).sub hA_sum_sm)
      have hZ_ae_bd : ∀ᵐ ω ∂μ, ‖Zm (m + 1) ω‖ ≤ rexp ((m + 1 : ℕ) * (l * y)) := by
        filter_upwards [(ae_ball_iff (Finset.range (m + 1)).countable_toSet).mpr fun j _ ↦ hA_nn j]
          with ω hω
        rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
        have hsum_A : 0 ≤ ∑ j ∈ Finset.range (m + 1), A j ω := Finset.sum_nonneg hω
        have hsum_ξ : martingaleSum ξ' (m + 1) ω ≤ (m + 1 : ℕ) * y := by
          rw [martingaleSum_def]
          calc ∑ j ∈ Finset.range (m + 1), ξ' j ω ≤ ∑ _j ∈ Finset.range (m + 1), y :=
                Finset.sum_le_sum fun j _ ↦ hξ'_le_y j ω
            _ = (m + 1 : ℕ) * y := by simp
        nlinarith [mul_le_mul_of_nonneg_left hsum_ξ hl.le]
      have hZ_int : Integrable (Zm (m + 1)) μ :=
        (integrable_const (rexp ((m + 1 : ℕ) * (l * y)))).mono'
          (hZ_sm.mono (ℱ.le (m + 1))).aestronglyMeasurable hZ_ae_bd
      have hW_sm : StronglyMeasurable[ℱ m] (fun ω ↦ Zm m ω * rexp (-A m ω)) :=
        hZm_sm.mul (continuous_exp.comp_stronglyMeasurable (hA_sm m).neg)
      have hZ_eq : (fun ω ↦ Zm m ω * rexp (-A m ω)) * (fun ω ↦ rexp (l * ξ' m ω)) =
          Zm (m + 1) := by
        ext ω; dsimp [Zm, Pi.mul_apply]
        rw [martingaleSum_succ, Finset.sum_range_succ, ← exp_add, ← exp_add]; congr 1; ring
      have hce_mul : μ[Zm (m + 1) | ℱ m] =ᵐ[μ]
          fun ω ↦ (Zm m ω * rexp (-A m ω)) * μ[fun ω' ↦ rexp (l * ξ' m ω') | ℱ m] ω := by
        rw [← hZ_eq]
        exact condExp_mul_of_stronglyMeasurable_left hW_sm (hZ_eq ▸ hZ_int) (hexp_int_fn m)
      have hce_le : μ[Zm (m + 1) | ℱ m] ≤ᵐ[μ] Zm m := by
        filter_upwards [hce_mul, hexp_cond m hm] with ω hmul hcond
        rw [hmul]
        calc (Zm m ω * rexp (-A m ω)) * μ[fun ω' ↦ rexp (l * ξ' m ω') | ℱ m] ω
            ≤ (Zm m ω * rexp (-A m ω)) * rexp (A m ω) :=
              mul_le_mul_of_nonneg_left hcond (mul_nonneg (exp_pos _).le (exp_pos _).le)
          _ = Zm m ω := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      have h_int_le : ∫ ω, Zm (m + 1) ω ∂μ ≤ 1 := calc
        ∫ ω, Zm (m + 1) ω ∂μ = ∫ ω, μ[Zm (m + 1) | ℱ m] ω ∂μ := (integral_condExp (ℱ.le m)).symm
        _ ≤ ∫ ω, Zm m ω ∂μ := integral_mono_ae integrable_condExp hZm_int hce_le
        _ ≤ 1 := hZm_mgf
      exact ⟨hZ_sm, hZ_int, h_int_le⟩
  exact ⟨(hZ_ind n le_rfl).2.1, (hZ_ind n le_rfl).2.2⟩

private lemma fukNagaev_trunc_tail_bound {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) {p : ℝ} (hp : 2 ≤ p) (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ p) μ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ)
    {v w : ℝ} (hv_le : ∑ k ∈ Finset.range n, μ[fun ω ↦ (ξ k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ v)
    (hw_le : ∑ k ∈ Finset.range n, μ[fun ω ↦ |ξ k ω| ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ w)
    {x y l : ℝ} (hy : 0 < y) (hl : 0 < l) :
    μ.real {ω | x ≤ martingaleSum ξ n ω} ≤
      w / y ^ p + rexp (-l * x + ((rexp p - 1 - p) / p ^ 2) * l ^ 2 * v +
        (if l * y ≤ p then 0 else (rexp (l * y) / y ^ p) * w)) := by
  set K := (rexp p - 1 - p) / p ^ 2; set cw : ℝ := if l * y ≤ p then 0 else rexp (l * y) / y ^ p
  have hK_nn : 0 ≤ K := div_nonneg (by linarith [add_one_le_exp p]) (sq_nonneg p)
  have hcw_nn : 0 ≤ cw := by dsimp [cw]; split_ifs <;> positivity
  let ξ' : ℕ → Ω → ℝ := fun k ω ↦ if ξ k ω ≤ y then ξ k ω else 0
  let A : ℕ → Ω → ℝ := fun k ω ↦
    K * l ^ 2 * μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω + cw * μ[fun ω' ↦ |ξ k ω'| ^ p | ℱ k] ω
  obtain ⟨hZn_int, hZn_mgf⟩ := fukNagaev_exp_mgf_le_one hξ n hp hmom hsq hy hl
  have hξ'_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ' k) := fun k ↦
    (hξ.stronglyMeasurable_succ k).ite
      (measurableSet_le (hξ.stronglyMeasurable_succ k).measurable measurable_const)
      stronglyMeasurable_zero
  have hS'_meas : Measurable (martingaleSum ξ' n) := by
    have hsm : StronglyMeasurable[ℱ n] (martingaleSum ξ' n) := by
      rw [show martingaleSum ξ' n = ∑ k ∈ Finset.range n, ξ' k by
        ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        (hξ'_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    exact (hsm.mono (ℱ.le n)).measurable
  have h_trunc_tail : μ.real {ω | x ≤ martingaleSum ξ' n ω} ≤
      rexp (-l * x + K * l ^ 2 * v + cw * w) := by
    have h_ae : ∀ᵐ ω ∂μ, ω ∈ {ω | x ≤ martingaleSum ξ' n ω} →
        l * x - (K * l ^ 2 * v + cw * w) ≤
          l * martingaleSum ξ' n ω - ∑ k ∈ Finset.range n, A k ω := by
      filter_upwards [hv_le, hw_le] with ω hvω hwω hxω
      simp only [Finset.sum_apply] at hvω hwω
      have hA_sum : ∑ k ∈ Finset.range n, A k ω ≤ K * l ^ 2 * v + cw * w := by
        dsimp [A]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hvω (by positivity))
          (mul_le_mul_of_nonneg_left hwω hcw_nn)
      linarith [mul_le_mul_of_nonneg_left hxω hl.le]
    have hbd := measureReal_le_exp_neg_of_exp_mgf_le (measurableSet_le measurable_const hS'_meas)
      hZn_int hZn_mgf h_ae
    rwa [show -(l * x - (K * l ^ 2 * v + cw * w)) = -l * x + K * l ^ 2 * v + cw * w by ring]
      at hbd
  have h_drop_union : μ.real (⋃ k ∈ Finset.range n, {ω | y < ξ k ω}) ≤ w / y ^ p := by
    have h_markov : ∀ k ∈ Finset.range n,
        y ^ p * μ.real {ω | y < ξ k ω} ≤ ∫ ω, |ξ k ω| ^ p ∂μ := fun k hk ↦ by
      have hk_meas : Measurable (ξ k) :=
        ((hξ.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).measurable
      calc y ^ p * μ.real {ω | y < ξ k ω}
          = ∫ ω, {ω | y < ξ k ω}.indicator (fun _ ↦ y ^ p) ω ∂μ := by
              rw [integral_indicator (measurableSet_lt measurable_const hk_meas),
                setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, |ξ k ω| ^ p ∂μ := by
            refine integral_mono_ae
              ((integrable_const _).indicator (measurableSet_lt measurable_const hk_meas))
              (hmom k (Finset.mem_range.mp hk)) (ae_of_all _ fun ω ↦ ?_)
            by_cases hω : y < ξ k ω
            · rw [Set.indicator_of_mem hω]
              exact rpow_le_rpow hy.le (hω.le.trans (le_abs_self _)) (by linarith)
            · rw [Set.indicator_of_notMem hω]; exact rpow_nonneg (abs_nonneg _) _
    have h_sum_int : ∑ k ∈ Finset.range n, ∫ ω, |ξ k ω| ^ p ∂μ ≤ w := by
      have h1 : ∑ k ∈ Finset.range n, ∫ ω, |ξ k ω| ^ p ∂μ =
          ∑ k ∈ Finset.range n, ∫ ω, μ[fun ω' ↦ |ξ k ω'| ^ p | ℱ k] ω ∂μ :=
        Finset.sum_congr rfl fun k _ ↦ (integral_condExp (ℱ.le k)).symm
      have h_int_ce : ∀ k ∈ Finset.range n, Integrable (μ[fun ω' ↦ |ξ k ω'| ^ p | ℱ k]) μ :=
        fun _ _ ↦ integrable_condExp
      rw [h1, ← integral_finsetSum _ h_int_ce]
      calc ∫ ω, ∑ k ∈ Finset.range n, μ[fun ω' ↦ |ξ k ω'| ^ p | ℱ k] ω ∂μ
          ≤ ∫ _ω, w ∂μ := integral_mono_ae (integrable_finsetSum _ h_int_ce) (integrable_const w)
            (by filter_upwards [hw_le] with ω hω; simpa only [Finset.sum_apply] using hω)
        _ = w := by simp
    have hy_p_pos : 0 < y ^ p := rpow_pos_of_pos hy p
    rw [le_div_iff₀ hy_p_pos, mul_comm]
    calc y ^ p * μ.real (⋃ k ∈ Finset.range n, {ω | y < ξ k ω})
        ≤ y ^ p * ∑ k ∈ Finset.range n, μ.real {ω | y < ξ k ω} :=
            mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) hy_p_pos.le
      _ = ∑ k ∈ Finset.range n, y ^ p * μ.real {ω | y < ξ k ω} := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range n, ∫ ω, |ξ k ω| ^ p ∂μ := Finset.sum_le_sum h_markov
      _ ≤ w := h_sum_int
  have h_sub : {ω | x ≤ martingaleSum ξ n ω} ⊆
      {ω | x ≤ martingaleSum ξ' n ω} ∪ ⋃ k ∈ Finset.range n, {ω | y < ξ k ω} := by
    intro ω hω
    by_cases hall : ∀ k ∈ Finset.range n, ξ k ω ≤ y
    · left
      have heq : martingaleSum ξ' n ω = martingaleSum ξ n ω := by
        rw [martingaleSum_def, martingaleSum_def]
        exact Finset.sum_congr rfl fun k hk ↦ by simp only [ξ', hall k hk, ↓reduceIte]
      change x ≤ martingaleSum ξ' n ω; rwa [heq]
    · right; push Not at hall; rcases hall with ⟨k, hk, hgt⟩; exact Set.mem_iUnion₂.mpr ⟨k, hk, hgt⟩
  have h_uni := (measureReal_mono h_sub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have h_ite : (if l * y ≤ p then (0 : ℝ) else rexp (l * y) / y ^ p) * w =
      if l * y ≤ p then 0 else (rexp (l * y) / y ^ p) * w := by split_ifs <;> ring
  dsimp [cw] at h_trunc_tail; rw [h_ite] at h_trunc_tail; dsimp [K] at h_trunc_tail; linarith

/-- **Martingale Fuk–Nagaev inequality** (Fan–Grama–Liu 2017, Corollary 2.5) for `2 ≤ p`:
for any probability measure `μ`, martingale-difference sequence `X`, horizon `T`, `2 ≤ p`,
integrable `p`-th moments up to `T`, deterministic a.e. bounds `v, c_p ≥ 0` on
`∑ k < T, μ[(X k)^2 | ℱ k]` and `∑ k < T, μ[|X k|^p | ℱ k]`, and `x > 0`,
`μ.real {ω | x ≤ martingaleSum X T ω} ≤ rexp (-x^2 / (2 * V)) + (1 + 2 / p)^p * c_p / x^p`
with `V = ((p + 2)^2 * rexp p / 4) * v`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_le_fukNagaev
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp : 2 ≤ p) (T : ℕ)
    (hp_int : ∀ k < T, Integrable (fun ω ↦ |X k ω| ^ p) μ)
    {v c_p : ℝ} (hv0 : 0 ≤ v) (hcp0 : 0 ≤ c_p)
    (hv : (∑ k ∈ Finset.range T, μ[fun ω ↦ (X k ω) ^ 2 | ℱ k]) ≤ᵐ[μ] fun _ ↦ v)
    (hcp : (∑ k ∈ Finset.range T, μ[fun ω ↦ |X k ω| ^ p | ℱ k]) ≤ᵐ[μ] fun _ ↦ c_p)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ martingaleSum X T ω} ≤
      rexp (-x ^ 2 / (2 * (((p + 2) ^ 2 * rexp p / 4) * v))) +
        (1 + 2 / p) ^ p * c_p / x ^ p := by
  have hV_eq : ((p + 2) ^ 2 * rexp p / 4) * v = (1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v := by ring
  rw [hV_eq]
  have hsq : ∀ k < T, Integrable (fun ω ↦ (X k ω) ^ 2) μ := fun k hk ↦
    integrable_sq_of_integrable_abs_rpow hp
      ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable (hp_int k hk)
  set C_term := (1 + 2 / p) ^ p * c_p / x ^ p
  have hC_nn : 0 ≤ C_term := by dsimp [C_term]; positivity
  have hprob : ∀ s : Set Ω, μ.real s ≤ 1 := fun s ↦
    (measureReal_mono (Set.subset_univ s) (measure_ne_top μ _)).trans_eq probReal_univ
  by_cases hC_ge : 1 ≤ C_term
  · exact (hprob _).trans
      (by linarith [exp_pos (-x ^ 2 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v)))])
  · push Not at hC_ge
    rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · simp only [mul_zero, div_zero, exp_zero]; exact (hprob _).trans (by linarith)
    · rcases eq_or_lt_of_le hcp0 with rfl | hcp_pos
      · set K := (rexp p - 1 - p) / p ^ 2
        have hK_pos : 0 < K := quadConst_pos hp
        set l : ℝ := x / (2 * K * v)
        have htr := fukNagaev_trunc_tail_bound hX T hp hp_int hsq hv hcp
          (x := x) (y := x) (l := l) hx (by dsimp [l]; positivity)
        have hquad : -l * x + K * l ^ 2 * v = -(x ^ 2 / (4 * K * v)) := by
          dsimp [l]; field_simp [hK_pos.ne', hv_pos.ne']; ring
        have h2V : 4 * K * v ≤ 2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v) := by
          have h4K : 4 * K ≤ rexp p := by linarith [quadConst_le_exp_div_four hp]
          have h16 : (4 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
          calc 4 * K * v ≤ rexp p * v := mul_le_mul_of_nonneg_right h4K hv_pos.le
            _ ≤ ((1 / 2 : ℝ) * (p + 2) ^ 2) * (rexp p * v) :=
                le_mul_of_one_le_left (mul_nonneg (exp_pos p).le hv_pos.le) (by linarith)
            _ = 2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v) := by ring
        have h_exp : -(x ^ 2 / (4 * K * v)) ≤
            -x ^ 2 / (2 * ((1 / 4 : ℝ) * (p + 2) ^ 2 * rexp p * v)) := by
          rw [neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) h2V)
        simp only [zero_div, zero_add, mul_zero, ite_self, add_zero] at htr
        rw [hquad] at htr
        exact htr.trans ((exp_le_exp.mpr h_exp).trans (by linarith))
      · rcases fukNagaev_real_opt hp hv_pos hcp_pos hx hC_ge with ⟨y, hy, l, hl, hopt⟩
        exact (fukNagaev_trunc_tail_bound hX T hp hp_int hsq hv hcp hy hl).trans hopt

private lemma ae_nonneg_sum_condExp_sq {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (T : ℕ) :
    0 ≤ᵐ[μ] ∑ k ∈ Finset.range T, μ[fun ω ↦ (X k ω) ^ 2 | ℱ k] := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range T : Set ℕ), 0 ≤ μ[fun ω' ↦ (X k ω') ^ 2 | ℱ k] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [hall] with ω hω
  simp only [Pi.zero_apply, Finset.sum_apply]; exact Finset.sum_nonneg fun k hk ↦ hω k hk

private lemma ae_nonneg_sum_condExp_abs_rpow {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (p : ℝ) (T : ℕ) :
    0 ≤ᵐ[μ] ∑ k ∈ Finset.range T, μ[fun ω ↦ |X k ω| ^ p | ℱ k] := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range T : Set ℕ), 0 ≤ μ[fun ω' ↦ |X k ω'| ^ p | ℱ k] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      condExp_nonneg (ae_of_all _ fun _ ↦ rpow_nonneg (abs_nonneg _) p)
  filter_upwards [hall] with ω hω
  simp only [Pi.zero_apply, Finset.sum_apply]; exact Finset.sum_nonneg fun k hk ↦ hω k hk

/-- Essential-supremum (`MeasureTheory.essSup`) form of the martingale Fuk–Nagaev inequality,
matching Fan–Grama–Liu (2017, Corollary 2.5) and `Appendix_D.tex`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_le_fukNagaev_essSup
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp : 2 ≤ p) (T : ℕ)
    (hp_int : ∀ k < T, Integrable (fun ω ↦ |X k ω| ^ p) μ)
    (hv_bdd : IsBoundedUnder (· ≤ ·) (ae μ)
      (∑ k ∈ Finset.range T, μ[fun ω ↦ (X k ω) ^ 2 | ℱ k]))
    (hcp_bdd : IsBoundedUnder (· ≤ ·) (ae μ)
      (∑ k ∈ Finset.range T, μ[fun ω ↦ |X k ω| ^ p | ℱ k]))
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ martingaleSum X T ω} ≤
      rexp (-x ^ 2 / (2 * (((p + 2) ^ 2 * rexp p / 4) *
          essSup (∑ k ∈ Finset.range T, μ[fun ω ↦ (X k ω) ^ 2 | ℱ k]) μ))) +
        (1 + 2 / p) ^ p *
          essSup (∑ k ∈ Finset.range T, μ[fun ω ↦ |X k ω| ^ p | ℱ k]) μ / x ^ p := by
  have hv_ae := ae_le_essSup hv_bdd; have hcp_ae := ae_le_essSup hcp_bdd
  have hv0 : 0 ≤ essSup (∑ k ∈ Finset.range T, μ[fun ω ↦ (X k ω) ^ 2 | ℱ k]) μ := by
    obtain ⟨_, h0, hle⟩ := ((ae_nonneg_sum_condExp_sq (ℱ := ℱ) X T).and hv_ae).exists
    exact h0.trans hle
  have hcp0 : 0 ≤ essSup (∑ k ∈ Finset.range T, μ[fun ω ↦ |X k ω| ^ p | ℱ k]) μ := by
    obtain ⟨_, h0, hle⟩ := ((ae_nonneg_sum_condExp_abs_rpow (ℱ := ℱ) X p T).and hcp_ae).exists
    exact h0.trans hle
  exact hX.measureReal_martingaleSum_ge_le_fukNagaev hp T hp_int hv0 hcp0 hv_ae hcp_ae hx

/-- Symmetric lower-tail martingale Fuk–Nagaev inequality via `-X`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_le_neg_le_fukNagaev
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp : 2 ≤ p) (T : ℕ)
    (hp_int : ∀ k < T, Integrable (fun ω ↦ |X k ω| ^ p) μ)
    {v c_p : ℝ} (hv0 : 0 ≤ v) (hcp0 : 0 ≤ c_p)
    (hv : (∑ k ∈ Finset.range T, μ[fun ω ↦ (X k ω) ^ 2 | ℱ k]) ≤ᵐ[μ] fun _ ↦ v)
    (hcp : (∑ k ∈ Finset.range T, μ[fun ω ↦ |X k ω| ^ p | ℱ k]) ≤ᵐ[μ] fun _ ↦ c_p)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | martingaleSum X T ω ≤ -x} ≤
      rexp (-x ^ 2 / (2 * (((p + 2) ^ 2 * rexp p / 4) * v))) +
        (1 + 2 / p) ^ p * c_p / x ^ p := by
  have hneg := hX.neg.measureReal_martingaleSum_ge_le_fukNagaev hp T
    (fun k hk ↦ by simpa only [abs_neg] using hp_int k hk) hv0 hcp0
    (by filter_upwards [hv] with ω hω; simpa only [neg_sq] using hω)
    (by filter_upwards [hcp] with ω hω; simpa only [abs_neg] using hω) hx
  rwa [show {ω | x ≤ martingaleSum (fun k ω ↦ -X k ω) T ω} = {ω | martingaleSum X T ω ≤ -x} by
    ext ω; simp only [Set.mem_ofPred_eq, martingaleSum_def, Finset.sum_neg_distrib, le_neg]] at hneg

/-- Two-sided martingale Fuk–Nagaev inequality for `|martingaleSum X T ω|`. -/
theorem IsMartingaleDifference.measureReal_abs_martingaleSum_ge_le_fukNagaev
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp : 2 ≤ p) (T : ℕ)
    (hp_int : ∀ k < T, Integrable (fun ω ↦ |X k ω| ^ p) μ)
    {v c_p : ℝ} (hv0 : 0 ≤ v) (hcp0 : 0 ≤ c_p)
    (hv : (∑ k ∈ Finset.range T, μ[fun ω ↦ (X k ω) ^ 2 | ℱ k]) ≤ᵐ[μ] fun _ ↦ v)
    (hcp : (∑ k ∈ Finset.range T, μ[fun ω ↦ |X k ω| ^ p | ℱ k]) ≤ᵐ[μ] fun _ ↦ c_p)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ |martingaleSum X T ω|} ≤
      2 * (rexp (-x ^ 2 / (2 * (((p + 2) ^ 2 * rexp p / 4) * v))) +
        (1 + 2 / p) ^ p * c_p / x ^ p) := by
  have h_sub : {ω | x ≤ |martingaleSum X T ω|} ⊆
      {ω | x ≤ martingaleSum X T ω} ∪ {ω | martingaleSum X T ω ≤ -x} := fun ω hω ↦ by
    change x ≤ |martingaleSum X T ω| at hω
    rcases le_abs.mp hω with h | h <;> [exact Or.inl h; exact Or.inr (le_neg.mp h)]
  have h1 := hX.measureReal_martingaleSum_ge_le_fukNagaev hp T hp_int hv0 hcp0 hv hcp hx
  have h2 := hX.measureReal_martingaleSum_le_neg_le_fukNagaev hp T hp_int hv0 hcp0 hv hcp hx
  calc μ.real {ω | x ≤ |martingaleSum X T ω|}
      ≤ μ.real ({ω | x ≤ martingaleSum X T ω} ∪ {ω | martingaleSum X T ω ≤ -x}) :=
        measureReal_mono h_sub (measure_ne_top μ _)
    _ ≤ μ.real {ω | x ≤ martingaleSum X T ω} + μ.real {ω | martingaleSum X T ω ≤ -x} :=
        measureReal_union_le _ _
    _ ≤ _ := by linarith

end MartingaleFukNagaev

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witness

private def boolFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else ⊤
  mono' _ _ hij := by dsimp only; split_ifs <;> simp_all
  le' k := by split_ifs <;> [exact bot_le; exact le_rfl]

private def skewedBoolMeasure (m : ℕ) (hm : 2 ≤ m) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false
    ⟨(1 : ℝ) / m, ⟨by positivity,
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)⟩⟩

private instance (m : ℕ) (hm : 2 ≤ m) : IsProbabilityMeasure (skewedBoolMeasure m hm) := by
  dsimp [skewedBoolMeasure]; infer_instance

private def skewedBoolDiff (m : ℕ) (k : ℕ) (ω : Bool) : ℝ :=
  if k = 0 then (if ω then (m : ℝ) - 1 else -1) else 0

private lemma skewed_bool_md (m : ℕ) (hm : 2 ≤ m) :
    IsMartingaleDifference (skewedBoolDiff m) boolFiltration (skewedBoolMeasure m hm) ∧
      (∑ k ∈ Finset.range 1, (skewedBoolMeasure m hm)[fun ω ↦ (skewedBoolDiff m k ω) ^ 2 |
          boolFiltration k] ≤ᵐ[skewedBoolMeasure m hm] fun _ ↦ (m : ℝ) - 1) ∧
      (skewedBoolMeasure m hm).real {ω | (m : ℝ) - 1 ≤ martingaleSum (skewedBoolDiff m) 1 ω} =
        1 / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_gt : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  refine ⟨isMartingaleDifference_iff.mpr ⟨fun k ↦ ?_, fun _ ↦ Integrable.of_finite, fun k ↦ ?_⟩,
      ?_, ?_⟩
  · have : boolFiltration (k + 1) = (⊤ : MeasurableSpace Bool) := by simp [boolFiltration]
    rw [this]; exact (measurable_of_countable _).stronglyMeasurable
  · cases k with
    | zero =>
      change (skewedBoolMeasure m hm)[skewedBoolDiff m 0 | ⊥] =ᵐ[skewedBoolMeasure m hm] 0
      rw [condExp_bot]; refine ae_of_all _ fun _ ↦ ?_
      dsimp [skewedBoolMeasure]; rw [ProbabilityTheory.integral_bernoulliMeasure]
      dsimp [skewedBoolDiff]; field_simp [hm_ne]; ring
    | succ k =>
      have : skewedBoolDiff m (k + 1) = 0 := funext fun _ ↦ by simp [skewedBoolDiff]
      rw [this, condExp_zero]
  · simp only [Finset.sum_range_one]
    change (skewedBoolMeasure m hm)[fun ω ↦ (skewedBoolDiff m 0 ω) ^ 2 | ⊥] ≤ᵐ[
      skewedBoolMeasure m hm] fun _ ↦ (m : ℝ) - 1
    rw [condExp_bot]; refine ae_of_all _ fun _ ↦ le_of_eq ?_
    dsimp [skewedBoolMeasure]; rw [ProbabilityTheory.integral_bernoulliMeasure]
    dsimp [skewedBoolDiff]; field_simp [hm_ne]; ring
  · have hset : {ω | (m : ℝ) - 1 ≤ martingaleSum (skewedBoolDiff m) 1 ω} = {true} := by
      ext ω; cases ω <;> simp [martingaleSum_def, skewedBoolDiff]; linarith
    rw [hset, skewedBoolMeasure, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
      _ (measurableSet_singleton true) rfl (by simp)]

private lemma fukNagaev_exp_le_037 {n : ℝ} (hn : 60 ≤ n) :
    rexp (-n ^ 2 / (2 * (((2 + 2) ^ 2 * rexp 2 / 4) * n))) ≤ 0.37 := by
  have h2 : rexp 2 < 7.4 := exp_two_lt
  have hden : 2 * (((2 + 2) ^ 2 * rexp 2 / 4) * n) < 60 * n := by nlinarith [exp_pos 2]
  have harg : -n ^ 2 / (2 * (((2 + 2) ^ 2 * rexp 2 / 4) * n)) ≤ -1 := by
    rw [neg_div, neg_le_neg_iff, one_le_div (by positivity)]; nlinarith
  exact (exp_le_exp.mpr harg).trans exp_neg_one_lt_037.le

/-- Non-vacuity witness on a skewed Bernoulli space over `Bool`: a martingale-difference sequence
with `p = 2`, `v = 99`, `c_p = 99`, and `x = 99` satisfies `0 < μ.real {99 ≤ martingaleSum d 1}`,
the Fuk–Nagaev tail bound holds, and the upper bound is strictly less than `1`. -/
theorem exists_nontrivial_fukNagaev_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsMartingaleDifference d ℱ μ ∧
      (∑ k ∈ Finset.range 1, μ[fun ω ↦ (d k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ (99 : ℝ)) ∧
      (∑ k ∈ Finset.range 1, μ[fun ω ↦ |d k ω| ^ (2 : ℝ) | ℱ k] ≤ᵐ[μ] fun _ ↦ (99 : ℝ)) ∧
      0 < μ.real {ω | 99 ≤ martingaleSum d 1 ω} ∧
      μ.real {ω | 99 ≤ martingaleSum d 1 ω} ≤
        rexp (-(99 : ℝ) ^ 2 / (2 * ((((2 : ℝ) + 2) ^ 2 * rexp 2 / 4) * 99))) +
          (1 + 2 / (2 : ℝ)) ^ (2 : ℝ) * 99 / 99 ^ (2 : ℝ) ∧
      rexp (-(99 : ℝ) ^ 2 / (2 * ((((2 : ℝ) + 2) ^ 2 * rexp 2 / 4) * 99))) +
        (1 + 2 / (2 : ℝ)) ^ (2 : ℝ) * 99 / 99 ^ (2 : ℝ) < 1 := by
  obtain ⟨hd, hv_le, hmeas⟩ := skewed_bool_md 100 (by norm_num)
  rw [show ((100 : ℕ) : ℝ) - 1 = 99 by norm_num] at hv_le hmeas
  have hw_le : ∑ k ∈ Finset.range 1,
      (skewedBoolMeasure 100 (by norm_num))[fun ω ↦ |skewedBoolDiff 100 k ω| ^ (2 : ℝ) |
        boolFiltration k] ≤ᵐ[skewedBoolMeasure 100 (by norm_num)] fun _ ↦ (99 : ℝ) := by
    filter_upwards [hv_le] with ω hω
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs] using hω
  have hpow : (1 + 2 / (2 : ℝ)) ^ (2 : ℝ) * 99 / 99 ^ (2 : ℝ) = 4 / 99 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
  exact ⟨skewedBoolMeasure 100 (by norm_num), boolFiltration, skewedBoolDiff 100, inferInstance, hd,
    hv_le, hw_le, by linarith,
    hd.measureReal_martingaleSum_ge_le_fukNagaev le_rfl 1 (fun _ _ ↦ Integrable.of_finite)
      (by norm_num) (by norm_num) hv_le hw_le (by norm_num),
    by linarith [fukNagaev_exp_le_037 (by norm_num : (60 : ℝ) ≤ 99)]⟩

/-- Sharpness witness on `Bool`: dropping conditional centering (`IsMartingaleDifference`) causes
the Fuk–Nagaev inequality to fail (the constant `+1` sequence reaches `T = 100` with probability
`1`, strictly exceeding the bound `< 1`). -/
theorem exists_not_isMartingaleDifference_fukNagaev_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ ¬ IsMartingaleDifference d ℱ μ ∧
      (∑ k ∈ Finset.range 100, μ[fun ω ↦ (d k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ (100 : ℝ)) ∧
      (∑ k ∈ Finset.range 100, μ[fun ω ↦ |d k ω| ^ (2 : ℝ) | ℱ k] ≤ᵐ[μ] fun _ ↦ (100 : ℝ)) ∧
      rexp (-(100 : ℝ) ^ 2 / (2 * ((((2 : ℝ) + 2) ^ 2 * rexp 2 / 4) * 100))) +
          (1 + 2 / (2 : ℝ)) ^ (2 : ℝ) * 100 / 100 ^ (2 : ℝ) <
        μ.real {ω | 100 ≤ martingaleSum d 100 ω} := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let d : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hnot : ¬ IsMartingaleDifference d boolFiltration μ := fun h ↦ by
    have h1 : ∫ ω, d 0 ω ∂μ = 1 := by
      rw [show d 0 = fun _ ↦ (1 : ℝ) from rfl, integral_const, probReal_univ, smul_eq_mul, mul_one]
    have h2 : ∫ ω, d 0 ω ∂μ = 0 := by
      rw [← integral_condExp (boolFiltration.le 0), integral_congr_ae (h.condExp_ae_eq_zero 0)]
      simp
    linarith
  have hv_le : ∑ k ∈ Finset.range 100, μ[fun ω ↦ (d k ω) ^ 2 | boolFiltration k] ≤ᵐ[μ]
      fun _ ↦ (100 : ℝ) := ae_of_all _ fun ω ↦ by
    have hc : ∀ k, μ[fun ω' ↦ (d k ω') ^ 2 | boolFiltration k] ω = 1 := fun k ↦ by
      rw [show (fun ω' : Bool ↦ (d k ω') ^ 2) = fun _ ↦ (1 : ℝ) by simp [d],
        condExp_const (boolFiltration.le k) (1 : ℝ)]
    calc (∑ k ∈ Finset.range 100, μ[fun ω' ↦ (d k ω') ^ 2 | boolFiltration k]) ω
        = ∑ k ∈ Finset.range 100, μ[fun ω' ↦ (d k ω') ^ 2 | boolFiltration k] ω := by simp
      _ = ∑ _k ∈ Finset.range 100, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ hc k
      _ ≤ 100 := by simp
  have hw_le : ∑ k ∈ Finset.range 100, μ[fun ω ↦ |d k ω| ^ (2 : ℝ) | boolFiltration k] ≤ᵐ[μ]
      fun _ ↦ (100 : ℝ) := by
    filter_upwards [hv_le] with ω hω
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs] using hω
  have hmeas : μ.real {ω | 100 ≤ martingaleSum d 100 ω} = 1 := by
    rw [show {ω | (100 : ℝ) ≤ martingaleSum d 100 ω} = Set.univ by
      ext ω; simp [martingaleSum_def, d]; norm_num, probReal_univ]
  have hpow : (1 + 2 / (2 : ℝ)) ^ (2 : ℝ) * 100 / 100 ^ (2 : ℝ) = 4 / 100 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
  exact ⟨μ, boolFiltration, d, inferInstance, hnot, hv_le, hw_le,
    by linarith [fukNagaev_exp_le_037 (by norm_num : (60 : ℝ) ≤ 100)]⟩

/-- Sharpness witness on `Bool`: omitting the `p`-th moment term `(1 + 2 / p)^p * c_p / x^p`
causes the pure Gaussian bound `exp (-x^2 / (2 * V))` to fail for heavy-tailed martingale
differences. -/
theorem exists_fukNagaev_without_moment_term_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsMartingaleDifference d ℱ μ ∧
      (∑ k ∈ Finset.range 1, μ[fun ω ↦ (d k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ (999 : ℝ)) ∧
      rexp (-(999 : ℝ) ^ 2 / (2 * ((((2 : ℝ) + 2) ^ 2 * rexp 2 / 4) * 999))) <
        μ.real {ω | 999 ≤ martingaleSum d 1 ω} := by
  obtain ⟨hd, hv_le, hmeas⟩ := skewed_bool_md 1000 (by norm_num)
  rw [show ((1000 : ℕ) : ℝ) - 1 = 999 by norm_num] at hv_le hmeas
  have hexp_lt : rexp (-(999 : ℝ) ^ 2 / (2 * ((((2 : ℝ) + 2) ^ 2 * rexp 2 / 4) * 999))) <
      1 / 1000 := by
    have h2 : rexp 2 < 7.4 := exp_two_lt
    have hden : 2 * ((((2 : ℝ) + 2) ^ 2 * rexp 2 / 4) * 999) < 60 * 999 := by nlinarith [exp_pos 2]
    have harg : -(999 : ℝ) ^ 2 / (2 * ((((2 : ℝ) + 2) ^ 2 * rexp 2 / 4) * 999)) < -16 := by
      rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]; nlinarith
    have he4 : (54 : ℝ) < rexp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, exp_add]; nlinarith [exp_two_gt]
    have he8 : (2900 : ℝ) < rexp 8 := by
      rw [show (8 : ℝ) = 4 + 4 by norm_num, exp_add]; nlinarith [exp_pos 4]
    have he16 : (1000 : ℝ) < rexp 16 := by
      rw [show (16 : ℝ) = 8 + 8 by norm_num, exp_add]; nlinarith [exp_pos 8]
    have h16 : rexp (-16 : ℝ) ≤ 1 / 1000 := by
      rw [exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) he16.le
    exact (exp_lt_exp.mpr harg).trans_le h16
  exact ⟨skewedBoolMeasure 1000 (by norm_num), boolFiltration, skewedBoolDiff 1000,
    inferInstance, hd, hv_le, by linarith⟩

end Witness

end MeasureTheory

end
