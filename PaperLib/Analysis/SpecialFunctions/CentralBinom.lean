module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries

/-!
# Normalized Central Binomial Coefficients, Wallis Bounds, and Half-Integer Binomial Series

This module defines the normalized central binomial sequence `Real.centralBinomHalf`
($c_m = \binom{2m}{m} / 4^m$) on top of `Nat.centralBinom`, `Ring.choose`, and
`Polynomial.ascPochhammer`, and develops its strict anti-monotonicity, rising-factorial and
half-integer binomial identities, sharp two-sided Wallis inequalities, series divergence, Cauchy
self-convolution, boundary $\ell^1$-norm $\sum_{m=0}^\infty |\binom{1/2}{m}| = 2$, and Newton
half-power generating series on $(-1, 1)$.

## Main declarations

* `Real.centralBinomHalf`, `Real.centralBinomHalf_def`, `Real.centralBinomHalf_zero`,
  `Real.centralBinomHalf_one`, `Real.centralBinomHalf_two`, `Real.strictAnti_centralBinomHalf`,
  `Real.centralBinomHalf_le_one`, `Real.centralBinomHalf_lt_one`.
* `Real.centralBinomHalf_eq_ascPochhammer_div_factorial`,
  `Real.centralBinomHalf_eq_neg_one_pow_mul_choose`,
  `Real.centralBinomHalf_eq_choose_sub_one_half`, `Real.centralBinomHalf_eq_ringChoose`,
  `Real.ringChoose_one_half`, `Real.abs_ringChoose_one_half_succ`.
* `Real.centralBinomHalf_le_inv_sqrt`, `Real.inv_two_mul_sqrt_le_centralBinomHalf`,
  `Real.tendsto_centralBinomHalf_atTop`, `Real.not_summable_centralBinomHalf`.
* `Real.sum_range_centralBinomHalf_mul`, `Real.summable_abs_ringChoose_one_half`,
  `Real.tsum_abs_ringChoose_one_half`, `Real.hasSum_centralBinomHalf_mul_pow`,
  `Real.hasSum_ringChoose_one_half_mul_pow`.

## References

* Xiaodong Cao, Hongmin Xu, Xu You, *Multiple-correction and Faster Approximation*,
  arXiv:1409.0968 (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Real

/-- The normalized central binomial coefficient `c_m = 4 ^ (-m) * (2 * m).choose m`. -/
def centralBinomHalf (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / 4 ^ m

/-- Defining formula for `Real.centralBinomHalf`. -/
theorem centralBinomHalf_def (m : ℕ) : centralBinomHalf m = (Nat.centralBinom m : ℝ) / 4 ^ m :=
  (rfl)

/-- Origin value `c_0 = 1`. -/
@[simp, grind =]
theorem centralBinomHalf_zero : centralBinomHalf 0 = 1 := by simp [centralBinomHalf]

/-- First value `c_1 = 1 / 2`. -/
@[simp, grind =]
theorem centralBinomHalf_one : centralBinomHalf 1 = 1 / 2 := by
  norm_num [centralBinomHalf, Nat.centralBinom_eq_two_mul_choose]

/-- Second value `c_2 = 3 / 8`. -/
@[simp, grind =]
theorem centralBinomHalf_two : centralBinomHalf 2 = 3 / 8 := by
  have h2 : Nat.centralBinom 2 = 6 := rfl
  rw [centralBinomHalf_def, h2]; norm_num

/-- Every normalized central binomial coefficient `Real.centralBinomHalf m` is strictly positive. -/
theorem centralBinomHalf_pos (m : ℕ) : 0 < centralBinomHalf m := by
  rw [centralBinomHalf_def]
  have hm : (0 : ℝ) < (Nat.centralBinom m : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos m)
  positivity

/-- Since `c_m > 0`, `|c_m| = c_m`. -/
@[simp, grind =]
theorem abs_centralBinomHalf (m : ℕ) : |centralBinomHalf m| = centralBinomHalf m :=
  abs_of_pos (centralBinomHalf_pos m)

/-- Linear recurrence `2 * (m + 1) * c_{m + 1} = (2 * m + 1) * c_m`. -/
theorem two_mul_succ_mul_centralBinomHalf_succ (m : ℕ) :
    2 * (m + 1 : ℝ) * centralBinomHalf (m + 1) = (2 * m + 1 : ℝ) * centralBinomHalf m := by
  rw [centralBinomHalf_def, centralBinomHalf_def, pow_succ']
  have h := congr_arg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ m)
  push_cast at h; linear_combination (2 * (4 : ℝ) ^ m)⁻¹ * h

/-- Ratio recurrence `c_{m + 1} = (2 * m + 1) / (2 * (m + 1)) * c_m`. -/
@[grind =]
theorem centralBinomHalf_succ (m : ℕ) :
    centralBinomHalf (m + 1) = (2 * (m : ℝ) + 1) / (2 * (m + 1 : ℝ)) * centralBinomHalf m := by
  have hm : (2 * (m + 1 : ℝ)) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hm, mul_comm, two_mul_succ_mul_centralBinomHalf_succ]

/-- Telescoping increment identity `c_m - c_{m + 1} = c_m / (2 * (m + 1))`. -/
theorem centralBinomHalf_sub_succ (m : ℕ) :
    centralBinomHalf m - centralBinomHalf (m + 1) = centralBinomHalf m / (2 * (m + 1 : ℝ)) := by
  rw [centralBinomHalf_succ]; field_simp; ring

/-- The sequence `Real.centralBinomHalf` is strictly decreasing on `ℕ`. -/
theorem strictAnti_centralBinomHalf : StrictAnti centralBinomHalf :=
  strictAnti_nat_of_succ_lt fun m ↦ by
    linarith [centralBinomHalf_sub_succ m,
      div_pos (centralBinomHalf_pos m) (by positivity : (0 : ℝ) < 2 * (m + 1 : ℝ))]

/-- Upper bound `Real.centralBinomHalf m ≤ 1` for every `m : ℕ`. -/
theorem centralBinomHalf_le_one (m : ℕ) : centralBinomHalf m ≤ 1 :=
  centralBinomHalf_zero ▸ strictAnti_centralBinomHalf.antitone (Nat.zero_le m)

/-- Strict upper bound `Real.centralBinomHalf m < 1` for every `m ≥ 1`. -/
theorem centralBinomHalf_lt_one {m : ℕ} (hm : 1 ≤ m) : centralBinomHalf m < 1 :=
  centralBinomHalf_zero ▸ strictAnti_centralBinomHalf (Nat.pos_of_ne_zero (by omega))

private lemma choose_real_succ (a : ℝ) (m : ℕ) :
    Ring.choose a (m + 1) = (a - (m : ℝ)) / ((m : ℝ) + 1) * Ring.choose a m := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, smeval_mul, smeval_sub,
    smeval_X, smeval_natCast, pow_one, pow_zero, nsmul_one, Nat.factorial_succ]
  push_cast; simp only [smul_eq_mul]; field_simp

/-- Rising-factorial identity `Real.centralBinomHalf m = (1 / 2)_m / m!`. -/
theorem centralBinomHalf_eq_ascPochhammer_div_factorial (m : ℕ) :
    centralBinomHalf m = (ascPochhammer ℝ m).eval (1 / 2 : ℝ) / (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [centralBinomHalf_succ, ih, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast; field_simp [hm_ne, hm1_ne]; ring

/-- Bridge `Real.centralBinomHalf m = (-1) ^ m * Ring.choose (-1 / 2 : ℝ) m`. -/
theorem centralBinomHalf_eq_neg_one_pow_mul_choose (m : ℕ) :
    centralBinomHalf m = (-1 : ℝ) ^ m * Ring.choose (-1 / 2 : ℝ) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [centralBinomHalf_succ, ih, choose_real_succ, pow_succ]; field_simp; ring

/-- Upper-negated half-integer binomial identity
`Real.centralBinomHalf m = Ring.choose ((m : ℝ) - 1 / 2) m`. -/
theorem centralBinomHalf_eq_choose_sub_one_half (m : ℕ) :
    centralBinomHalf m = Ring.choose ((m : ℝ) - 1 / 2) m := by
  rw [centralBinomHalf_eq_neg_one_pow_mul_choose, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  congr 1; ring

/-- Closed form `Ring.choose (1 / 2 : ℝ) (m + 1) = (-1) ^ m * c_m / (2 * (m + 1))`. -/
theorem choose_one_half_succ (m : ℕ) :
    Ring.choose (1 / 2 : ℝ) (m + 1) = (-1 : ℝ) ^ m * centralBinomHalf m / (2 * (m + 1 : ℝ)) := by
  induction m with
  | zero => rw [zero_add, Ring.choose_one_right]; norm_num
  | succ m ih =>
    rw [choose_real_succ (1 / 2 : ℝ) (m + 1), ih, centralBinomHalf_succ, pow_succ]
    push_cast; field_simp; ring

/-- Exact bridge `Real.centralBinomHalf m = (-1) ^ m * (1 - 2 * m) * Ring.choose (1 / 2 : ℝ) m`. -/
theorem centralBinomHalf_eq_ringChoose (m : ℕ) :
    centralBinomHalf m = (-1 : ℝ) ^ m * (1 - 2 * (m : ℝ)) * Ring.choose (1 / 2 : ℝ) m := by
  cases m with
  | zero => simp
  | succ k =>
    have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [choose_one_half_succ, centralBinomHalf_succ, pow_succ]
    push_cast; field_simp; linear_combination -(2 * (k : ℝ) + 1) * centralBinomHalf k * h1

/-- Closed form `Ring.choose (1 / 2 : ℝ) m = (-1) ^ m * c_m / (1 - 2 * m)`. -/
theorem ringChoose_one_half (m : ℕ) :
    Ring.choose (1 / 2 : ℝ) m = (-1 : ℝ) ^ m * centralBinomHalf m / (1 - 2 * (m : ℝ)) := by
  have hne : (1 : ℝ) - 2 * (m : ℝ) ≠ 0 := fun h ↦ by
    have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (m : ℝ) = 1)
    omega
  rw [centralBinomHalf_eq_ringChoose, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul, mul_div_cancel_left₀ _ hne]

/-- Telescoping absolute-value identity `|Ring.choose (1 / 2 : ℝ) (m + 1)| = c_m - c_{m + 1}`. -/
theorem abs_ringChoose_one_half_succ (m : ℕ) :
    |Ring.choose (1 / 2 : ℝ) (m + 1)| = centralBinomHalf m - centralBinomHalf (m + 1) := by
  rw [choose_one_half_succ, centralBinomHalf_sub_succ, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_centralBinomHalf, abs_of_pos (by positivity : (0 : ℝ) < 2 * (m + 1 : ℝ))]

/-- Sharp upper Wallis bound `Real.centralBinomHalf m ≤ 1 / √(2 * m + 1)`. -/
theorem centralBinomHalf_le_inv_sqrt (m : ℕ) :
    centralBinomHalf m ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := by
  have hq : ∀ k : ℕ, (2 * (k : ℝ) + 1) * centralBinomHalf k ^ 2 ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [centralBinomHalf_succ, mul_pow, div_pow, ← mul_assoc]; push_cast
      refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans ih
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow, mul_comm]; exact hq m

/-- Sharp lower Wallis bound `1 / (2 * √m) ≤ Real.centralBinomHalf m` for `1 ≤ m`. -/
theorem inv_two_mul_sqrt_le_centralBinomHalf {m : ℕ} (hm : 1 ≤ m) :
    1 / (2 * Real.sqrt m) ≤ centralBinomHalf m := by
  have hq : 1 ≤ 4 * (m : ℝ) * centralBinomHalf m ^ 2 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num [centralBinomHalf_one]
    | succ k _ ih =>
      rw [centralBinomHalf_succ, mul_pow, div_pow, ← mul_assoc]; push_cast
      refine ih.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : 0 < 2 * Real.sqrt m := by positivity
  rw [div_le_iff₀ hpos]
  have hsq : 1 ≤ (centralBinomHalf m * (2 * Real.sqrt m)) ^ 2 :=
    hq.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring)
  nlinarith [mul_nonneg (centralBinomHalf_pos m).le hpos.le]

/-- The normalized central binomial coefficients tend to `0` at infinity. -/
theorem tendsto_centralBinomHalf_atTop : Tendsto centralBinomHalf atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m ↦ (centralBinomHalf_pos m).le) centralBinomHalf_le_inv_sqrt
  have h1 : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)

/-- The normalized central binomial series `∑' m : ℕ, centralBinomHalf m` diverges. -/
theorem not_summable_centralBinomHalf : ¬ Summable centralBinomHalf := by
  have hlow : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ centralBinomHalf m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [centralBinomHalf_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
      push_cast; rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  intro hsum
  have hharm : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun m ↦ by positivity) hlow hsum
  exact Real.not_summable_natCast_inv <| (summable_nat_add_iff 1).mp <|
    hharm.congr fun m ↦ by push_cast; simp [one_div]

/-- Telescoping evaluation `∑' m : ℕ, |Ring.choose (1 / 2 : ℝ) (m + 1)| = 1` in `HasSum` form. -/
theorem hasSum_abs_ringChoose_one_half_succ :
    HasSum (fun m : ℕ ↦ |Ring.choose (1 / 2 : ℝ) (m + 1)|) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ abs_nonneg _)]
  have hcongr : (fun n ↦ ∑ m ∈ range n, |Ring.choose (1 / 2 : ℝ) (m + 1)|) =
      fun n ↦ 1 - centralBinomHalf n := by
    ext n; simp_rw [abs_ringChoose_one_half_succ]; rw [sum_range_sub', centralBinomHalf_zero]
  rw [hcongr]; simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_centralBinomHalf_atTop

/-- The half-integer binomial sequence `m ↦ |Ring.choose (1 / 2 : ℝ) m|` is summable. -/
theorem summable_abs_ringChoose_one_half : Summable (fun m : ℕ ↦ |Ring.choose (1 / 2 : ℝ) m|) :=
  (summable_nat_add_iff 1).mp hasSum_abs_ringChoose_one_half_succ.summable

/-- Exact boundary `ℓ¹`-evaluation `∑' m : ℕ, |Ring.choose (1 / 2 : ℝ) m| = 2`. -/
theorem tsum_abs_ringChoose_one_half : (∑' m : ℕ, |Ring.choose (1 / 2 : ℝ) m|) = 2 := by
  have h := (hasSum_nat_add_iff (f := fun m : ℕ ↦ |Ring.choose (1 / 2 : ℝ) m|) 1).mp
    hasSum_abs_ringChoose_one_half_succ
  simp only [range_one, sum_singleton, Ring.choose_zero_right, abs_one] at h
  norm_num at h; exact h.tsum_eq

private lemma sum_range_linear_mul_symm (d : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    ∑ j ∈ range (n + 1), (a * (j : ℝ) + b) * d j * d (n - j) =
      (a * (n : ℝ) / 2 + b) * ∑ j ∈ range (n + 1), d j * d (n - j) := by
  have h_refl := sum_range_reflect (fun j ↦ (a * (j : ℝ) + b) * d j * d (n - j)) (n + 1)
  have h_congr : ∑ j ∈ range (n + 1),
      (a * ((n + 1 - 1 - j : ℕ) : ℝ) + b) * d (n + 1 - 1 - j) * d (n - (n + 1 - 1 - j)) =
      ∑ j ∈ range (n + 1), (a * ((n : ℝ) - (j : ℝ)) + b) * d j * d (n - j) :=
    sum_congr rfl fun j hj ↦ by
      rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by
        have := mem_range.mp hj; omega, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
  rw [h_congr] at h_refl
  have h_add : ∑ j ∈ range (n + 1), (a * ((n : ℝ) - (j : ℝ)) + b) * d j * d (n - j) +
      ∑ j ∈ range (n + 1), (a * (j : ℝ) + b) * d j * d (n - j) =
      2 * ((a * (n : ℝ) / 2 + b) * ∑ j ∈ range (n + 1), d j * d (n - j)) := by
    rw [← sum_add_distrib, ← mul_assoc, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Cauchy self-convolution
`∑ j ∈ range (m + 1), centralBinomHalf j * centralBinomHalf (m - j) = 1`. -/
theorem sum_range_centralBinomHalf_mul (m : ℕ) :
    ∑ j ∈ range (m + 1), centralBinomHalf j * centralBinomHalf (m - j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h_lhs := sum_range_linear_mul_symm centralBinomHalf (m + 1) 2 0
    rw [sum_range_succ'] at h_lhs
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_mul, Nat.cast_add, Nat.cast_one] at h_lhs
    have h_rhs := sum_range_linear_mul_symm centralBinomHalf m 2 1
    have h_eq : ∑ k ∈ range (m + 1),
        2 * (k + 1 : ℝ) * centralBinomHalf (k + 1) * centralBinomHalf (m + 1 - (k + 1)) =
        ∑ j ∈ range (m + 1), (2 * (j : ℝ) + 1) * centralBinomHalf j * centralBinomHalf (m - j) :=
      sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_add_right, two_mul_succ_mul_centralBinomHalf_succ]
    rw [h_eq, h_rhs, ih, mul_one] at h_lhs
    exact mul_left_cancel₀ (by positivity : ((m : ℝ) + 1) ≠ 0) (by linarith)

/-- Generating series `HasSum (fun m ↦ centralBinomHalf m * r ^ m) ((1 - r) ^ (-1 / 2 : ℝ))`
on `|r| < 1`. -/
theorem hasSum_centralBinomHalf_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m ↦ centralBinomHalf m * r ^ m) ((1 - r) ^ (-1 / 2 : ℝ)) := by
  have hr_ball : -r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hr
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -1 / 2)).hasSum hr_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [centralBinomHalf_eq_neg_one_pow_mul_choose, neg_eq_neg_one_mul r, mul_pow]; ring

/-- Newton's half-power series `HasSum (fun m ↦ Ring.choose (1 / 2 : ℝ) m * r ^ m) √(1 + r)`
on `|r| < 1`. -/
theorem hasSum_ringChoose_one_half_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m ↦ Ring.choose (1 / 2 : ℝ) m * r ^ m) (Real.sqrt (1 + r)) := by
  have hr_ball : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]; exact ENNReal.ofReal_lt_one.mpr hr
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 / 2)).hasSum hr_ball
  rw [zero_add, ← Real.sqrt_eq_rpow] at h
  exact h.congr_fun fun m ↦ by
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

end Real

end
