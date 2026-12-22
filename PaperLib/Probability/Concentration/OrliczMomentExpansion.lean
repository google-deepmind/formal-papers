module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Orlicz Exponential-Squared Taylor Expansion and Small-Argument Bounds

This module defines the Taylor remainder decomposition and piecewise quadratic splitting weights
underlying the Leskelä–Zhukov (2026, *Electronic Communications in Probability*, Theorem 1.1) sharp
sub-Gaussian variance proxy $\log 2$ under the exponential-squared Orlicz bound
$\mathbb{E}[\exp(X^2)] \le 2$.

It sets up the point-mass normalized exponential weight `ProbabilityTheory.orliczExpWeight`, the
even/odd Taylor gap coefficients `ProbabilityTheory.orliczEvenGap` and
`ProbabilityTheory.orliczOddGap`, the non-overlapping splitting weights
`ProbabilityTheory.orliczSplitWeight` / `ProbabilityTheory.orliczSplitRem`, polynomial lower
bounds on `orliczExpWeight`, and the quadratic discriminant inequality in the small-argument regime
$x^2 / \log 2 \le 1$.

## Main declarations

- `ProbabilityTheory.orliczExpWeight`: normalized exponential-squared Orlicz weight
  $1 + (\exp(x^2)/2 - 1)/\log 2$.
- `ProbabilityTheory.orliczEvenGap`, `ProbabilityTheory.orliczOddGap`: even and odd Taylor
  remainder coefficients comparing $\exp(tx) - 1 - \frac{\sinh(t\sqrt{\log 2})}{\sqrt{\log 2}} x$
  against $(\exp(\frac{\log 2}{2} t^2) - 1)\,\mathrm{orliczExpWeight}(x)$.
- `ProbabilityTheory.orliczSplitWeight`, `ProbabilityTheory.orliczSplitRem`: piecewise splitting
  weights partitioning each even Taylor coefficient across adjacent quadratic forms, together with
  their evaluation (`_zero`, `_one`, `_two`, `_three`, `_add_four`, `_succ`), `[0, 1]` bounds,
  and partition-of-unity identity `orliczSplitRem_add_weight`.
- `ProbabilityTheory.orliczPolyCoeff`, `ProbabilityTheory.orliczCenterCoeff`: power-series and
  centered rational coefficients, together with their evaluation (`_zero`, `_succ`, `_eq`),
  nonnegativity, recurrence ratios (`_ratio`), `orliczEvenGap_eq_scale`, Taylor series domination
  `orliczExpWeight_ge_poly`, and eventual dominance `orliczCenterCoeff_le_polyCoeff` ($k \ge 6$).
- `ProbabilityTheory.orliczEvenGap_one_ge`,
  `ProbabilityTheory.orliczEvenGap_ge_of_sq_div_log_two_le_one`,
  `ProbabilityTheory.orliczDiscriminant_of_sq_div_log_two_le_one`: small-argument lower bounds and
  discriminant verification on $x^2 / \log 2 \le 1$.

## References

* Tianyi Ma, Kabir A. Verchand, Chao Gao, Richard J. Samworth, *Adaptive confidence intervals
  with missing data*, arXiv:2609.28336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Real Set

namespace ProbabilityTheory

/-! ### Normalized Orlicz Weight and Taylor Gap Coefficients -/

/-- Normalized exponential-squared Orlicz weight $1 + (\exp(x^2)/2 - 1) / \log 2$. -/
def orliczExpWeight (x : ℝ) : ℝ :=
  1 + (Real.exp (x ^ 2) / 2 - 1) / Real.log 2

/-- Unfolding identity for `ProbabilityTheory.orliczExpWeight`. -/
theorem orliczExpWeight_eq (x : ℝ) :
    orliczExpWeight x = 1 + (Real.exp (x ^ 2) / 2 - 1) / Real.log 2 := by
  unfold orliczExpWeight; rfl

private lemma orliczExpWeight_eq_shift (x : ℝ) :
    orliczExpWeight x =
      1 + (Real.exp (Real.log 2 * (x ^ 2 / Real.log 2 - 1)) - 1) / Real.log 2 := by
  rw [orliczExpWeight_eq]
  have hL : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpow : x ^ 2 = Real.log 2 * (x ^ 2 / Real.log 2 - 1) + Real.log 2 := by
    field_simp [hL]; ring
  conv_lhs => rw [hpow]
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h2 : Real.exp (Real.log 2 * (x ^ 2 / Real.log 2 - 1)) * 2 / 2 =
      Real.exp (Real.log 2 * (x ^ 2 / Real.log 2 - 1)) := by ring
  rw [h2]

private lemma orliczExpWeight_eq_u (x : ℝ) :
    orliczExpWeight x =
      (1 - 1 / (2 * Real.log 2)) +
        (Real.exp (Real.log 2 * (x ^ 2 / Real.log 2)) - 1) / (2 * Real.log 2) := by
  rw [orliczExpWeight_eq]
  have hL : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [mul_div_cancel₀ _ hL]
  field_simp [hL]
  ring

private lemma log_two_bounds : (693 / 1000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma one_sub_inv_two_log_two_pos : 0 < 1 - 1 / (2 * Real.log 2) := by
  have hL := log_two_bounds.1
  have h2 : 1 / (2 * Real.log 2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

private lemma orliczExpWeight_pos (x : ℝ) : 0 < orliczExpWeight x := by
  rw [orliczExpWeight_eq_u]
  have h1 := one_sub_inv_two_log_two_pos
  have hL := Real.log_pos one_lt_two
  have hexp : 1 ≤ Real.exp (Real.log 2 * (x ^ 2 / Real.log 2)) :=
    Real.one_le_exp (mul_nonneg hL.le (div_nonneg (sq_nonneg x) hL.le))
  have h2 : 0 ≤ (Real.exp (Real.log 2 * (x ^ 2 / Real.log 2)) - 1) / (2 * Real.log 2) :=
    div_nonneg (sub_nonneg.mpr hexp) (by linarith)
  linarith

/-- Even Taylor gap coefficient at index `m` comparing $\exp(\frac{\log 2}{2} t^2)$ against
$\cosh(tx)$. -/
def orliczEvenGap (x : ℝ) (m : ℕ) : ℝ :=
  (Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * orliczExpWeight x -
    x ^ (2 * m) / ((2 * m).factorial : ℝ)

/-- Unfolding identity for `ProbabilityTheory.orliczEvenGap`. -/
theorem orliczEvenGap_eq (x : ℝ) (m : ℕ) :
    orliczEvenGap x m =
      (Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * orliczExpWeight x -
        x ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  unfold orliczEvenGap; rfl

/-- Odd Taylor gap coefficient at index `m` comparing $\sinh(tx)$ against
$\frac{\sinh(t\sqrt{\log 2})}{\sqrt{\log 2}} x$. -/
def orliczOddGap (x : ℝ) (m : ℕ) : ℝ :=
  x * (x ^ (2 * m) - Real.log 2 ^ m) / ((2 * m + 1).factorial : ℝ)

/-- Unfolding identity for `ProbabilityTheory.orliczOddGap`. -/
theorem orliczOddGap_eq (x : ℝ) (m : ℕ) :
    orliczOddGap x m =
      x * (x ^ (2 * m) - Real.log 2 ^ m) / ((2 * m + 1).factorial : ℝ) := by
  unfold orliczOddGap; rfl

/-- Piecewise quadratic splitting weights partitioning even Taylor gap terms across adjacent
quadratic forms. -/
def orliczSplitWeight : ℕ → ℝ
  | 0 => 1
  | 1 => 21 / 40
  | 2 => 4 / 5
  | 3 => 4 / 5
  | _ + 4 => 3 / 4

/-- Complementary splitting remainder weights at index `k`. -/
def orliczSplitRem (k : ℕ) : ℝ :=
  if k = 0 then 1 else 1 - orliczSplitWeight k

/-- Evaluation of `orliczSplitWeight` at `0`. -/
@[simp] theorem orliczSplitWeight_zero : orliczSplitWeight 0 = 1 := by
  unfold orliczSplitWeight; rfl

/-- Evaluation of `orliczSplitWeight` at `1`. -/
@[simp] theorem orliczSplitWeight_one : orliczSplitWeight 1 = 21 / 40 := by
  unfold orliczSplitWeight; rfl

/-- Evaluation of `orliczSplitWeight` at `2`. -/
@[simp] theorem orliczSplitWeight_two : orliczSplitWeight 2 = 4 / 5 := by
  unfold orliczSplitWeight; rfl

/-- Evaluation of `orliczSplitWeight` at `3`. -/
@[simp] theorem orliczSplitWeight_three : orliczSplitWeight 3 = 4 / 5 := by
  unfold orliczSplitWeight; rfl

/-- Evaluation of `orliczSplitWeight` at `k + 4`. -/
@[simp] theorem orliczSplitWeight_add_four (k : ℕ) : orliczSplitWeight (k + 4) = 3 / 4 := by
  unfold orliczSplitWeight; rfl

/-- Evaluation of `orliczSplitRem` at `0`. -/
@[simp] theorem orliczSplitRem_zero : orliczSplitRem 0 = 1 := by
  unfold orliczSplitRem; simp

/-- Evaluation of `orliczSplitRem` at `k + 1`. -/
@[simp] theorem orliczSplitRem_succ (k : ℕ) :
    orliczSplitRem (k + 1) = 1 - orliczSplitWeight (k + 1) := by
  unfold orliczSplitRem; simp

/-- Nonnegativity of `ProbabilityTheory.orliczSplitWeight`. -/
theorem orliczSplitWeight_nonneg (k : ℕ) : 0 ≤ orliczSplitWeight k := by
  rcases k with _ | _ | _ | _ | k <;> norm_num

/-- Upper bound `orliczSplitWeight k ≤ 1`. -/
theorem orliczSplitWeight_le_one (k : ℕ) : orliczSplitWeight k ≤ 1 := by
  rcases k with _ | _ | _ | _ | k <;> norm_num

/-- Nonnegativity of `ProbabilityTheory.orliczSplitRem`. -/
theorem orliczSplitRem_nonneg (k : ℕ) : 0 ≤ orliczSplitRem k := by
  rcases k with _ | _ | _ | _ | k <;> norm_num

/-- Upper bound `orliczSplitRem k ≤ 1`. -/
theorem orliczSplitRem_le_one (k : ℕ) : orliczSplitRem k ≤ 1 := by
  rcases k with _ | _ | _ | _ | k <;> norm_num

/-- Partition-of-unity identity for `orliczSplitRem` and `orliczSplitWeight`. -/
theorem orliczSplitRem_add_weight (k : ℕ) :
    orliczSplitRem k + (if k = 0 then 0 else orliczSplitWeight k) = 1 := by
  rcases k with _ | k <;> simp

/-! ### Taylor Series Coefficients and Dominance -/

/-- Taylor series coefficients of `orliczExpWeight` in the variable $u = x^2 / \log 2$. -/
def orliczPolyCoeff (j : ℕ) : ℝ :=
  if j = 0 then 1 - 1 / (2 * Real.log 2) else Real.log 2 ^ (j - 1) / (2 * (j.factorial : ℝ))

/-- Evaluation of `orliczPolyCoeff` at `0`. -/
@[simp] theorem orliczPolyCoeff_zero :
    orliczPolyCoeff 0 = 1 - 1 / (2 * Real.log 2) := by
  unfold orliczPolyCoeff; simp

/-- Evaluation of `orliczPolyCoeff` at `j + 1`. -/
@[simp] theorem orliczPolyCoeff_succ (j : ℕ) :
    orliczPolyCoeff (j + 1) = Real.log 2 ^ j / (2 * ((j + 1).factorial : ℝ)) := by
  unfold orliczPolyCoeff; simp

/-- Nonnegativity of `ProbabilityTheory.orliczPolyCoeff`. -/
theorem orliczPolyCoeff_nonneg (j : ℕ) : 0 ≤ orliczPolyCoeff j := by
  rcases j with _ | j
  · exact one_sub_inv_two_log_two_pos.le
  · have hL := (Real.log_pos one_lt_two).le
    rw [orliczPolyCoeff_succ]
    positivity

/-- Recurrence ratio for consecutive `orliczPolyCoeff` values when `1 ≤ k`. -/
theorem orliczPolyCoeff_ratio {k : ℕ} (hk : 1 ≤ k) :
    orliczPolyCoeff (k + 1) = orliczPolyCoeff k * (Real.log 2 / ((k + 1 : ℕ) : ℝ)) := by
  rcases k with _ | k'
  · omega
  · rw [orliczPolyCoeff_succ, orliczPolyCoeff_succ, Nat.factorial_succ (k' + 1), Nat.cast_mul,
      pow_succ]
    ring

/-- Center ratio coefficient $2^m m! / (2m)!$ arising when factoring out the scaling of
`orliczEvenGap`. -/
def orliczCenterCoeff (m : ℕ) : ℚ :=
  ((2 : ℚ) ^ m * (m.factorial : ℚ)) / ((2 * m).factorial : ℚ)

/-- Unfolding identity for `ProbabilityTheory.orliczCenterCoeff`. -/
theorem orliczCenterCoeff_eq (m : ℕ) :
    orliczCenterCoeff m = ((2 : ℚ) ^ m * (m.factorial : ℚ)) / ((2 * m).factorial : ℚ) := by
  unfold orliczCenterCoeff; rfl

/-- Factored representation of `orliczEvenGap` in terms of `orliczExpWeight` and
`orliczCenterCoeff`. -/
theorem orliczEvenGap_eq_scale (x : ℝ) (m : ℕ) :
    orliczEvenGap x m = (Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
      (orliczExpWeight x - (orliczCenterCoeff m : ℝ) * (x ^ 2 / Real.log 2) ^ m) := by
  have hL : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpow : x ^ (2 * m) = Real.log 2 ^ m * (x ^ 2 / Real.log 2) ^ m := by
    rw [pow_mul, ← mul_pow, mul_div_cancel₀ _ hL]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have h2 : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  rw [orliczEvenGap_eq, orliczCenterCoeff_eq, hpow]
  push_cast
  field_simp [hL, hm, h2m, h2]

/-- Recurrence ratio for consecutive `orliczCenterCoeff` values. -/
theorem orliczCenterCoeff_ratio (k : ℕ) :
    (orliczCenterCoeff (k + 1) : ℝ) = (orliczCenterCoeff k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
  rw [orliczCenterCoeff_eq, orliczCenterCoeff_eq]
  push_cast
  rw [pow_succ, Nat.factorial_succ,
    show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2, h3]
  ring

/-- Taylor polynomial lower bound for `ProbabilityTheory.orliczExpWeight` of degree `M` in
$u = x^2 / \log 2$. -/
theorem orliczExpWeight_ge_poly (x : ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), orliczPolyCoeff j * (x ^ 2 / Real.log 2) ^ j ≤
      orliczExpWeight x := by
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : 0 ≤ x ^ 2 / Real.log 2 := div_nonneg (sq_nonneg x) hLpos.le
  have hexp : ∑ j ∈ Finset.range (M + 1), (Real.log 2 * (x ^ 2 / Real.log 2)) ^ j /
      (j.factorial : ℝ) ≤ Real.exp (Real.log 2 * (x ^ 2 / Real.log 2)) :=
    Real.sum_le_exp_of_nonneg (mul_nonneg hLpos.le hu) (M + 1)
  rw [orliczExpWeight_eq_u, Finset.sum_range_succ']
  have hsum_eq : ∑ j ∈ Finset.range M, orliczPolyCoeff (j + 1) * (x ^ 2 / Real.log 2) ^ (j + 1) =
      (∑ j ∈ Finset.range M, (Real.log 2 * (x ^ 2 / Real.log 2)) ^ (j + 1) /
        ((j + 1).factorial : ℝ)) / (2 * Real.log 2) := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [orliczPolyCoeff_succ, mul_pow, mul_pow]
    have hLne : Real.log 2 ≠ 0 := hLpos.ne'
    have hfac : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
    field_simp [hLne, hfac]
    ring
  rw [hsum_eq, pow_zero, mul_one, orliczPolyCoeff_zero]
  have hexp1 : ∑ j ∈ Finset.range M, (Real.log 2 * (x ^ 2 / Real.log 2)) ^ (j + 1) /
      ((j + 1).factorial : ℝ) ≤ Real.exp (Real.log 2 * (x ^ 2 / Real.log 2)) - 1 := by
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
    linarith
  have hstep :
      (∑ j ∈ Finset.range M, (Real.log 2 * (x ^ 2 / Real.log 2)) ^ (j + 1) /
        ((j + 1).factorial : ℝ)) / (2 * Real.log 2) ≤
      (Real.exp (Real.log 2 * (x ^ 2 / Real.log 2)) - 1) / (2 * Real.log 2) :=
    div_le_div_of_nonneg_right hexp1 (by positivity)
  linarith

/-- Eventual coefficient dominance `(orliczCenterCoeff k : ℝ) ≤ orliczPolyCoeff k` for `6 ≤ k`. -/
theorem orliczCenterCoeff_le_polyCoeff {k : ℕ} (hk : 6 ≤ k) :
    (orliczCenterCoeff k : ℝ) ≤ orliczPolyCoeff k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [orliczCenterCoeff_eq, orliczPolyCoeff_succ]
    push_cast
    have hL5 : (693 / 1000 : ℝ) ^ 5 ≤ Real.log 2 ^ 5 :=
      pow_le_pow_left₀ (by norm_num) log_two_bounds.1.le 5
    have hnum : ((2 : ℝ) ^ 6 * ((6 : ℕ).factorial : ℝ)) / (((2 * 6).factorial : ℕ) : ℝ) ≤
        (693 / 1000 : ℝ) ^ 5 / (2 * ((6 : ℕ).factorial : ℝ)) := by
      norm_num [Nat.factorial]
    exact le_trans hnum (div_le_div_of_nonneg_right hL5 (by positivity))
  | succ k hk ih =>
    rw [orliczCenterCoeff_ratio, orliczPolyCoeff_ratio (by omega)]
    have hLlo : (693 / 1000 : ℝ) ≤ Real.log 2 := log_two_bounds.1.le
    have hcoef : (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.log 2 / ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      push_cast
      have hk_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [show (0 : ℝ) ≤ 2 * (k : ℝ) + 1 by positivity]
    have hc_nn : 0 ≤ (orliczCenterCoeff k : ℝ) := by rw [orliczCenterCoeff_eq]; positivity
    calc (orliczCenterCoeff k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
        = (orliczCenterCoeff k : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (orliczCenterCoeff k : ℝ) * (Real.log 2 / ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcoef hc_nn
      _ ≤ orliczPolyCoeff k * (Real.log 2 / ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (by have := (Real.log_pos one_lt_two).le; positivity)

/-! ### Small-Argument Bounds and Discriminant on `x^2 / log 2 ≤ 1` -/

private lemma sum_three_le_exp (z : ℝ) :
    1 + z + z ^ 2 / 2 + z ^ 3 / 6 ≤ Real.exp z := by
  by_cases hz : 0 ≤ z
  · have h := Real.sum_le_exp_of_nonneg hz 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h
    norm_num at h
    linarith
  · have hz_le : z ≤ 0 := le_of_not_ge hz
    let g : ℝ → ℝ := fun y ↦ 1 + y + y ^ 2 / 2 - Real.exp y
    have hg_deriv : ∀ y, HasDerivAt g (1 + y - Real.exp y) y := fun y ↦
      (((hasDerivAt_id y).const_add 1).add (by
        simpa using (hasDerivAt_pow 2 y).div_const (2 : ℝ))).sub (Real.hasDerivAt_exp y)
    have hg_anti : Antitone g := antitone_of_hasDerivAt_nonpos hg_deriv fun y ↦ by
      change 1 + y - Real.exp y ≤ 0
      linarith [Real.add_one_le_exp y]
    have hexp_le : ∀ y ≤ (0 : ℝ), Real.exp y ≤ 1 + y + y ^ 2 / 2 := fun y hy ↦ by
      have := hg_anti hy
      simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
        Real.exp_zero, sub_self] at this
      linarith
    let f : ℝ → ℝ := fun y ↦ Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)
    have hf_deriv : ∀ y, HasDerivAt f (Real.exp y - (1 + y + y ^ 2 / 2)) y := fun y ↦ by
      have h1 := ((hasDerivAt_id y).const_add 1).add
        (by simpa using (hasDerivAt_pow 2 y).div_const (2 : ℝ))
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (y ^ 2 / 2) y :=
        ((hasDerivAt_pow 3 y).div_const (6 : ℝ)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp y).sub (h1.add h2)
    have hf_anti : AntitoneOn f (Set.Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun y _ ↦ (hf_deriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hf_deriv y).hasDerivWithinAt)
        fun y hy ↦ by linarith [hexp_le y (interior_subset hy)]
    have h0 := hf_anti hz_le (Set.mem_Iic.mpr le_rfl) hz_le
    simp only [f, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, sub_self] at h0
    linarith

/-- Cubic Taylor lower bound on `orliczEvenGap x 1` for all `x : ℝ`. -/
theorem orliczEvenGap_one_ge (x : ℝ) :
    (Real.log 2 * (x ^ 2 / Real.log 2 - 1)) ^ 2 / 4 *
      (1 + Real.log 2 * (x ^ 2 / Real.log 2 - 1) / 3) ≤ orliczEvenGap x 1 := by
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha1 : orliczEvenGap x 1 = (Real.exp (Real.log 2 * (x ^ 2 / Real.log 2 - 1)) - 1 -
      Real.log 2 * (x ^ 2 / Real.log 2 - 1)) / 2 := by
    rw [orliczEvenGap_eq_scale, orliczExpWeight_eq_shift, orliczCenterCoeff_eq]
    norm_num
    field_simp [hLpos.ne']
    ring
  rw [ha1]
  have h3 := sum_three_le_exp (Real.log 2 * (x ^ 2 / Real.log 2 - 1))
  linarith

/-- Uniform positive lower bound on `orliczEvenGap x m` whenever `x^2 / log 2 ≤ 1` and `2 ≤ m`. -/
theorem orliczEvenGap_ge_of_sq_div_log_two_le_one {x : ℝ} (hu1 : x ^ 2 / Real.log 2 ≤ 1)
    {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ orliczEvenGap x m ∧
      (Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * (1 - 1 / (2 * Real.log 2)) ≤
        orliczEvenGap x m := by
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u := x ^ 2 / Real.log 2
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg x) hLpos.le
  have hc0 : 0 < 1 - 1 / (2 * Real.log 2) := one_sub_inv_two_log_two_pos
  have hscale_pos : 0 < Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by positivity
  suffices hA : 1 - 1 / (2 * Real.log 2) ≤ orliczExpWeight x - (orliczCenterCoeff m : ℝ) * u ^ m by
    rw [orliczEvenGap_eq_scale]
    exact ⟨mul_nonneg hscale_pos.le (le_trans hc0.le hA),
      mul_le_mul_of_nonneg_left hA hscale_pos.le⟩
  have hpoly := orliczExpWeight_ge_poly x m
  have hu_le : ∀ j : ℕ, 0 ≤ orliczPolyCoeff j * u ^ j := fun j ↦
    mul_nonneg (orliczPolyCoeff_nonneg j) (pow_nonneg hu0 j)
  have pick_two : ∀ j, 1 ≤ j → j ≤ m →
      orliczPolyCoeff 0 * u ^ 0 + orliczPolyCoeff j * u ^ j ≤ orliczExpWeight x := by
    intro j hj1 hjm
    have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have h0_mem : 0 ∈ (Finset.range (m + 1)).erase j :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hsum : orliczPolyCoeff 0 * u ^ 0 + orliczPolyCoeff j * u ^ j ≤
        ∑ i ∈ Finset.range (m + 1), orliczPolyCoeff i * u ^ i := by
      rw [← Finset.add_sum_erase _ _ hj_mem]
      linarith [Finset.single_le_sum (fun i _ ↦ hu_le i) h0_mem]
    exact le_trans hsum hpoly
  have h0e : orliczPolyCoeff 0 * u ^ 0 = 1 - 1 / (2 * Real.log 2) := by
    rw [orliczPolyCoeff_zero, pow_zero, mul_one]
  by_cases hm6 : 6 ≤ m
  · have hsum := pick_two m (by omega) le_rfl
    have hle : (orliczCenterCoeff m : ℝ) * u ^ m ≤ orliczPolyCoeff m * u ^ m :=
      mul_le_mul_of_nonneg_right (orliczCenterCoeff_le_polyCoeff hm6) (pow_nonneg hu0 m)
    linarith
  · have hsum := pick_two (m - 1) (by omega) (by omega)
    have hupow : u ^ m ≤ u ^ (m - 1) := by
      rw [show m = (m - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hu0 (m - 1)) hu1
    have hLlo : (693 / 1000 : ℝ) ≤ Real.log 2 := log_two_bounds.1.le
    have hcm : (orliczCenterCoeff m : ℝ) ≤ orliczPolyCoeff (m - 1) := by
      have hm_lt : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm_lt with rfl | rfl | rfl | rfl
      · rw [orliczCenterCoeff_eq, orliczPolyCoeff_succ]; push_cast; norm_num [Nat.factorial]
      · rw [orliczCenterCoeff_eq, orliczPolyCoeff_succ]; push_cast
        have h1 : (693 / 1000 : ℝ) / (2 * ((2 : ℕ).factorial : ℝ)) ≤
            Real.log 2 / (2 * ((2 : ℕ).factorial : ℝ)) := by gcongr
        linarith [show ((2 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ)) / (((2 * 3).factorial : ℕ) : ℝ) ≤
          (693 / 1000 : ℝ) / (2 * ((2 : ℕ).factorial : ℝ)) by norm_num [Nat.factorial]]
      · rw [orliczCenterCoeff_eq, orliczPolyCoeff_succ]; push_cast
        have h1 : (693 / 1000 : ℝ) ^ 2 / (2 * ((3 : ℕ).factorial : ℝ)) ≤
            Real.log 2 ^ 2 / (2 * ((3 : ℕ).factorial : ℝ)) := by gcongr
        linarith [show ((2 : ℝ) ^ 4 * ((4 : ℕ).factorial : ℝ)) / (((2 * 4).factorial : ℕ) : ℝ) ≤
          (693 / 1000 : ℝ) ^ 2 / (2 * ((3 : ℕ).factorial : ℝ)) by norm_num [Nat.factorial]]
      · rw [orliczCenterCoeff_eq, orliczPolyCoeff_succ]; push_cast
        have h1 : (693 / 1000 : ℝ) ^ 3 / (2 * ((4 : ℕ).factorial : ℝ)) ≤
            Real.log 2 ^ 3 / (2 * ((4 : ℕ).factorial : ℝ)) := by gcongr
        linarith [show ((2 : ℝ) ^ 5 * ((5 : ℕ).factorial : ℝ)) / (((2 * 5).factorial : ℕ) : ℝ) ≤
          (693 / 1000 : ℝ) ^ 3 / (2 * ((4 : ℕ).factorial : ℝ)) by norm_num [Nat.factorial]]
    have hcm_nn : 0 ≤ (orliczCenterCoeff m : ℝ) := by rw [orliczCenterCoeff_eq]; positivity
    have hle : (orliczCenterCoeff m : ℝ) * u ^ m ≤ orliczPolyCoeff (m - 1) * u ^ (m - 1) :=
      le_trans (mul_le_mul_of_nonneg_left hupow hcm_nn)
        (mul_le_mul_of_nonneg_right hcm (pow_nonneg hu0 (m - 1)))
    linarith

/-- Quadratic discriminant inequality for `k ≥ 1` on the small-argument domain
`x^2 / log 2 ≤ 1`. -/
theorem orliczDiscriminant_of_sq_div_log_two_le_one {x : ℝ} (hu1 : x ^ 2 / Real.log 2 ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ orliczEvenGap x (k + 1) ∧ 0 ≤ orliczEvenGap x (k + 2) ∧
      orliczOddGap x (k + 1) ^ 2 ≤
        4 * orliczSplitRem k * orliczSplitWeight (k + 1) *
          orliczEvenGap x (k + 1) * orliczEvenGap x (k + 2) := by
  obtain ⟨ha1_nn, ha1⟩ := orliczEvenGap_ge_of_sq_div_log_two_le_one hu1 (m := k + 1) (by omega)
  obtain ⟨ha2_nn, ha2⟩ := orliczEvenGap_ge_of_sq_div_log_two_le_one hu1 (m := k + 2) (by omega)
  refine ⟨ha1_nn, ha2_nn, ?_⟩
  set m := k + 1
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0_lo : (27 / 100 : ℝ) ≤ 1 - 1 / (2 * Real.log 2) := by
    have hLlo : (693 / 1000 : ℝ) ≤ Real.log 2 := log_two_bounds.1.le
    have hinv : 1 / (2 * Real.log 2) ≤ 1 / (2 * (693 / 1000 : ℝ)) := by
      gcongr
    linarith [show (1 : ℝ) - 1 / (2 * (693 / 1000 : ℝ)) ≥ 27 / 100 by norm_num]
  set u := x ^ 2 / Real.log 2
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg x) hLpos.le
  have hb_eq : orliczOddGap x m ^ 2 =
      Real.log 2 ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2) *
        (u * (1 - u ^ m) ^ 2) := by
    have hxpow : x ^ (2 * m) = Real.log 2 ^ m * u ^ m := by
      simp only [u, pow_mul, ← mul_pow, mul_div_cancel₀ _ hLpos.ne']
    have hxsq : x ^ 2 = Real.log 2 * u := (mul_div_cancel₀ _ hLpos.ne').symm
    rw [orliczOddGap_eq, div_pow, mul_pow, hxsq, hxpow,
      show 2 * m + 1 = m + m + 1 by omega, pow_add, pow_add]
    ring
  have hum : u * (1 - u ^ m) ^ 2 ≤ 1 := by
    have h01 : 0 ≤ u ^ m ∧ u ^ m ≤ 1 := ⟨pow_nonneg hu0 m, pow_le_one₀ hu0 hu1⟩
    have hsq : (1 - u ^ m) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hb_le : orliczOddGap x m ^ 2 ≤
      Real.log 2 ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2) := by
    rw [hb_eq]
    exact mul_le_of_le_one_right (by positivity) hum
  have hdisc_lb : (3 / 5 : ℝ) ≤ 4 * orliczSplitRem k * orliczSplitWeight (k + 1) := by
    rcases k with _ | _ | _ | k
    · omega
    · simp; norm_num
    · simp; norm_num
    · rw [show k + 1 + 1 + 1 + 1 = k + 4 by omega]
      rcases k with _ | k'
      · simp; norm_num
      · rw [show k' + 1 + 3 = k' + 4 by omega]
        simp; norm_num
  have ha_prod : (3 / 5 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
      ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
      (27 / 100 : ℝ) ^ 2 ≤
      4 * orliczSplitRem k * orliczSplitWeight (k + 1) *
        orliczEvenGap x m * orliczEvenGap x (m + 1) := by
    have hlhs : (Real.log 2 ^ (2 * m + 1) /
        ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
        (27 / 100 : ℝ) ^ 2 ≤ orliczEvenGap x m * orliczEvenGap x (m + 1) := by
      have h1 : (Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * (27 / 100 : ℝ) ≤
          orliczEvenGap x m := le_trans (mul_le_mul_of_nonneg_left hc0_lo (by positivity)) ha1
      have h2 : (Real.log 2 ^ (m + 1) / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) *
          (27 / 100 : ℝ) ≤ orliczEvenGap x (m + 1) :=
        le_trans (mul_le_mul_of_nonneg_left hc0_lo (by positivity)) ha2
      have hmul := mul_le_mul h1 h2 (by positivity) ha1_nn
      refine le_trans ?_ hmul
      apply le_of_eq
      rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add, pow_add]
      ring
    have hmul2 := mul_le_mul hdisc_lb hlhs (by positivity) (by positivity)
    linarith
  have hcomb : (2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) ≤
      (3 / 5 : ℝ) * (27 / 100 : ℝ) ^ 2 * (((2 * m + 1).factorial : ℝ) ^ 2) := by
    have hnat : ∀ n : ℕ, 2 ≤ n →
        (2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) * ((n + 1).factorial : ℝ) ≤
          (3 / 5 : ℝ) * (27 / 100 : ℝ) ^ 2 * (((2 * n + 1).factorial : ℝ) ^ 2) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num [Nat.factorial]
      | succ n hn ih =>
        have hstep : (2 : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤
            ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2)) ^ 2 := by
          have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hA : 2 * ((n : ℝ) + 1) ≤ (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) := by nlinarith
          have hB : 2 * ((n : ℝ) + 2) ≤ (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) := by nlinarith
          have hmul := mul_le_mul hA hB (by positivity) (by positivity)
          nlinarith
        have hlhs_eq : (2 : ℝ) ^ (2 * (n + 1) + 1) * ((n + 1).factorial : ℝ) *
            ((n + 2).factorial : ℝ) =
            ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
              ((2 : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add,
            Nat.factorial_succ (n + 1), Nat.factorial_succ n]
          push_cast; ring
        have hrhs_eq : (3 / 5 : ℝ) * (27 / 100 : ℝ) ^ 2 *
            (((2 * (n + 1) + 1).factorial : ℝ) ^ 2) =
            ((3 / 5 : ℝ) * (27 / 100 : ℝ) ^ 2 * (((2 * n + 1).factorial : ℝ) ^ 2)) *
              (((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2)) ^ 2) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega,
            Nat.factorial_succ (2 * n + 2), Nat.factorial_succ (2 * n + 1)]
          push_cast; ring
        rw [hlhs_eq, hrhs_eq]
        exact mul_le_mul ih hstep (by positivity) (by positivity)
    exact hnat m (by omega)
  refine le_trans hb_le (le_trans ?_ ha_prod)
  have hmul : Real.log 2 ^ (2 * m + 1) *
      ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) ≤
      Real.log 2 ^ (2 * m + 1) *
        ((3 / 5 : ℝ) * (27 / 100 : ℝ) ^ 2 * (((2 * m + 1).factorial : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hdiv : Real.log 2 ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2) ≤
      (3 / 5 : ℝ) * Real.log 2 ^ (2 * m + 1) * (27 / 100 : ℝ) ^ 2 /
        ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine le_trans hdiv (le_of_eq (by ring))

end ProbabilityTheory
