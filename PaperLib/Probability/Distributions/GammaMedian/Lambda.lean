module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.IntervalCases

/-!
# Lyon's Symmetric-Quantile Log-Ratio Function

This module defines and analyzes Lyon's symmetric-quantile log-ratio function
`Real.gammaLambda d = log ((exp d * (d - 1) + 1) / (exp d - 1 - d))`, establishing its odd
symmetry, positivity, logarithmic upper bound, explicit derivatives, strict concavity on `(0, ∞)`,
secant-slope antitonicity, and boundary limits at `0⁺` and `+∞`.

## Main declarations

- `Real.gammaLambda`, `Real.gammaLambda_def`: Lyon's symmetric-quantile log-ratio function.
- `Real.gammaLambda_zero`, `Real.gammaLambda_neg`, `Real.gammaLambda_pos`,
  `Real.gammaLambda_nonneg`, `Real.gammaLambda_lt_log_one_add`,
  `Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one`: symmetry and elementary bounds.
- `Real.hasDerivAt_gammaLambda`, `Real.deriv_gammaLambda`, `Real.deriv2_gammaLambda_neg`,
  `Real.strictConcaveOn_gammaLambda_Ioi`, `Real.deriv_gammaLambda_pos`,
  `Real.deriv_gammaLambda_lt_one_third`: derivatives and strict concavity on `(0, ∞)`.
- `Real.tendsto_gammaLambda_nhdsGT_zero`, `Real.continuousOn_gammaLambda_Ici`,
  `Real.mul_deriv_gammaLambda_lt`, `Real.strictAntiOn_gammaLambda_div_self`,
  `Real.tendsto_gammaLambda_div_self_atTop`, `Real.tendsto_deriv_gammaLambda_nhdsGT_zero`,
  `Real.tendsto_gammaLambda_div_self_nhdsGT_zero`, `Real.gammaLambda_div_self_lt_one_third`,
  `Real.gammaLambda_lt_div_three`: secant-slope antitonicity and boundary limits.
-/

public section

noncomputable section

open Filter Real Set Function Topology

namespace Real

private def gammaLambdaA (d : ℝ) : ℝ := exp d * (d - 1) + 1

private def gammaLambdaB (d : ℝ) : ℝ := exp d - 1 - d

private def gammaLambdaN (d : ℝ) : ℝ := 2 * cosh d - 2 - d ^ 2

private def gammaLambdaM (d : ℝ) : ℝ := 2 * d * sinh d - 2 * cosh d + 2 - d ^ 2

/-- Lyon's symmetric-quantile log-ratio function
`Λ(d) = log ((exp d * (d - 1) + 1) / (exp d - 1 - d))`. -/
def gammaLambda (d : ℝ) : ℝ := log ((exp d * (d - 1) + 1) / (exp d - 1 - d))

/-- Unfolding lemma for `Real.gammaLambda`. -/
theorem gammaLambda_def (d : ℝ) :
    gammaLambda d = log ((exp d * (d - 1) + 1) / (exp d - 1 - d)) := by rfl

/-- Evaluation at the origin: `gammaLambda 0 = 0`. -/
@[simp, grind =]
theorem gammaLambda_zero : gammaLambda 0 = 0 := by simp [gammaLambda]

private lemma gammaLambdaB_pos_of_ne_zero {d : ℝ} (hd : d ≠ 0) : 0 < gammaLambdaB d := by
  have := add_one_lt_exp hd; unfold gammaLambdaB; linarith

private lemma gammaLambdaB_pos {d : ℝ} (hd : 0 < d) : 0 < gammaLambdaB d :=
  gammaLambdaB_pos_of_ne_zero hd.ne'

private lemma gammaLambdaA_eq_exp_mul_neg (d : ℝ) :
    gammaLambdaA d = exp d * gammaLambdaB (-d) := by
  unfold gammaLambdaA gammaLambdaB
  have h1 : exp d * exp (-d) = 1 := by rw [← exp_add]; simp
  linear_combination -h1

private lemma gammaLambdaB_neg (d : ℝ) : gammaLambdaB (-d) = exp (-d) * gammaLambdaA d := by
  rw [gammaLambdaA_eq_exp_mul_neg, ← mul_assoc, ← exp_add]; simp

private lemma gammaLambdaA_neg (d : ℝ) : gammaLambdaA (-d) = exp (-d) * gammaLambdaB d := by
  rw [gammaLambdaA_eq_exp_mul_neg, neg_neg]

private lemma gammaLambdaA_pos_of_ne_zero {d : ℝ} (hd : d ≠ 0) : 0 < gammaLambdaA d := by
  rw [gammaLambdaA_eq_exp_mul_neg]
  exact mul_pos (exp_pos d) (gammaLambdaB_pos_of_ne_zero (neg_ne_zero.mpr hd))

private lemma gammaLambdaA_pos {d : ℝ} (hd : 0 < d) : 0 < gammaLambdaA d :=
  gammaLambdaA_pos_of_ne_zero hd.ne'

/-- Odd symmetry `gammaLambda (-d) = -gammaLambda d` for every `d : ℝ`. -/
theorem gammaLambda_neg (d : ℝ) : gammaLambda (-d) = -gammaLambda d := by
  by_cases hd : d = 0; · subst hd; simp
  have hA := gammaLambdaA_pos_of_ne_zero hd; have hB := gammaLambdaB_pos_of_ne_zero hd
  change log (gammaLambdaA (-d) / gammaLambdaB (-d)) = -log (gammaLambdaA d / gammaLambdaB d)
  rw [gammaLambdaA_neg, gammaLambdaB_neg, mul_div_mul_left _ _ (exp_pos (-d)).ne',
    log_div hB.ne' hA.ne', log_div hA.ne' hB.ne']; ring

private lemma hasDerivAt_gammaLambdaA (d : ℝ) : HasDerivAt gammaLambdaA (d * exp d) d := by
  have h := ((hasDerivAt_exp d).mul ((hasDerivAt_id' d).sub_const 1)).add_const 1
  exact (h : HasDerivAt gammaLambdaA _ d).congr_deriv (by ring)

private lemma hasDerivAt_gammaLambdaB (d : ℝ) : HasDerivAt gammaLambdaB (exp d - 1) d :=
  ((hasDerivAt_exp d).sub_const 1).sub (hasDerivAt_id' d)

/-- Strict inequality `exp d - 1 - d < exp d * (d - 1) + 1` for `0 < d`. -/
theorem exp_sub_one_sub_lt_exp_mul_sub_one_add_one {d : ℝ} (hd : 0 < d) :
    exp d - 1 - d < exp d * (d - 1) + 1 := by
  let k : ℝ → ℝ := fun x ↦ gammaLambdaA x - gammaLambdaB x
  have hk : ∀ x, HasDerivAt k (gammaLambdaA x) x := fun x ↦
    ((hasDerivAt_gammaLambdaA x).sub (hasDerivAt_gammaLambdaB x)).congr_deriv
      (by unfold gammaLambdaA; ring)
  have hmono : StrictMonoOn k (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hk x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hk x).deriv]; exact gammaLambdaA_pos hx
  have h0 : k 0 < k d := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hd.le) hd
  simp only [k, gammaLambdaA, gammaLambdaB, exp_zero] at h0; linarith

/-- Strict positivity `0 < gammaLambda d` for `0 < d`. -/
theorem gammaLambda_pos {d : ℝ} (hd : 0 < d) : 0 < gammaLambda d :=
  log_pos ((one_lt_div (gammaLambdaB_pos hd)).mpr (exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd))

/-- Nonnegativity `0 ≤ gammaLambda d` for `0 ≤ d`. -/
theorem gammaLambda_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ gammaLambda d := by
  rcases hd.eq_or_lt with rfl | hd'; · simp
  exact (gammaLambda_pos hd').le

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (exp x) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma hasSum_two_mul_sinh (d : ℝ) :
    HasSum (fun m : ℕ ↦ 4 * (m : ℝ) * d ^ (2 * m) / (2 * m).factorial) (2 * d * sinh d) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul, zero_div,
    sub_zero]
  convert (hasSum_sinh d).mul_left (2 * d) using 1
  ext n; rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ]
  have hf : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Strict logarithmic upper bound `gammaLambda d < log (1 + d)` for `0 < d`. -/
theorem gammaLambda_lt_log_one_add {d : ℝ} (hd : 0 < d) : gammaLambda d < log (1 + d) := by
  have hsub := (hasSum_nat_add_iff' 3).mpr (hasSum_real_exp d)
  have hcub := hasSum_lt (g := fun n : ℕ ↦ d ^ (n + 3) / ((n + 3).factorial : ℝ))
    (fun _ ↦ by positivity) (i := 0) (by positivity) hasSum_zero hsub
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hcub
  rw [gammaLambda_def]
  refine log_lt_log (div_pos (gammaLambdaA_pos hd) (gammaLambdaB_pos hd)) ?_
  have hB : 0 < exp d - 1 - d := gammaLambdaB_pos hd; rw [div_lt_iff₀ hB]; linarith

private lemma gammaLambdaM_eq (d : ℝ) :
    gammaLambdaM d = exp (-d) * gammaLambdaA d * gammaLambdaB d := by
  unfold gammaLambdaM gammaLambdaA gammaLambdaB; rw [cosh_eq, sinh_eq, exp_neg]
  have := exp_pos d; field_simp; ring

private lemma gammaLambdaN_eq (d : ℝ) :
    gammaLambdaN d = exp (-d) * ((exp d - 1) ^ 2 - d ^ 2 * exp d) := by
  unfold gammaLambdaN; rw [cosh_eq, exp_neg]; have := exp_pos d; field_simp; ring

private lemma gammaLambdaM_pos_of_ne_zero {d : ℝ} (hd : d ≠ 0) : 0 < gammaLambdaM d := by
  rw [gammaLambdaM_eq]
  exact mul_pos (mul_pos (exp_pos _) (gammaLambdaA_pos_of_ne_zero hd))
    (gammaLambdaB_pos_of_ne_zero hd)

private lemma gammaLambdaN_pos_of_ne_zero {d : ℝ} (hd : d ≠ 0) : 0 < gammaLambdaN d := by
  have hsub := (hasSum_nat_add_iff' 2).mpr ((hasSum_cosh d).mul_left 2)
  have hd4 : 0 < 2 * (d ^ (2 * (0 + 2)) / ((2 * (0 + 2)).factorial : ℝ)) := by
    have : 0 < d ^ 4 := Even.pow_pos (by decide) hd; positivity
  have hpos := hasSum_lt (f := fun _ : ℕ ↦ (0 : ℝ))
    (fun _ ↦ by rw [pow_mul]; positivity) (i := 0) hd4 hasSum_zero hsub
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Nat.factorial_two, Nat.cast_ofNat,
    zero_add] at hpos
  unfold gammaLambdaN; linarith

private lemma three_mul_gammaLambdaN_lt_gammaLambdaM {d : ℝ} (hd : d ≠ 0) :
    3 * gammaLambdaN d < gammaLambdaM d := by
  have h := (((hasSum_two_mul_sinh d).add ((hasSum_cosh d).mul_left (-8))).add
    (hasSum_ite_eq 0 (8 : ℝ))).add (hasSum_ite_eq 1 (2 * d ^ 2))
  let term : ℕ → ℝ := fun m ↦
    4 * (m : ℝ) * d ^ (2 * m) / (2 * m).factorial + -8 * (d ^ (2 * m) / (2 * m).factorial) +
      (if m = 0 then (8 : ℝ) else 0) + (if m = 1 then 2 * d ^ 2 else 0)
  have hnonneg : ∀ m : ℕ, 0 ≤ term m := fun m ↦ by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m; · simp [term]
      · simp [term]; ring_nf; norm_num
    · simp only [term, ite_eq_right (by omega : m ≠ 0), ite_eq_right (by omega : m ≠ 1), add_zero]
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
      rw [show 4 * (m : ℝ) * d ^ (2 * m) / (2 * m).factorial +
          -8 * (d ^ (2 * m) / (2 * m).factorial) =
          (4 * (m : ℝ) - 8) * (d ^ (2 * m) / (2 * m).factorial) by ring]
      exact mul_nonneg (by linarith) (by rw [pow_mul]; positivity)
  have hpos3 : 0 < term 3 := by
    simp only [term, ite_eq_right (by omega : 3 ≠ 0), ite_eq_right (by omega : 3 ≠ 1), add_zero]
    have hd6 : 0 < d ^ 6 := Even.pow_pos (by decide) hd
    norm_num [Nat.factorial]; linarith
  linarith [hasSum_lt (f := fun _ : ℕ ↦ (0 : ℝ)) hnonneg hpos3 hasSum_zero h,
    show gammaLambdaM d - 3 * gammaLambdaN d =
      2 * d * sinh d + -8 * cosh d + 8 + 2 * d ^ 2 by unfold gammaLambdaM gammaLambdaN; ring]

/-- Explicit first derivative formula for `Real.gammaLambda` at `d ≠ 0`. -/
theorem hasDerivAt_gammaLambda {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt gammaLambda
      ((2 * cosh d - 2 - d ^ 2) / (2 * d * sinh d - 2 * cosh d + 2 - d ^ 2)) d := by
  have hA := gammaLambdaA_pos_of_ne_zero hd; have hB := gammaLambdaB_pos_of_ne_zero hd
  have h := ((hasDerivAt_gammaLambdaA d).div (hasDerivAt_gammaLambdaB d) hB.ne').log
    (div_pos hA hB).ne'
  rw [show (fun x ↦ log ((gammaLambdaA / gammaLambdaB) x)) = gammaLambda from rfl] at h
  refine h.congr_deriv ?_; simp only [Pi.div_apply]
  change (d * exp d * gammaLambdaB d - gammaLambdaA d * (exp d - 1)) / gammaLambdaB d ^ 2 /
      (gammaLambdaA d / gammaLambdaB d) = gammaLambdaN d / gammaLambdaM d
  rw [gammaLambdaN_eq, gammaLambdaM_eq]
  have hA' : exp d * (d - 1) + 1 ≠ 0 := hA.ne'; have hB' : exp d - 1 - d ≠ 0 := hB.ne'
  have := exp_pos d; unfold gammaLambdaA gammaLambdaB; rw [exp_neg]; field_simp; ring

/-- Explicit derivative evaluation for `Real.gammaLambda` at `d ≠ 0`. -/
theorem deriv_gammaLambda {d : ℝ} (hd : d ≠ 0) :
    deriv gammaLambda d =
      (2 * cosh d - 2 - d ^ 2) / (2 * d * sinh d - 2 * cosh d + 2 - d ^ 2) :=
  (hasDerivAt_gammaLambda hd).deriv

private lemma hasDerivAt_deriv_log_gammaLambdaB {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun x ↦ (exp x - 1) / gammaLambdaB x)
      (-gammaLambdaA d / gammaLambdaB d ^ 2) d :=
  (((hasDerivAt_exp d).sub_const 1).div (hasDerivAt_gammaLambdaB d)
    (gammaLambdaB_pos_of_ne_zero hd).ne').congr_deriv (by unfold gammaLambdaA gammaLambdaB; ring)

private lemma hasDerivAt_deriv_gammaLambda_of_ne_zero {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun x ↦ gammaLambdaN x / gammaLambdaM x)
      ((gammaLambdaA d ^ 3 - exp d * gammaLambdaB d ^ 3) /
        (gammaLambdaA d ^ 2 * gammaLambdaB d ^ 2)) d := by
  have hA := gammaLambdaA_pos_of_ne_zero hd; have hB := gammaLambdaB_pos_of_ne_zero hd
  have heq : ∀ᶠ x in 𝓝 d, gammaLambdaN x / gammaLambdaM x =
      1 - (exp (-x) - 1) / gammaLambdaB (-x) - (exp x - 1) / gammaLambdaB x := by
    filter_upwards [eventually_ne_nhds hd] with x hx
    have hAx : exp x * (x - 1) + 1 ≠ 0 := (gammaLambdaA_pos_of_ne_zero hx).ne'
    have hBx : exp x - 1 - x ≠ 0 := (gammaLambdaB_pos_of_ne_zero hx).ne'
    have hex := (exp_pos x).ne'; rw [gammaLambdaN_eq, gammaLambdaM_eq, gammaLambdaB_neg]
    unfold gammaLambdaA gammaLambdaB; rw [exp_neg]; field_simp; ring
  have hd1 := ((hasDerivAt_deriv_log_gammaLambdaB (neg_ne_zero.mpr hd)).comp d
    (hasDerivAt_id' d).neg).congr_deriv (by ring : _ = gammaLambdaA (-d) / gammaLambdaB (-d) ^ 2)
  have hcomb := ((hasDerivAt_const d (1 : ℝ)).sub hd1).sub (hasDerivAt_deriv_log_gammaLambdaB hd)
  refine (hcomb.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [gammaLambdaA_neg, gammaLambdaB_neg, exp_neg]
  have he := (exp_pos d).ne'; field_simp [hA.ne', hB.ne']; ring

private lemma gammaLambdaA_lt_exp_third_mul_gammaLambdaB {d : ℝ} (hd : 0 < d) :
    gammaLambdaA d < exp (d / 3) * gammaLambdaB d := by
  have hpoly_nat : ∀ n : ℕ, 5 ≤ n → (n - 1) * 3 ^ n + 3 * n + 1 < 4 ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : 4 * ((k - 1) * 3 ^ k + 3 * k + 1) =
          (3 * k * 3 ^ k + 3 * k + 4) + ((k - 4) * 3 ^ k + 9 * k) := by
        zify [show 4 ≤ k by omega, show 1 ≤ k by omega]; ring
      have : 0 < (k - 4) * 3 ^ k + 9 * k := by positivity
      calc (k + 1 - 1) * 3 ^ (k + 1) + 3 * (k + 1) + 1
          = 3 * k * 3 ^ k + 3 * k + 4 := by rw [Nat.add_sub_cancel, pow_succ]; ring
        _ < 4 * ((k - 1) * 3 ^ k + 3 * k + 1) := by omega
        _ < 4 * 4 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 4 ^ (k + 1) := by rw [pow_succ, mul_comm]
  have hshift (c : ℝ) : HasSum (fun n : ℕ ↦ (n : ℝ) * c ^ (n - 1) * d ^ n / (n.factorial : ℝ))
      (d * exp (c * d)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div, sub_zero,
      Nat.add_sub_cancel]
    convert (hasSum_real_exp (c * d)).mul_left d using 1; ext n; rw [Nat.factorial_succ, mul_pow]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have htot := (((((hasSum_real_exp (4 / 3 * d)).add (hasSum_real_exp (1 / 3 * d)).neg).add
    (hshift (1 / 3)).neg).add (hasSum_real_exp (1 * d))).add (hshift 1).neg).add
    (hasSum_ite_eq 0 (-1 : ℝ))
  have hval : exp (4 / 3 * d) + -exp (1 / 3 * d) + -(d * exp (1 / 3 * d)) + exp (1 * d) +
      -(d * exp (1 * d)) + -1 = exp (d / 3) * gammaLambdaB d - gammaLambdaA d := by
    unfold gammaLambdaA gammaLambdaB
    rw [show 4 / 3 * d = d / 3 + d by ring, exp_add, show 1 / 3 * d = d / 3 by ring, one_mul]; ring
  rw [hval] at htot
  let term : ℕ → ℝ := fun n ↦
    (4 / 3 * d) ^ n / n.factorial + -((1 / 3 * d) ^ n / n.factorial) +
      -((n : ℝ) * (1 / 3) ^ (n - 1) * d ^ n / n.factorial) + (1 * d) ^ n / n.factorial +
      -((n : ℝ) * 1 ^ (n - 1) * d ^ n / n.factorial) + if n = 0 then -1 else 0
  have hterm_eq : ∀ n : ℕ, 1 ≤ n →
      term n = ((4 : ℝ) ^ n - ((n : ℝ) - 1) * 3 ^ n - 3 * n - 1) / 3 ^ n *
        (d ^ n / n.factorial) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [term, ite_eq_right (by omega : k + 1 ≠ 0), add_zero, one_mul, one_pow,
      Nat.add_sub_cancel]
    rw [mul_pow, mul_pow, div_pow, div_pow, one_pow, div_pow, pow_succ (3 : ℝ) k]
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring
  have hnonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦ by
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n; · simp [term]
      all_goals rw [hterm_eq _ (by omega)]; norm_num
    · rw [hterm_eq n (by omega)]
      have hreal : (((n - 1) * 3 ^ n + 3 * n + 1 : ℕ) : ℝ) < ((4 ^ n : ℕ) : ℝ) :=
        mod_cast hpoly_nat n hn
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      push_cast [hn1] at hreal
      have : (0 : ℝ) < (4 : ℝ) ^ n - ((n : ℝ) - 1) * 3 ^ n - 3 * n - 1 := by linarith
      positivity
  have hpos5 : 0 < term 5 := by
    rw [hterm_eq 5 (by omega)]; have hd5 : 0 < d ^ 5 / ((5 : ℕ).factorial : ℝ) := by positivity
    norm_num at hd5 ⊢; positivity
  linarith [hasSum_lt (f := fun _ : ℕ ↦ (0 : ℝ)) hnonneg hpos5 hasSum_zero htot]

/-- Second derivative of `gammaLambda` is strictly negative on `(0, ∞)`. -/
theorem deriv2_gammaLambda_neg {d : ℝ} (hd : 0 < d) : deriv^[2] gammaLambda d < 0 := by
  have heq : deriv gammaLambda =ᶠ[𝓝 d] fun x ↦ gammaLambdaN x / gammaLambdaM x := by
    filter_upwards [eventually_gt_nhds hd] with x hx; exact deriv_gammaLambda hx.ne'
  have hd2 := (hasDerivAt_deriv_gammaLambda_of_ne_zero hd.ne').congr_of_eventuallyEq heq
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2.deriv]
  have hA := gammaLambdaA_pos hd; have hB := gammaLambdaB_pos hd
  have hpow : gammaLambdaA d ^ 3 < exp d * gammaLambdaB d ^ 3 := by
    calc gammaLambdaA d ^ 3 < (exp (d / 3) * gammaLambdaB d) ^ 3 :=
          pow_lt_pow_left₀ (gammaLambdaA_lt_exp_third_mul_gammaLambdaB hd) hA.le (by norm_num)
      _ = exp d * gammaLambdaB d ^ 3 := by rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- `Real.gammaLambda` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_gammaLambda_Ioi : StrictConcaveOn ℝ (Ioi 0) gammaLambda :=
  strictConcaveOn_of_deriv2_neg' (convex_Ioi 0)
    (fun _ (hd : 0 < _) ↦ (hasDerivAt_gammaLambda hd.ne').continuousAt.continuousWithinAt)
    fun _ hd ↦ deriv2_gammaLambda_neg hd

/-- Strict positivity `0 < deriv gammaLambda d` for `0 < d`. -/
theorem deriv_gammaLambda_pos {d : ℝ} (hd : 0 < d) : 0 < deriv gammaLambda d := by
  rw [deriv_gammaLambda hd.ne']
  exact div_pos (gammaLambdaN_pos_of_ne_zero hd.ne') (gammaLambdaM_pos_of_ne_zero hd.ne')

/-- Strict upper bound `deriv gammaLambda d < 1 / 3` for `0 < d`. -/
theorem deriv_gammaLambda_lt_one_third {d : ℝ} (hd : 0 < d) : deriv gammaLambda d < 1 / 3 := by
  rw [deriv_gammaLambda hd.ne']; change gammaLambdaN d / gammaLambdaM d < 1 / 3
  rw [div_lt_iff₀ (gammaLambdaM_pos_of_ne_zero hd.ne')]
  linarith [three_mul_gammaLambdaN_lt_gammaLambdaM hd.ne']

/-- Right-hand limit `Tendsto gammaLambda (𝓝[>] 0) (𝓝 0)`. -/
theorem tendsto_gammaLambda_nhdsGT_zero : Tendsto gammaLambda (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun d : ℝ ↦ log (1 + d)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_const.add continuousAt_id).log (by norm_num : (1 : ℝ) + 0 ≠ 0))
      |>.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d); exact (gammaLambda_pos hd).le
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    exact (gammaLambda_lt_log_one_add hd).le

/-- Continuous extension: `gammaLambda` is continuous on `[0, ∞)`. -/
theorem continuousOn_gammaLambda_Ici : ContinuousOn gammaLambda (Ici 0) := fun d hd ↦ by
  rcases (mem_Ici.mp hd).eq_or_lt with rfl | hd'
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, gammaLambda_zero]
    exact tendsto_gammaLambda_nhdsGT_zero
  · exact (hasDerivAt_gammaLambda hd'.ne').continuousAt.continuousWithinAt

/-- Star-shaped strict inequality `d * deriv gammaLambda d < gammaLambda d` for `0 < d`. -/
theorem mul_deriv_gammaLambda_lt {d : ℝ} (hd : 0 < d) :
    d * deriv gammaLambda d < gammaLambda d := by
  have hanti : StrictAntiOn (deriv gammaLambda) (Ioi 0) :=
    strictConcaveOn_gammaLambda_Ioi.strictAntiOn_deriv fun x (hx : 0 < x) ↦
      (hasDerivAt_gammaLambda hx.ne').differentiableAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope gammaLambda hd
    (continuousOn_gammaLambda_Ici.mono fun x hx ↦ hx.1)
    (fun x hx ↦ (hasDerivAt_gammaLambda hx.1.ne').differentiableAt.differentiableWithinAt)
  have hlt : deriv gammaLambda d < deriv gammaLambda c := hanti hc.1 hd hc.2
  rw [gammaLambda_zero, sub_zero, sub_zero, eq_div_iff hd.ne'] at hmv; nlinarith

/-- Strict antitonicity of `d ↦ gammaLambda d / d` on `(0, ∞)`. -/
theorem strictAntiOn_gammaLambda_div_self : StrictAntiOn (fun d ↦ gammaLambda d / d) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun d (hd : 0 < d) ↦ ((hasDerivAt_gammaLambda hd.ne').div
      (hasDerivAt_id' d) hd.ne').continuousAt.continuousWithinAt) fun d hd ↦ ?_
  rw [interior_Ioi] at hd; have hd' : 0 < d := hd
  have hderiv : HasDerivAt (fun x ↦ gammaLambda x / x)
      ((deriv gammaLambda d * d - gammaLambda d * 1) / d ^ 2) d :=
    ((hasDerivAt_gammaLambda hd'.ne').congr_deriv (deriv_gammaLambda hd'.ne').symm).div
      (hasDerivAt_id' d) hd'.ne'
  rw [hderiv.deriv]
  exact div_neg_of_neg_of_pos (by linarith [mul_deriv_gammaLambda_lt hd']) (sq_pos_of_pos hd')

/-- Limit at infinity: `Tendsto (fun d ↦ gammaLambda d / d) atTop (𝓝 0)`. -/
theorem tendsto_gammaLambda_div_self_atTop :
    Tendsto (fun d ↦ gammaLambda d / d) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ log (1 + x) / x) atTop (𝓝 0) := by
    refine ((tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).congr' (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, id_eq, pow_one]; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd; exact div_nonneg (gammaLambda_pos hd).le hd.le
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact div_le_div_of_nonneg_right (gammaLambda_lt_log_one_add hd).le hd.le

/-- Limit at `0⁺` of `deriv gammaLambda`: `Tendsto (deriv gammaLambda) (𝓝[>] 0) (𝓝 (1 / 3))`. -/
theorem tendsto_deriv_gammaLambda_nhdsGT_zero :
    Tendsto (deriv gammaLambda) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hbound : ∀ d : ℝ, 0 < d → d ≤ 1 →
      0 < 1 / 3 - deriv gammaLambda d ∧ 1 / 3 - deriv gammaLambda d ≤ 4 * d ^ 2 := fun d hd hd1 ↦ by
    rw [deriv_gammaLambda hd.ne']; change 0 < 1 / 3 - gammaLambdaN d / gammaLambdaM d ∧
      1 / 3 - gammaLambdaN d / gammaLambdaM d ≤ 4 * d ^ 2
    have hM := gammaLambdaM_pos_of_ne_zero hd.ne'
    rw [show 1 / 3 - gammaLambdaN d / gammaLambdaM d =
      (gammaLambdaM d - 3 * gammaLambdaN d) / (3 * gammaLambdaM d) by field_simp]
    refine ⟨div_pos (by linarith [three_mul_gammaLambdaN_lt_gammaLambdaM hd.ne'])
      (by positivity), ?_⟩
    have hN_low : d ^ 4 / 12 ≤ gammaLambdaN d := by
      have hnonneg := hasSum_le (fun n ↦ by rw [pow_mul]; positivity) hasSum_zero
        ((hasSum_nat_add_iff' 3).mpr ((hasSum_cosh d).mul_left 2))
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, Nat.cast_mul, mul_zero, pow_zero, div_one, mul_one, zero_add] at hnonneg
      unfold gammaLambdaN; linarith
    have hM_low : d ^ 4 / 4 ≤ gammaLambdaM d := by
      linarith [three_mul_gammaLambdaN_lt_gammaLambdaM hd.ne']
    have hMN_up : gammaLambdaM d - 3 * gammaLambdaN d ≤ 3 * d ^ 6 := by
      have h := (hasSum_nat_add_iff' 3).mpr
        ((hasSum_two_mul_sinh d).add ((hasSum_cosh d).mul_left (-8)))
      have hgeom : HasSum (fun k : ℕ ↦ d ^ 6 * (1 / 2 : ℝ) ^ k) (d ^ 6 * 2) := by
        simpa using hasSum_geometric_two.mul_left (d ^ 6)
      have hfac : ∀ k : ℕ, (4 * k + 4) * 2 ^ k ≤ (2 * (k + 3)).factorial := fun k ↦ by
        induction k with
        | zero => norm_num [Nat.factorial]
        | succ m ih =>
          rw [show 2 * (m + 1 + 3) = (2 * (m + 3) + 1) + 1 by ring, Nat.factorial_succ,
            Nat.factorial_succ, pow_succ]
          calc (4 * (m + 1) + 4) * (2 ^ m * 2)
              ≤ 4 * ((4 * m + 4) * 2 ^ m) := by nlinarith [pow_pos (by norm_num : 0 < 2) m]
            _ ≤ 4 * (2 * (m + 3)).factorial := Nat.mul_le_mul_left 4 ih
            _ ≤ ((2 * (m + 3) + 1) + 1) * ((2 * (m + 3) + 1) * (2 * (m + 3)).factorial) := by
                rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by nlinarith)
      have hterm_le : ∀ k : ℕ,
          4 * ((k + 3 : ℕ) : ℝ) * d ^ (2 * (k + 3)) / (2 * (k + 3)).factorial +
            -8 * (d ^ (2 * (k + 3)) / (2 * (k + 3)).factorial) ≤
              d ^ 6 * (1 / 2 : ℝ) ^ k := fun k ↦ by
        have hd_pow : d ^ (2 * (k + 3)) ≤ d ^ 6 := by
          rw [show 2 * (k + 3) = 6 + 2 * k by ring, pow_add]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd1)
        have hfacR : (4 * (k : ℝ) + 4) / (2 * (k + 3)).factorial ≤ (1 / 2 : ℝ) ^ k := by
          rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact_mod_cast hfac k
        rw [show 4 * ((k + 3 : ℕ) : ℝ) * d ^ (2 * (k + 3)) / (2 * (k + 3)).factorial +
            -8 * (d ^ (2 * (k + 3)) / (2 * (k + 3)).factorial) =
            d ^ (2 * (k + 3)) * ((4 * (k : ℝ) + 4) / (2 * (k + 3)).factorial) by push_cast; ring]
        exact mul_le_mul hd_pow hfacR (by positivity) (by positivity)
      have hsum_le := hasSum_le hterm_le h hgeom
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, mul_zero, pow_zero, div_one,
        mul_one, zero_add] at hsum_le
      unfold gammaLambdaM gammaLambdaN; linarith [pow_pos hd 6]
    rw [div_le_iff₀ (by positivity)]
    calc gammaLambdaM d - 3 * gammaLambdaN d ≤ 3 * d ^ 6 := hMN_up
      _ = 4 * d ^ 2 * (3 * (d ^ 4 / 4)) := by ring
      _ ≤ 4 * d ^ 2 * (3 * gammaLambdaM d) := by gcongr
  have hsq : Tendsto (fun d : ℝ ↦ 1 / 3 - 4 * d ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    simpa using (show ContinuousAt (fun d : ℝ ↦ 1 / 3 - 4 * d ^ 2) 0 by fun_prop)
      |>.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsq tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd; linarith [(hbound d hd.1 hd.2.le).2]
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd; linarith [(hbound d hd.1 hd.2.le).1]

/-- Right-hand limit `Tendsto (fun d ↦ gammaLambda d / d) (𝓝[>] 0) (𝓝 (1 / 3))`. -/
theorem tendsto_gammaLambda_div_self_nhdsGT_zero :
    Tendsto (fun d ↦ gammaLambda d / d) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hlow : ∀ d : ℝ, 0 < d → deriv gammaLambda d < gammaLambda d / d ∧
      gammaLambda d / d < 1 / 3 := fun d hd ↦ by
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope gammaLambda hd
      (continuousOn_gammaLambda_Ici.mono fun x hx ↦ hx.1)
      (fun x hx ↦ (hasDerivAt_gammaLambda hx.1.ne').differentiableAt.differentiableWithinAt)
    rw [gammaLambda_zero, sub_zero, sub_zero] at hmv; rw [← hmv]
    have hanti := strictConcaveOn_gammaLambda_Ioi.strictAntiOn_deriv fun x (hx : 0 < x) ↦
      (hasDerivAt_gammaLambda hx.ne').differentiableAt
    exact ⟨hanti hc.1 hd hc.2, deriv_gammaLambda_lt_one_third hc.1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_deriv_gammaLambda_nhdsGT_zero
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d); exact (hlow d hd).1.le
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d); exact (hlow d hd).2.le

/-- Strict upper bound `gammaLambda d / d < 1 / 3` for `0 < d`. -/
theorem gammaLambda_div_self_lt_one_third {d : ℝ} (hd : 0 < d) : gammaLambda d / d < 1 / 3 := by
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope gammaLambda hd
    (continuousOn_gammaLambda_Ici.mono fun x hx ↦ hx.1)
    (fun x hx ↦ (hasDerivAt_gammaLambda hx.1.ne').differentiableAt.differentiableWithinAt)
  rw [gammaLambda_zero, sub_zero, sub_zero] at hmv; rw [← hmv]
  exact deriv_gammaLambda_lt_one_third hc.1

/-- Strict linear upper bound `gammaLambda d < d / 3` for `0 < d`. -/
theorem gammaLambda_lt_div_three {d : ℝ} (hd : 0 < d) : gammaLambda d < d / 3 := by
  have := gammaLambda_div_self_lt_one_third hd
  rwa [div_lt_iff₀ hd, one_div_mul_eq_div] at this

end Real

end
