module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Inverse Central Binomial Summability, ODE Reduction, and Arcsine Series

This module establishes absolute summability on $|u| \le 4$ for inverse central binomial power
series with harmonic weights, termwise differentiation and the linear ODE reduction for general
sequences $(c_n)_{n \ge 1}$ of linear growth, and the classical arcsine and arcsine-squared
inverse central binomial generating series:
* $\sum_{n=1}^{\infty} \frac{4^n x^{2n-1}}{n \binom{2n}{n}} = \frac{2 \arcsin x}{\sqrt{1 - x^2}}$
  for $|x| < 1$,
* $\sum_{n=1}^{\infty} \frac{(4 \sin^2(\theta / 2))^n}{n^2 \binom{2n}{n}} = \frac{\theta^2}{2}$
  for $\theta \in [0, \pi]$.

## Main declarations

- `Real.summable_pow_div_sq_mul_centralBinom`, `Real.summable_pow_div_cube_mul_centralBinom`,
  `Real.summable_harmonic_pred_mul_pow_div_sq_mul_centralBinom`,
  `Real.summable_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom`,
  `Real.summable_harmonic_two_mul_sub_pred_mul_pow_div_sq_mul_centralBinom`: absolute summability
  on $|u| \le 4$.
- `Real.hasDerivAt_odd_invBinom`, `Real.hasDerivAt_even_invBinom`, `Real.ode_odd_invBinom`:
  termwise differentiation and the first-order linear ODE identity for weighted odd inverse
  central binomial power series.
- `Real.tsum_pow_div_mul_centralBinom_eq_arcsin_div_sqrt`,
  `Real.tsum_pow_div_sq_mul_centralBinom_eq`: arcsine and arcsine-squared inverse central binomial
  generating series.

## References

* Ce Xu, Jianqiang Zhao, *A Note on Sun's Conjectures on Ap\'ery-like Sums Involving Lucas
  Sequences and Harmonic Numbers*, arXiv:2204.08277 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

open Filter Set
open scoped Nat Topology

/-! ### Central Binomial Growth Bounds and Summability -/

section Summability

private lemma four_pow_div_two_mul_choose_le (n : ℕ) :
    (4 : ℝ) ^ (n + 1) / ((2 * (n + 1)).choose (n + 1) : ℝ) ≤ 2 * Real.sqrt (n + 1 : ℝ) := by
  have hcb := inv_two_mul_sqrt_le_centralBinomHalf (m := n + 1) (Nat.succ_pos n)
  rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hcb
  have hpos_cb : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos_sq : (0 : ℝ) < 2 * Real.sqrt (n + 1 : ℝ) := by positivity
  have h1 : (4 : ℝ) ^ (n + 1) ≤ 2 * Real.sqrt (n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) := by
    push_cast at hcb
    have hmul := (div_le_div_iff₀ hpos_sq (by positivity : (0 : ℝ) < 4 ^ (n + 1))).mp hcb
    linarith
  exact (div_le_iff₀ hpos_cb).mpr h1

private lemma four_pow_div_succ_mul_choose_le (n : ℕ) :
    (4 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)) ≤ 2 := by
  have hcb := four_pow_div_two_mul_choose_le n
  have hpos_cb : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsq : Real.sqrt (n + 1 : ℝ) ≤ (n + 1 : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  rw [div_le_iff₀ (mul_pos (by positivity) hpos_cb)]
  calc
    (4 : ℝ) ^ (n + 1) ≤ 2 * Real.sqrt (n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) :=
      (div_le_iff₀ hpos_cb).mp hcb
    _ ≤ 2 * (n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) := by gcongr
    _ = 2 * ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by ring

private lemma harmonic_nonneg_cast (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  exact_mod_cast (Finset.sum_nonneg fun _ _ ↦ by positivity : 0 ≤ harmonic n)

private lemma log_le_four_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht _)
  rw [Real.log_rpow ht] at h1
  linarith

private lemma harmonic_cast_le_five_rpow_quarter (n : ℕ) :
    (harmonic n : ℝ) ≤ 5 * ((n + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  have h1 : (harmonic n : ℝ) ≤ 1 + Real.log (n + 1 : ℝ) := by
    cases n with
    | zero =>
      simp only [harmonic_zero, Rat.cast_zero, Nat.cast_zero, zero_add, Real.log_one, add_zero]
      linarith
    | succ m =>
      have hb := harmonic_le_one_add_log (m + 1)
      have hlog : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) + 1 : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      push_cast at hb hlog ⊢
      linarith
  have h2 := log_le_four_rpow_quarter (by positivity : (0 : ℝ) < (n + 1 : ℝ))
  have h3 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  linarith

private lemma harmonic_two_mul_add_one_le (n : ℕ) :
    (harmonic (2 * n + 1) : ℝ) ≤ 10 * ((n + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  have h1 := harmonic_cast_le_five_rpow_quarter (2 * n + 1)
  have h2 : ((2 * n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
  have h3 : (((2 * n + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * ((n : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h3
  have h2q : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
    simpa using this
  push_cast at h1 h3 ⊢
  nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (1 / 4 : ℝ)]

private lemma harmonic_two_mul_succ_le (n : ℕ) :
    (harmonic (2 * (n + 1)) : ℝ) ≤ 11 * ((n + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, harmonic_succ, Rat.cast_add, Rat.cast_inv,
    Rat.cast_natCast]
  have h1 := harmonic_two_mul_add_one_le n
  have h2 : (((2 * n + 1 + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n + 1 + 1))
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  linarith

private lemma summable_inv_add_one_rpow_five_quarters :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-(5 / 4 : ℝ)))) := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).comp_injective
    (add_left_injective 1)
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity :
    (0 : ℝ) ≤ (n : ℝ) + 1)]

private lemma summable_inv_add_one_rpow_three_halves :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
    (add_left_injective 1)
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity :
    (0 : ℝ) ≤ (n : ℝ) + 1)]

private lemma norm_pow_div_sq_mul_centralBinom_le {u : ℝ} (hu : |u| ≤ 4) (n : ℕ) :
    ‖u ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))‖ ≤
      2 * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hcb_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity :
    (0 : ℝ) < (n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ))]
  calc
    |u| ^ (n + 1) / ((n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ))
        ≤ 4 ^ (n + 1) / ((n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by
          gcongr
    _ = (4 ^ (n + 1) / ((2 * (n + 1)).choose (n + 1) : ℝ)) / (n + 1 : ℝ) ^ 2 := by
          rw [div_div, mul_comm]
    _ ≤ (2 * Real.sqrt (n + 1 : ℝ)) / (n + 1 : ℝ) ^ 2 := by
          gcongr; exact four_pow_div_two_mul_choose_le n
    _ = 2 * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_natCast (n + 1 : ℝ) 2,
            ← Real.rpow_sub hn_pos]
          congr 2; norm_num

/-- Summability of $\sum_{n=1}^{\infty} u^n / (n^2 \binom{2n}{n})$ for $|u| \le 4$. -/
theorem summable_pow_div_sq_mul_centralBinom {u : ℝ} (hu : |u| ≤ 4) :
    Summable (fun n : ℕ ↦
      u ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) :=
  (summable_inv_add_one_rpow_three_halves.mul_left 2).of_norm_bounded
    (norm_pow_div_sq_mul_centralBinom_le hu)

/-- Summability of $\sum_{n=1}^{\infty} u^n / (n^3 \binom{2n}{n})$ for $|u| \le 4$. -/
theorem summable_pow_div_cube_mul_centralBinom {u : ℝ} (hu : |u| ≤ 4) :
    Summable (fun n : ℕ ↦
      u ^ (n + 1) / (((n + 1 : ℝ) ^ 3) * ((2 * (n + 1)).choose (n + 1) : ℝ))) := by
  refine (summable_inv_add_one_rpow_three_halves.mul_left 2).of_norm_bounded fun n ↦ ?_
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : ‖u ^ (n + 1) / (((n + 1 : ℝ) ^ 3) * ((2 * (n + 1)).choose (n + 1) : ℝ))‖ ≤
      ‖u ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))‖ := by
    have hcb_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 3 * ((2 * (n + 1)).choose (n + 1) : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ))]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hpow : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 3 := pow_le_pow_right₀ h1 (by decide)
    exact mul_le_mul_of_nonneg_right hpow hcb_pos.le
  exact hle.trans (norm_pow_div_sq_mul_centralBinom_le hu n)

private lemma norm_harmonic_mul_pow_le {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C * ((n + 1 : ℝ) ^ (1 / 4 : ℝ))) {u : ℝ} (hu : |u| ≤ 4) (n : ℕ) :
    ‖c n * u ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))‖ ≤
      2 * C * ((n + 1 : ℝ) ^ (-(5 / 4 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [mul_div_assoc, norm_mul, Real.norm_eq_abs]
  calc
    |c n| * ‖u ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))‖
        ≤ (C * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) * (2 * (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (hc n) (norm_pow_div_sq_mul_centralBinom_le hu n)
            (norm_nonneg _) (by positivity)
    _ = 2 * C * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) * (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    _ = 2 * C * ((n + 1 : ℝ) ^ (-(5 / 4 : ℝ))) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num

/-- Summability of $\sum_{n=1}^{\infty} H_{n-1} u^n / (n^2 \binom{2n}{n})$ for $|u| \le 4$. -/
theorem summable_harmonic_pred_mul_pow_div_sq_mul_centralBinom {u : ℝ} (hu : |u| ≤ 4) :
    Summable (fun n : ℕ ↦
      (harmonic n : ℝ) * u ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) :=
  (summable_inv_add_one_rpow_five_quarters.mul_left (2 * 5)).of_norm_bounded <|
    norm_harmonic_mul_pow_le (by norm_num) (fun n ↦ by
      rw [abs_of_nonneg (harmonic_nonneg_cast n)]
      exact harmonic_cast_le_five_rpow_quarter n) hu

/-- Summability of $\sum_{n=1}^{\infty} H_{2n-1} u^n / (n^2 \binom{2n}{n})$ for $|u| \le 4$. -/
theorem summable_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom {u : ℝ} (hu : |u| ≤ 4) :
    Summable (fun n : ℕ ↦
      (harmonic (2 * n + 1) : ℝ) * u ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) :=
  (summable_inv_add_one_rpow_five_quarters.mul_left (2 * 10)).of_norm_bounded <|
    norm_harmonic_mul_pow_le (by norm_num) (fun n ↦ by
      rw [abs_of_nonneg (harmonic_nonneg_cast (2 * n + 1))]
      exact harmonic_two_mul_add_one_le n) hu

/-- Summability of $\sum_{n=1}^{\infty} (H_{2n} - H_{n-1}) u^n / (n^2 \binom{2n}{n})$ for
$|u| \le 4$. -/
theorem summable_harmonic_two_mul_sub_pred_mul_pow_div_sq_mul_centralBinom {u : ℝ} (hu : |u| ≤ 4) :
    Summable (fun n : ℕ ↦
      ((harmonic (2 * (n + 1)) : ℝ) - (harmonic n : ℝ)) * u ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) :=
  (summable_inv_add_one_rpow_five_quarters.mul_left (2 * 16)).of_norm_bounded <|
    norm_harmonic_mul_pow_le (by norm_num) (fun n ↦ by
      have h1 := harmonic_two_mul_succ_le n
      have h2 := harmonic_cast_le_five_rpow_quarter n
      have hnn1 : 0 ≤ (harmonic (2 * (n + 1)) : ℝ) := harmonic_nonneg_cast _
      have hnn2 : 0 ≤ (harmonic n : ℝ) := harmonic_nonneg_cast _
      rw [abs_le]
      constructor <;> linarith) hu

end Summability

/-! ### Termwise Differentiation and ODE Reduction -/

section PowerSeriesCalculus

private lemma centralBinom_succ_eq (n : ℕ) :
    ((n + 1 : ℝ) + 1) * ((2 * (n + 2)).choose (n + 2) : ℝ) =
      2 * (2 * (n + 1 : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ (n + 1))
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  push_cast at h ⊢
  linarith

private lemma summable_odd_series {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, |a n| ≤ C * ((n + 1 : ℝ) ^ 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ |a n| * r ^ (2 * n)) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2) * (r ^ 2) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_of_nonneg (sq_nonneg r)]; exact hr2)
  have hshift : Summable (fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2) * (r ^ 2) ^ n) := by
    have h1 := ((summable_nat_add_iff 1).mpr hbase).mul_left C
    have h2 : Summable (fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2) * ((r ^ 2) ^ n * r ^ 2)) :=
      h1.congr fun n ↦ by push_cast; rw [pow_succ]; ring
    by_cases hr_eq : r = 0
    · subst hr_eq
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [zero_pow (by omega : n ≠ 0)]
    · have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_eq
      exact (h2.mul_right (r ^ 2)⁻¹).congr fun n ↦ by
        rw [mul_assoc, mul_assoc, mul_inv_cancel_right₀ hr2_ne]; ring
  refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (sq_nonneg r) n)

/-- Termwise derivative on $(-1, 1)$ of the odd inverse central binomial generating series
$\sum_{n=0}^{\infty} c_n \frac{4^{n+1} x^{2n+1}}{(n + 1)\binom{2n+2}{n+1}}$. -/
theorem hasDerivAt_odd_invBinom {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C * (n + 1 : ℝ)) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℕ, c n * (4 : ℝ) ^ (n + 1) * t ^ (2 * n + 1) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)))
      (∑' n : ℕ, (2 * (n : ℝ) + 1) * c n * (4 : ℝ) ^ (n + 1) * x ^ (2 * n) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) x := by
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : |x| < r := by dsimp [r]; linarith
  have hu : Summable (fun n : ℕ ↦ (6 * C * ((n + 1 : ℝ) ^ 2)) * r ^ (2 * n)) := by
    have h := summable_odd_series (a := fun n ↦ 6 * C * ((n + 1 : ℝ) ^ 2)) (C := 6 * C)
      (fun n ↦ by rw [abs_of_nonneg (by positivity)]) hr0.le hr1
    exact h.congr fun n ↦ by rw [abs_of_nonneg (by positivity)]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (t : ℝ) ↦ c n * (4 : ℝ) ^ (n + 1) * t ^ (2 * n + 1) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)))
    (g' := fun n (t : ℝ) ↦ (2 * (n : ℝ) + 1) * c n * (4 : ℝ) ^ (n + 1) * t ^ (2 * n) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n t _ ↦ ?_) (fun n t ht ↦ ?_) ⟨by linarith, hr0⟩ ?_ (abs_lt.mp hxr)
  · have h1 := ((hasDerivAt_pow (2 * n + 1) t).const_mul (c n * (4 : ℝ) ^ (n + 1))).div_const
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))
    refine h1.congr_deriv ?_
    push_cast; ring
  · have htr : |t| ≤ r := (abs_lt.mpr ht).le
    have h1 : (2 * (n : ℝ) + 1) ≤ 3 * (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 := four_pow_div_succ_mul_choose_le n
    have hcb_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [Real.norm_eq_abs, show (2 * (n : ℝ) + 1) * c n * (4 : ℝ) ^ (n + 1) * t ^ (2 * n) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)) =
        ((2 * (n : ℝ) + 1) * c n) * ((4 : ℝ) ^ (n + 1) /
          ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) * t ^ (2 * n) by ring,
      abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1),
      abs_of_pos (div_pos (by positivity) (mul_pos (by positivity) hcb_pos))]
    have h3 : (2 * (n : ℝ) + 1) * |c n| ≤ 3 * C * ((n + 1 : ℝ) ^ 2) := by
      have := mul_le_mul h1 (hc n) (abs_nonneg _) (by positivity)
      linarith
    have h4 : (2 * (n : ℝ) + 1) * |c n| *
        ((4 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) ≤
        6 * C * ((n + 1 : ℝ) ^ 2) := by
      have := mul_le_mul h3 h2 (by positivity) (by positivity)
      linarith
    exact mul_le_mul h4 (pow_le_pow_left₀ (abs_nonneg t) htr (2 * n))
      (by positivity) (by positivity)
  · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div]
    exact summable_zero

/-- Termwise derivative on $(-1, 1)$ of the even inverse central binomial generating series
$\sum_{n=0}^{\infty} c_n \frac{(4 x^2)^{n+1}}{(n + 1)^2 \binom{2n+2}{n+1}}$. -/
theorem hasDerivAt_even_invBinom {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C * (n + 1 : ℝ)) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℕ, c n * (4 * t ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)))
      (2 * ∑' n : ℕ, c n * (4 : ℝ) ^ (n + 1) * x ^ (2 * n + 1) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) x := by
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : |x| < r := by dsimp [r]; linarith
  have hu : Summable (fun n : ℕ ↦ (4 * C * ((n + 1 : ℝ) ^ 2)) * r ^ (2 * n)) := by
    have h := summable_odd_series (a := fun n ↦ 4 * C * ((n + 1 : ℝ) ^ 2)) (C := 4 * C)
      (fun n ↦ by rw [abs_of_nonneg (by positivity)]) hr0.le hr1
    exact h.congr fun n ↦ by rw [abs_of_nonneg (by positivity)]
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (t : ℝ) ↦ c n * (4 * t ^ 2) ^ (n + 1) /
      (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)))
    (g' := fun n (t : ℝ) ↦ 2 * (c n * (4 : ℝ) ^ (n + 1) * t ^ (2 * n + 1) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n t _ ↦ ?_) (fun n t ht ↦ ?_) ⟨by linarith, hr0⟩ ?_ (abs_lt.mp hxr)
  · have hpow : (fun u : ℝ ↦ c n * (4 * u ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
        fun u : ℝ ↦ c n * (4 : ℝ) ^ (n + 1) * u ^ (2 * n + 2) /
          (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by
      ext u; rw [mul_pow, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]; ring
    rw [hpow]
    have h1 := ((hasDerivAt_pow (2 * n + 2) t).const_mul (c n * (4 : ℝ) ^ (n + 1))).div_const
      (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))
    refine h1.congr_deriv ?_
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hn1]
  · have htr : |t| ≤ r := (abs_lt.mpr ht).le
    have h2 := four_pow_div_succ_mul_choose_le n
    have hcb_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [Real.norm_eq_abs, show 2 * (c n * (4 : ℝ) ^ (n + 1) * t ^ (2 * n + 1) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
        (2 * c n) * ((4 : ℝ) ^ (n + 1) /
          ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) * (t ^ (2 * n) * t) by
        rw [pow_succ]; ring,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos two_pos,
      abs_of_pos (div_pos (by positivity) (mul_pos (by positivity) hcb_pos))]
    have h3 : 2 * |c n| ≤ 2 * C * ((n + 1 : ℝ) ^ 2) := by
      have hn1 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [hc n]
    have h4 : 2 * |c n| * ((4 : ℝ) ^ (n + 1) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) ≤ 4 * C * ((n + 1 : ℝ) ^ 2) := by
      have := mul_le_mul h3 h2 (by positivity) (by positivity)
      linarith
    have h5 : |t| ^ (2 * n) * |t| ≤ r ^ (2 * n) := by
      calc
        |t| ^ (2 * n) * |t| ≤ |t| ^ (2 * n) * 1 :=
          mul_le_mul_of_nonneg_left (htr.trans hr1.le) (by positivity)
        _ = |t| ^ (2 * n) := mul_one _
        _ ≤ r ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg t) htr (2 * n)
    exact mul_le_mul h4 h5 (by positivity) (by positivity)
  · simp only [zero_pow two_ne_zero, mul_zero, zero_pow (Nat.succ_ne_zero _), zero_div]
    exact summable_zero

/-- First-order linear differential identity on $(-1, 1)$ for the weighted odd inverse central
binomial generating series
$g_c(x) = \sum_{n=0}^{\infty} c_n \frac{4^{n+1} x^{2n+1}}{(n + 1)\binom{2n+2}{n+1}}$:
$$(1 - x^2) g_c'(x) - x g_c(x)
  = 2 c_0 + \sum_{n=0}^{\infty} 2 (c_{n+1} - c_n) \frac{4^{n+1} x^{2n+2}}{\binom{2n+2}{n+1}}.$$ -/
theorem ode_odd_invBinom {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C * (n + 1 : ℝ)) {x : ℝ} (hx : |x| < 1) :
    (1 - x ^ 2) * (∑' n : ℕ, (2 * (n : ℝ) + 1) * c n * (4 : ℝ) ^ (n + 1) * x ^ (2 * n) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) -
      x * (∑' n : ℕ, c n * (4 : ℝ) ^ (n + 1) * x ^ (2 * n + 1) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
    2 * c 0 + ∑' n : ℕ, 2 * (c (n + 1) - c n) * (4 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) /
      ((2 * (n + 1)).choose (n + 1) : ℝ) := by
  let a : ℕ → ℝ := fun n ↦
    c n * (4 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))
  have ha_bound : ∀ n : ℕ, |(2 * (n : ℝ) + 1) * a n| ≤ 6 * C * ((n + 1 : ℝ) ^ 2) := fun n ↦ by
    dsimp only [a]
    have h2 := four_pow_div_succ_mul_choose_le n
    have hcb_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [show (2 * (n : ℝ) + 1) * (c n * (4 : ℝ) ^ (n + 1) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
        (2 * (n : ℝ) + 1) * c n * ((4 : ℝ) ^ (n + 1) /
          ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) by ring,
      abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1),
      abs_of_pos (div_pos (by positivity) (mul_pos (by positivity) hcb_pos))]
    have h1 : (2 * (n : ℝ) + 1) * |c n| ≤ 3 * C * ((n + 1 : ℝ) ^ 2) := by
      have := mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        2 * (n : ℝ) + 1 ≤ 3 * (n + 1 : ℝ)) (hc n) (abs_nonneg _) (by positivity)
      linarith
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hs1 : Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * a n * x ^ (2 * n)) := by
    refine (summable_odd_series (a := fun n ↦ (2 * (n : ℝ) + 1) * a n) (C := 6 * C)
      ha_bound (abs_nonneg x) hx).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hs2 : Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * a n * x ^ (2 * (n + 1))) := by
    refine (hs1.mul_left (x ^ 2)).congr fun n ↦ ?_
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
  have hs3 : Summable (fun n : ℕ ↦ a n * x ^ (2 * (n + 1))) := by
    refine hs2.norm.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
    have h1 : 1 ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : |a n| ≤ (2 * (n : ℝ) + 1) * |a n| := le_mul_of_one_le_left (abs_nonneg _) h1
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hrew1 : (∑' n : ℕ, (2 * (n : ℝ) + 1) * c n * (4 : ℝ) ^ (n + 1) * x ^ (2 * n) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      ∑' n : ℕ, (2 * (n : ℝ) + 1) * a n * x ^ (2 * n) :=
    tsum_congr fun n ↦ by dsimp only [a]; ring
  have hrew2 : (∑' n : ℕ, c n * (4 : ℝ) ^ (n + 1) * x ^ (2 * n + 1) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      ∑' n : ℕ, a n * x ^ (2 * n + 1) :=
    tsum_congr fun n ↦ by dsimp only [a]; ring
  rw [hrew1, hrew2, sub_mul, one_mul, ← tsum_mul_left, ← tsum_mul_left]
  have hx2 : (∑' n : ℕ, x ^ 2 * ((2 * (n : ℝ) + 1) * a n * x ^ (2 * n))) =
      ∑' n : ℕ, (2 * (n : ℝ) + 1) * a n * x ^ (2 * (n + 1)) :=
    tsum_congr fun n ↦ by rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
  have hx1 : (∑' n : ℕ, x * (a n * x ^ (2 * n + 1))) =
      ∑' n : ℕ, a n * x ^ (2 * (n + 1)) :=
    tsum_congr fun n ↦ by rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]; ring
  rw [hx2, hx1, hs1.tsum_eq_zero_add]
  have hs1_shift : Summable (fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 1) *
      x ^ (2 * (n + 1))) := (summable_nat_add_iff 1).mpr hs1
  have ha0 : (2 * ((0 : ℕ) : ℝ) + 1) * a 0 * x ^ (2 * 0) = 2 * c 0 := by
    dsimp only [a]; norm_num [Nat.choose]; ring
  rw [ha0, add_sub_assoc, add_sub_assoc, ← hs1_shift.tsum_sub hs2,
    ← (hs1_shift.sub hs2).tsum_sub hs3]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hstep : (2 * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 1) - (2 * (n : ℝ) + 1) * a n - a n =
      2 * (c (n + 1) - c n) * (4 : ℝ) ^ (n + 1) / ((2 * (n + 1)).choose (n + 1) : ℝ) := by
    dsimp only [a]
    have hcb_rec := centralBinom_succ_eq n
    have hcb_ne : ((2 * (n + 1)).choose (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2n3_ne : (2 * (n + 1 : ℝ) + 1) ≠ 0 := by positivity
    have ha1 : (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (c (n + 1) * (4 : ℝ) ^ (n + 1 + 1) /
          (((n + 1 : ℕ) + 1 : ℝ) * ((2 * (n + 1 + 1)).choose (n + 1 + 1) : ℝ))) =
        2 * c (n + 1) * (4 : ℝ) ^ (n + 1) / ((2 * (n + 1)).choose (n + 1) : ℝ) := by
      push_cast
      rw [show (n + 1 + 1 : ℕ) = n + 2 by omega, pow_succ (4 : ℝ) (n + 1), hcb_rec]
      field_simp [hcb_ne, h2n3_ne]
      ring
    rw [ha1]
    field_simp [hn1_ne, hcb_ne]
    ring
  calc
    (2 * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 1) * x ^ (2 * (n + 1)) -
        (2 * (n : ℝ) + 1) * a n * x ^ (2 * (n + 1)) - a n * x ^ (2 * (n + 1))
        = ((2 * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 1) - (2 * (n : ℝ) + 1) * a n - a n) *
            x ^ (2 * (n + 1)) := by ring
    _ = 2 * (c (n + 1) - c n) * (4 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) /
          ((2 * (n + 1)).choose (n + 1) : ℝ) := by rw [hstep]; ring

private lemma eq_zero_on_Icc_of_deriv_eq_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 π))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt f 0 t)
    (hf0 : f 0 = 0) : ∀ θ ∈ Set.Icc (0 : ℝ) π, f θ = 0 := by
  have hconst_oo : ∀ x ∈ Set.Ioo (0 : ℝ) π, f x = 0 := by
    intro x hx
    have hconst : ∀ y ∈ Set.Ioo (0 : ℝ) π, f y = f x := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hderiv u hu).deriv) hy hx
    have hlim1 : Tendsto f (𝓝[>] 0) (𝓝 (f x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
      exact (hconst u hu).symm
    have hlim2 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hc0 := hcont 0 ⟨le_rfl, Real.pi_pos.le⟩
      rw [ContinuousWithinAt, hf0] at hc0
      have hmap : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝[Set.Icc 0 π] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
        exact ⟨hu.1.le, hu.2.le⟩
      exact hc0.comp hmap
    exact tendsto_nhds_unique hlim1 hlim2
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · exact hf0
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθpi
    · have hlim1 : Tendsto f (𝓝[<] π) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with u hu
        exact (hconst_oo u hu).symm
      have hlim2 : Tendsto f (𝓝[<] π) (𝓝 (f π)) := by
        have hcpi := hcont π ⟨Real.pi_pos.le, le_rfl⟩
        have hmap : Tendsto (fun u : ℝ ↦ u) (𝓝[<] π) (𝓝[Set.Icc 0 π] π) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with u hu
          exact ⟨hu.1.le, hu.2.le⟩
        exact hcpi.tendsto.comp hmap
      exact tendsto_nhds_unique hlim2 hlim1
    · exact hconst_oo θ ⟨hθ0, hθpi⟩

private lemma continuousOn_even_invBinom {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C * ((n + 1 : ℝ) ^ (1 / 4 : ℝ))) :
    ContinuousOn
      (fun θ : ℝ ↦ ∑' n : ℕ, c n * (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) (Set.Icc 0 π) := by
  refine continuousOn_tsum (fun n ↦ (by fun_prop : Continuous _).continuousOn)
    (summable_inv_add_one_rpow_five_quarters.mul_left (2 * C)) fun n θ _ ↦ ?_
  have hu : |4 * Real.sin (θ / 2) ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.sin_sq_le_one (θ / 2)]
  exact norm_harmonic_mul_pow_le hC hc hu n

private lemma sin_half_abs_lt_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    |Real.sin (t / 2)| < 1 := by
  have hpos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  have hlt : Real.sin (t / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [ht.2])
  rwa [abs_of_pos hpos]

private lemma hasDerivAt_sin_half (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (u / 2)) (Real.cos (t / 2) / 2) t := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  refine ((Real.hasDerivAt_sin (t / 2)).comp t hdiv).congr_deriv ?_
  ring

private lemma cos_half_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    0 < Real.cos (t / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩

private lemma sqrt_one_sub_sin_half_sq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    Real.sqrt (1 - Real.sin (t / 2) ^ 2) = Real.cos (t / 2) := by
  rw [show 1 - Real.sin (t / 2) ^ 2 = Real.cos (t / 2) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (t / 2)], Real.sqrt_sq (cos_half_pos_of_mem_Ioo ht).le]

private lemma arcsin_sin_half {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    Real.arcsin (Real.sin (t / 2)) = t / 2 :=
  Real.arcsin_sin (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2])

end PowerSeriesCalculus

/-! ### Arcsine and Arcsine-Squared Series -/

section ArcsineSeries

/-- Arcsine inverse central binomial generating series: for $|x| < 1$,
$$\sum_{n=1}^{\infty} \frac{4^n x^{2n-1}}{n \binom{2n}{n}}
  = \frac{2 \arcsin x}{\sqrt{1 - x^2}}.$$ -/
theorem tsum_pow_div_mul_centralBinom_eq_arcsin_div_sqrt {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (4 : ℝ) ^ (n + 1) * x ^ (2 * n + 1) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      2 * Real.arcsin x / Real.sqrt (1 - x ^ 2) := by
  let g : ℝ → ℝ := fun t ↦
    ∑' n : ℕ, (4 : ℝ) ^ (n + 1) * t ^ (2 * n + 1) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))
  let F : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t ^ 2) * g t - 2 * Real.arcsin t
  have hF_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have ht_abs : |t| < 1 := abs_lt.mpr ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
    have hg0 := hasDerivAt_odd_invBinom (c := fun _ ↦ (1 : ℝ)) (C := 1) zero_le_one
      (fun n ↦ by simp) ht_abs
    have hg : HasDerivAt g (∑' n : ℕ, (2 * (n : ℝ) + 1) * (4 : ℝ) ^ (n + 1) * t ^ (2 * n) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) t := by
      simpa only [one_mul, mul_one] using hg0
    have hode := ode_odd_invBinom (c := fun _ ↦ (1 : ℝ)) (C := 1) zero_le_one
      (fun n ↦ by simp) ht_abs
    simp only [sub_self, mul_zero, zero_mul, zero_div, tsum_zero, add_zero, mul_one] at hode
    have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
        (-t / Real.sqrt (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t := by
        refine ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv ?_; ring
      refine ((hasDerivAt_sqrt h1t.ne').comp t h1).congr_deriv ?_
      field_simp [hsq_pos.ne']
    have harcsin : HasDerivAt (fun u : ℝ ↦ 2 * Real.arcsin u) (2 / Real.sqrt (1 - t ^ 2)) t :=
      ((Real.hasDerivAt_arcsin (ne_of_gt ht.1) (ne_of_lt ht.2)).const_mul 2).congr_deriv (by ring)
    refine ((hsqrt.mul hg).sub harcsin).congr_deriv ?_
    dsimp only [g] at hode ⊢
    have hsq_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
    field_simp [hsq_pos.ne']
    have hode' : (1 - t ^ 2) * (∑' n : ℕ, (2 * (n : ℝ) + 1) * (4 : ℝ) ^ (n + 1) * t ^ (2 * n) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) -
        t * (∑' n : ℕ, (4 : ℝ) ^ (n + 1) * t ^ (2 * n + 1) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) = 2 := by
      simpa only [one_mul] using hode
    rw [hsq_sq]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF_const := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hF_deriv t ht).deriv) (abs_lt.mp hx) h0_mem
  have hF0 : F 0 = 0 := by
    dsimp only [F, g]
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, tsum_zero, Real.arcsin_zero,
      sub_zero]
  rw [hF0] at hF_const
  dsimp only [F, g] at hF_const
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
  have h1 : Real.sqrt (1 - x ^ 2) * (∑' n : ℕ, (4 : ℝ) ^ (n + 1) * x ^ (2 * n + 1) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) = 2 * Real.arcsin x :=
    sub_eq_zero.mp hF_const
  rw [eq_div_iff hsq_ne, mul_comm, h1]

/-- Arcsine-squared inverse central binomial generating series: for every $\theta \in [0, \pi]$,
$$\sum_{n=1}^{\infty} \frac{(4 \sin^2(\theta / 2))^n}{n^2 \binom{2n}{n}} = \frac{\theta^2}{2}.$$ -/
theorem tsum_pow_div_sq_mul_centralBinom_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    (∑' n : ℕ, (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) = θ ^ 2 / 2 := by
  let S : ℝ → ℝ := fun t ↦
    ∑' n : ℕ, (1 : ℝ) * (4 * Real.sin (t / 2) ^ 2) ^ (n + 1) /
      (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))
  have hS_cont : ContinuousOn S (Set.Icc 0 π) :=
    continuousOn_even_invBinom zero_le_one fun n ↦ by
      rw [abs_one, one_mul]
      exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) π, S t - t ^ 2 / 2 = 0 := by
    refine eq_zero_on_Icc_of_deriv_eq_zero (hS_cont.sub (by fun_prop)) (fun t ht ↦ ?_) ?_
    · have hsin_lt := sin_half_abs_lt_one ht
      have hcos_pos := cos_half_pos_of_mem_Ioo ht
      have hsqrt := sqrt_one_sub_sin_half_sq ht
      have harcsin := arcsin_sin_half ht
      have hcomp := (hasDerivAt_even_invBinom (c := fun _ ↦ (1 : ℝ)) (C := 1) zero_le_one
        (fun n ↦ by simp) hsin_lt).comp t (hasDerivAt_sin_half t)
      have hS_eq : HasDerivAt S t t := by
        refine hcomp.congr_deriv ?_
        simp only [one_mul, tsum_pow_div_mul_centralBinom_eq_arcsin_div_sqrt hsin_lt, hsqrt,
          harcsin]
        field_simp [hcos_pos.ne']
      have hrhs : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact (hS_eq.sub hrhs).congr_deriv (by ring)
    · dsimp only [S]
      simp only [zero_div, Real.sin_zero, zero_pow two_ne_zero, mul_zero,
        zero_pow (Nat.succ_ne_zero _), zero_div, tsum_zero, sub_self]
  simpa only [S, one_mul] using sub_eq_zero.mp (hzero θ hθ)

end ArcsineSeries

end Real
