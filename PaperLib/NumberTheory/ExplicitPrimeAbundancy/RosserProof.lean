module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Nth
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ChebyshevUpperBound
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of Rosser's Explicit `n`-th Prime Lower Bound

This module completes the unconditional proof under standard Lean axioms of Rosser's theorem
(1939, Theorem 1):
for every `n : ℕ`, `(n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ)`.

* For `n ≥ 2900`, we combine `Chebyshev.primeCounting_eq_theta_div_log_add_integral`,
  `Chebyshev.theta_le_log4_mul_x`, an explicit upper bound on `∫_2^x dt / (log t)^2`, and
  `Complex.chebyshev_theta_upper_for_rosser` to prove `π(⌊(n + 1) log (n + 1)⌋) ≤ n`, whence
  `(n + 1) log (n + 1) ≤ p_n`.
* For `n < 2900`, a verified trial-division sieve up to `26400` checks all `2900` primes
  `p_0, ..., p_{2899} = 26399` against `(n + 1) * (32 * (n + 1))^32 ≤ (32 * (n + 1) + p_n)^32`,
  which implies `(n + 1) * log (n + 1) ≤ p_n` via `1 + t ≤ exp t`.
-/

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Nat

/-! ### 1. Explicit Upper Bound on `∫_2^x dt / (log t)^2` for `x ≥ exp 10` -/

private lemma continuousOn_inv_log_sq {a b : ℝ} (ha : 2 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ 1 / (Real.log t) ^ 2) (Icc a b) := by
  intro t ht
  have ht2 : 2 ≤ t := ha.trans ht.1
  have ht_pos : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog_cont : ContinuousAt Real.log t := Real.continuousAt_log ht_pos.ne'
  exact (continuousAt_const.div (hlog_cont.pow 2) (pow_ne_zero 2 hlog_pos.ne')).continuousWithinAt

private lemma integral_inv_log_sq_piece {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (Real.log t) ^ 2 ≤ (b - a) / (Real.log a) ^ 2 := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (Real.log t) ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_inv_log_sq ha
  have hle : ∫ t in a..b, 1 / (Real.log t) ^ 2 ≤ ∫ _ in a..b, 1 / (Real.log a) ^ 2 := by
    refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun t ht ↦ ?_
    have hlog_a : 0 < Real.log a := Real.log_pos (by linarith)
    have hlog_le : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1
    gcongr
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at hle
  exact hle

private lemma integral_inv_log_sq_exp6 :
    ∫ t in (2 : ℝ)..(Real.exp 6), 1 / (Real.log t) ^ 2 ≤ 2924 / 100 := by
  set e : ℝ := Real.exp 1
  have he_lo : (27182 / 10000 : ℝ) ≤ e := by linarith [Real.exp_one_gt_d9]
  have he_hi : e ≤ (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he_pos : 0 < e := Real.exp_pos 1
  have hlog2_lo : (6931 / 10000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hint_all : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ 1 / (Real.log t) ^ 2) volume a b := fun a b ha hab ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_inv_log_sq ha
  have hexp_pow : ∀ k : ℕ, Real.exp (k : ℝ) = e ^ k := fun k ↦ by
    simp only [e, ← Real.exp_natCast_mul, mul_one]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have he23 : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
  have he34 : Real.exp 3 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
  have he45 : Real.exp 4 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
  have he56 : Real.exp 5 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
  have hsplit : ∫ t in (2 : ℝ)..(Real.exp 6), 1 / (Real.log t) ^ 2 =
      (∫ t in (2 : ℝ)..(Real.exp 1), 1 / (Real.log t) ^ 2) +
      (∫ t in (Real.exp 1)..(Real.exp 2), 1 / (Real.log t) ^ 2) +
      (∫ t in (Real.exp 2)..(Real.exp 3), 1 / (Real.log t) ^ 2) +
      (∫ t in (Real.exp 3)..(Real.exp 4), 1 / (Real.log t) ^ 2) +
      (∫ t in (Real.exp 4)..(Real.exp 5), 1 / (Real.log t) ^ 2) +
      (∫ t in (Real.exp 5)..(Real.exp 6), 1 / (Real.log t) ^ 2) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 2 (Real.exp 1) le_rfl h2e) (hint_all (Real.exp 1) (Real.exp 2) h2e he12)
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 2 (Real.exp 2) le_rfl (h2e.trans he12))
      (hint_all (Real.exp 2) (Real.exp 3) (h2e.trans he12) he23)
    have s3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 2 (Real.exp 3) le_rfl (by linarith))
      (hint_all (Real.exp 3) (Real.exp 4) (by linarith) he34)
    have s4 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 2 (Real.exp 4) le_rfl (by linarith))
      (hint_all (Real.exp 4) (Real.exp 5) (by linarith) he45)
    have s5 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 2 (Real.exp 5) le_rfl (by linarith))
      (hint_all (Real.exp 5) (Real.exp 6) (by linarith) he56)
    linarith
  have hp0 : ∫ t in (2 : ℝ)..(Real.exp 1), 1 / (Real.log t) ^ 2 ≤
      (27183 / 10000 - 2) / (6931 / 10000) ^ 2 := by
    calc ∫ t in (2 : ℝ)..(Real.exp 1), 1 / (Real.log t) ^ 2
        ≤ (e - 2) / (Real.log 2) ^ 2 := integral_inv_log_sq_piece le_rfl h2e
      _ ≤ (27183 / 10000 - 2) / (6931 / 10000) ^ 2 := by gcongr
  have hpk : ∀ k : ℕ, 1 ≤ k →
      ∫ t in (Real.exp (k : ℝ))..(Real.exp ((k + 1 : ℕ) : ℝ)), 1 / (Real.log t) ^ 2 ≤
        (27183 / 10000 - 1) * (27183 / 10000) ^ k / (k : ℝ) ^ 2 := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hge2 : (2 : ℝ) ≤ Real.exp (k : ℝ) := h2e.trans (Real.exp_le_exp.mpr hk1)
    have hle : Real.exp (k : ℝ) ≤ Real.exp ((k + 1 : ℕ) : ℝ) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hstep := integral_inv_log_sq_piece hge2 hle
    rw [Real.log_exp] at hstep
    have hdiff : Real.exp ((k + 1 : ℕ) : ℝ) - Real.exp (k : ℝ) = (e - 1) * e ^ k := by
      rw [hexp_pow (k + 1), hexp_pow k, pow_succ]; ring
    rw [hdiff] at hstep
    have hek : e ^ k ≤ (27183 / 10000 : ℝ) ^ k := pow_le_pow_left₀ he_pos.le he_hi k
    have hmul : (e - 1) * e ^ k ≤ (27183 / 10000 - 1) * (27183 / 10000) ^ k :=
      mul_le_mul (by linarith) hek (by positivity) (by norm_num)
    exact hstep.trans (div_le_div_of_nonneg_right hmul (by positivity))
  have hp1 := hpk 1 (by norm_num)
  have hp2 := hpk 2 (by norm_num)
  have hp3 := hpk 3 (by norm_num)
  have hp4 := hpk 4 (by norm_num)
  have hp5 := hpk 5 (by norm_num)
  norm_num at hp0 hp1 hp2 hp3 hp4 hp5
  rw [hsplit]
  simp only [one_div]
  linarith

private lemma integral_inv_log_sq_le {x : ℝ} (hx : Real.exp 10 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤
      x / (Real.log x) ^ 2 + (9 / 2) * x / (Real.log x) ^ 3 := by
  have he6_ge2 : (2 : ℝ) ≤ Real.exp 6 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact this.trans (Real.exp_le_exp.mpr (by norm_num))
  have he6_le : Real.exp 6 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ 1 / (Real.log t) ^ 2) volume 2 (Real.exp 6) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le he6_ge2]
    exact continuousOn_inv_log_sq le_rfl
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 1 / (Real.log t) ^ 2) volume (Real.exp 6) x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le he6_le]
    exact continuousOn_inv_log_sq he6_ge2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  -- On `[e^6, x]`, `F(t) = t / (log t)^2 + 4 * t / (log t)^3` has `F'(t) ≥ 1 / (log t)^2`.
  let F : ℝ → ℝ := fun t ↦ t / (Real.log t) ^ 2 + 4 * t / (Real.log t) ^ 3
  let f' : ℝ → ℝ := fun t ↦ 1 / (Real.log t) ^ 2 + (2 * Real.log t - 12) / (Real.log t) ^ 4
  have hF_deriv : ∀ t : ℝ, Real.exp 6 ≤ t → HasDerivAt F (f' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 6) ht
    have hlog_ge6 : 6 ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht
    have hlog_ne : Real.log t ≠ 0 := by linarith
    have hlog_d : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hlog2_d : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 2) (2 * Real.log t * t⁻¹) t := by
      have h := hlog_d.pow 2
      rw [show (Real.log ^ 2 : ℝ → ℝ) = fun y ↦ Real.log y ^ 2 from
        funext fun y ↦ Pi.pow_apply ..] at h
      exact h.congr_deriv (by norm_num)
    have hlog3_d : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 3) (3 * (Real.log t) ^ 2 * t⁻¹) t := by
      have h := hlog_d.pow 3
      rw [show (Real.log ^ 3 : ℝ → ℝ) = fun y ↦ Real.log y ^ 3 from
        funext fun y ↦ Pi.pow_apply ..] at h
      exact h.congr_deriv (by norm_num)
    have h1 := (hasDerivAt_id t).div hlog2_d (pow_ne_zero 2 hlog_ne)
    have h2 := ((hasDerivAt_id t).const_mul (4 : ℝ)).div hlog3_d (pow_ne_zero 3 hlog_ne)
    refine (h1.add h2).congr_deriv ?_
    simp only [f', id_eq]
    field_simp [ht_pos.ne', hlog_ne]
    ring
  have hf'_cont : ContinuousOn f' (uIcc (Real.exp 6) x) := by
    rw [uIcc_of_le he6_le]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 6) ht.1
    have hlog_ge6 : 6 ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht.1
    have hlog_ne : Real.log t ≠ 0 := by linarith
    have hlog_c : ContinuousAt Real.log t := Real.continuousAt_log ht_pos.ne'
    exact ((continuousAt_const.div (hlog_c.pow 2) (pow_ne_zero 2 hlog_ne)).add
      (((continuousAt_const.mul hlog_c).sub continuousAt_const).div (hlog_c.pow 4)
        (pow_ne_zero 4 hlog_ne))).continuousWithinAt
  have hint_tail : ∫ t in (Real.exp 6)..x, 1 / (Real.log t) ^ 2 ≤ F x - F (Real.exp 6) := by
    have hmono : ∫ t in (Real.exp 6)..x, 1 / (Real.log t) ^ 2 ≤ ∫ t in (Real.exp 6)..x, f' t := by
      refine intervalIntegral.integral_mono_on he6_le hint2 hf'_cont.intervalIntegrable
        fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 6) ht.1
      have hlog_ge6 : 6 ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht.1
      have hnn : 0 ≤ (2 * Real.log t - 12) / (Real.log t) ^ 4 :=
        div_nonneg (by linarith) (by positivity)
      simp only [f']; linarith
    have hFTC : ∫ t in (Real.exp 6)..x, f' t = F x - F (Real.exp 6) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [uIcc_of_le he6_le] at ht; exact hF_deriv t ht.1) hf'_cont.intervalIntegrable
    linarith
  have he_lo : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hFe6 : (1867 / 100 : ℝ) ≤ F (Real.exp 6) := by
    have hpow6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
    have he6_lo : (27182 / 10000 : ℝ) ^ 6 ≤ Real.exp 6 := by
      rw [hpow6]; exact pow_le_pow_left₀ (by norm_num) he_lo 6
    simp only [F, Real.log_exp]
    have hid : Real.exp 6 / (6 : ℝ) ^ 2 + 4 * Real.exp 6 / 6 ^ 3 = (5 / 108) * Real.exp 6 := by
      ring
    rw [hid]
    calc (1867 / 100 : ℝ) ≤ (5 / 108) * (27182 / 10000) ^ 6 := by norm_num
      _ ≤ (5 / 108) * Real.exp 6 := by gcongr
  -- Show `1057 / 100 ≤ (1 / 2) * x / (Real.log x) ^ 3` using monotonicity of `t / (log t)^3`.
  have hmono_h : Real.exp 10 / (Real.log (Real.exp 10)) ^ 3 ≤ x / (Real.log x) ^ 3 := by
    have hd : ∀ t : ℝ, Real.exp 10 ≤ t →
        HasDerivAt (fun y : ℝ ↦ y / (Real.log y) ^ 3)
          ((Real.log t - 3) / (Real.log t) ^ 4) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 10) ht
      have hlog_ge10 : 10 ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht
      have hlog_ne : Real.log t ≠ 0 := by linarith
      have hlog_d : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have hlog3_d : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 3)
          (3 * (Real.log t) ^ 2 * t⁻¹) t := by
        have h := hlog_d.pow 3
        rw [show (Real.log ^ 3 : ℝ → ℝ) = fun y ↦ Real.log y ^ 3 from
          funext fun y ↦ Pi.pow_apply ..] at h
        exact h.congr_deriv (by norm_num)
      refine ((hasDerivAt_id t).div hlog3_d (pow_ne_zero 3 hlog_ne)).congr_deriv ?_
      simp only [id_eq]
      field_simp [ht_pos.ne', hlog_ne]
    have hm : MonotoneOn (fun y : ℝ ↦ y / (Real.log y) ^ 3) (Ici (Real.exp 10)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (le_of_lt (by simpa [interior_Ici] using ht)))
          |>.differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht' : Real.exp 10 < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := lt_trans (Real.exp_pos 10) ht'
      have hlog_ge10 : 10 ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht'.le
      rw [(hd t ht'.le).deriv]
      exact div_nonneg (by linarith) (by positivity)
    exact hm (le_rfl : Real.exp 10 ∈ Ici (Real.exp 10)) hx hx
  have hhalf_ge : (1057 / 100 : ℝ) ≤ (1 / 2) * (x / (Real.log x) ^ 3) := by
    have hpow10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
    have he10_lo : (27182 / 10000 : ℝ) ^ 10 ≤ Real.exp 10 := by
      rw [hpow10]; exact pow_le_pow_left₀ (by norm_num) he_lo 10
    have h1 : (1057 / 100 : ℝ) ≤ (1 / 2) * (Real.exp 10 / (Real.log (Real.exp 10)) ^ 3) := by
      rw [Real.log_exp]
      calc (1057 / 100 : ℝ) ≤ (1 / 2) * ((27182 / 10000) ^ 10 / 10 ^ 3) := by norm_num
        _ ≤ (1 / 2) * (Real.exp 10 / 10 ^ 3) := by gcongr
    linarith
  have h1 := integral_inv_log_sq_exp6
  have hFx_eq : F x + (1 / 2) * (x / (Real.log x) ^ 3) =
      x / (Real.log x) ^ 2 + (9 / 2) * x / (Real.log x) ^ 3 := by
    simp only [F]; ring
  linarith

/-! ### 2. Large `n ≥ 2900` Case -/

private lemma primeCounting_nth_prime (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  have hp : (Nat.nth Nat.Prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
  simp only [hp, ↓reduceIte]
  have h := Nat.primeCounting'_nth_eq n
  rw [Nat.primeCounting'] at h
  omega

private lemma mul_log_le_nth_prime_large {n : ℕ} (hn : 2900 ≤ n) :
    (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
  set m : ℕ := n + 1
  have hm : 2900 ≤ m := by omega
  set x : ℝ := (m : ℝ) * Real.log (m : ℝ)
  have hm_ge : (2900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx_e10 : Real.exp 10 ≤ x := by
    have hlogm : (7624 / 1000 : ℝ) ≤ Real.log (m : ℝ) := by
      have h2048 : ((2 : ℝ) ^ 11) ≤ (m : ℝ) := by norm_num; linarith
      have h1 : Real.log ((2 : ℝ) ^ 11) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) h2048
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [Real.log_two_gt_d9]
    have he10 : Real.exp 10 ≤ (27183 / 10000 : ℝ) ^ 10 := by
      rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 10
    have hprod : (27183 / 10000 : ℝ) ^ 10 ≤ (2900 : ℝ) * (7624 / 1000) := by norm_num
    have hx_ge : (2900 : ℝ) * (7624 / 1000) ≤ x :=
      mul_le_mul hm_ge hlogm (by norm_num) (by linarith)
    linarith
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (this.trans (Real.exp_le_exp.mpr (by norm_num))).trans hx_e10
  have hx0 : 0 < x := by linarith
  have hpi_eq := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  have hint_bd : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      Real.log 4 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * (Real.log t) ^ 2))
        volume 2 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx2).mpr
        ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set Ioc_subset_Icc_self)
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.log 4 * (1 / (Real.log t) ^ 2))
        volume 2 x :=
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hx2]; exact continuousOn_inv_log_sq le_rfl)).const_mul (Real.log 4)
    refine intervalIntegral.integral_mono_on hx2 hi1 hi2 fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hth := Chebyshev.theta_le_log4_mul_x ht_pos.le
    calc Chebyshev.theta t / (t * (Real.log t) ^ 2)
        ≤ (Real.log 4 * t) / (t * (Real.log t) ^ 2) :=
          div_le_div_of_nonneg_right hth (by positivity)
      _ = Real.log 4 * (1 / (Real.log t) ^ 2) := by field_simp [ht_pos.ne']
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hint_bd2 : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      Real.log 4 * (x / (Real.log x) ^ 2 + (9 / 2) * x / (Real.log x) ^ 3) :=
    hint_bd.trans (mul_le_mul_of_nonneg_left (integral_inv_log_sq_le hx_e10) hlog4_pos)
  have hcheb := Complex.chebyshev_theta_upper_for_rosser hm
  have hpi_lt : (Nat.primeCounting ⌊x⌋₊ : ℝ) < (m : ℝ) := by linarith
  have hpi_nat : Nat.primeCounting ⌊x⌋₊ < m := by exact_mod_cast hpi_lt
  have hpi_le : Nat.primeCounting ⌊x⌋₊ ≤ n := by omega
  by_contra hlt
  push Not at hlt
  have hlt' : (Nat.nth Nat.Prime n : ℝ) ≤ x := by
    simp only [x, m]; push_cast; exact hlt.le
  have hp_le_floor : Nat.nth Nat.Prime n ≤ ⌊x⌋₊ := Nat.le_floor hlt'
  have hmono : Nat.primeCounting (Nat.nth Nat.Prime n) ≤ Nat.primeCounting ⌊x⌋₊ :=
    Nat.monotone_primeCounting hp_le_floor
  rw [primeCounting_nth_prime n] at hmono
  omega

/-! ### 3. Small `n < 2900` Case via Certified Trial-Division Sieve -/

private def checkDivList (k : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if k < p * p then true else if k % p == 0 then false else checkDivList k ps

private lemma checkDivList_eq_true_iff (k : ℕ) : ∀ ps : List ℕ, ps.Pairwise (· ≤ ·) →
    (checkDivList k ps = true ↔ ∀ p ∈ ps, p * p ≤ k → k % p ≠ 0)
  | [], _ => by simp [checkDivList]
  | p :: ps, hpair => by
      rw [List.pairwise_cons] at hpair
      rcases hpair with ⟨hp_le, hps⟩
      simp only [checkDivList]
      by_cases hlt : k < p * p
      · simp only [hlt, ↓reduceIte, true_iff]
        intro q hq hq2
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · have hpq := hp_le q hq'
          have : p * p ≤ q * q := Nat.mul_le_mul hpq hpq
          omega
      · simp only [hlt, ↓reduceIte]
        by_cases hmod : k % p = 0
        · simp only [hmod, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro hall
          exact hall p (List.mem_cons_self ..) (by omega) hmod
        · have hbeq : (k % p == 0) = false := beq_false_of_ne hmod
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, checkDivList_eq_true_iff k ps hps]
          constructor
          · intro hall q hq hq2
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hmod
            · exact hall q hq' hq2
          · intro hall q hq hq2
            exact hall q (List.mem_cons_of_mem p hq) hq2

private def tinyDivPrimes : List ℕ := [2, 3, 5, 7, 11]

private lemma tinyDivPrimes_sorted : tinyDivPrimes.Pairwise (· ≤ ·) := by decide

private lemma mem_tinyDivPrimes_iff {q : ℕ} (hq : q ≤ 12) :
    q ∈ tinyDivPrimes ↔ q.Prime := by
  interval_cases q <;> decide

private def isPrimeBelow162 (k : ℕ) : Bool :=
  decide (2 ≤ k) && checkDivList k tinyDivPrimes

private lemma isPrimeBelow162_iff {k : ℕ} (hk : k ≤ 162) :
    isPrimeBelow162 k = true ↔ k.Prime := by
  simp only [isPrimeBelow162, Bool.and_eq_true, decide_eq_true_eq,
    checkDivList_eq_true_iff k tinyDivPrimes tinyDivPrimes_sorted]
  constructor
  · rintro ⟨hk2, hnodiv⟩
    by_contra hnp
    have hq_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hq_sq' : k.minFac * k.minFac ≤ k := by simpa [sq] using hq_sq
    have hq_le12 : k.minFac ≤ 12 := by nlinarith
    have hq_mem : k.minFac ∈ tinyDivPrimes := (mem_tinyDivPrimes_iff hq_le12).mpr hq_prime
    have hdvd : k.minFac ∣ k := Nat.minFac_dvd k
    exact hnodiv k.minFac hq_mem hq_sq' (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun q hq hq2 hmod ↦ ?_⟩
    have hq_le12 : q ≤ 12 := by nlinarith
    have hq_prime : q.Prime := (mem_tinyDivPrimes_iff hq_le12).mp hq
    have hdvd : q ∣ k := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · exact hq_prime.ne_one h1
    · have : 2 ≤ q := hq_prime.two_le
      nlinarith

private def smallDivPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private lemma smallDivPrimes_sorted : smallDivPrimes.Pairwise (· ≤ ·) := by decide

private def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => f k && checkRange f n (k + 1)

private lemma checkRange_sound {f : ℕ → Bool} : ∀ n k : ℕ,
    checkRange f n k = true → ∀ q, k ≤ q → q < k + n → f q = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, k, h, q, h1, h2 => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hqk : q = k
      · rw [hqk]; exact h.1
      · exact checkRange_sound n (k + 1) h.2 q (by omega) (by omega)

private def smallDivCheck (q : ℕ) : Bool :=
  decide (q ∈ smallDivPrimes) == isPrimeBelow162 q

private lemma smallDivCheck_0 : checkRange smallDivCheck 41 0 = true := by decide

private lemma smallDivCheck_1 : checkRange smallDivCheck 41 41 = true := by decide

private lemma smallDivCheck_2 : checkRange smallDivCheck 41 82 = true := by decide

private lemma smallDivCheck_3 : checkRange smallDivCheck 40 123 = true := by decide

private lemma mem_smallDivPrimes_iff {q : ℕ} (hq : q ≤ 162) :
    q ∈ smallDivPrimes ↔ q.Prime := by
  have h : smallDivCheck q = true := by
    by_cases h0 : q < 41
    · exact checkRange_sound 41 0 smallDivCheck_0 q (Nat.zero_le q) h0
    · by_cases h1 : q < 82
      · exact checkRange_sound 41 41 smallDivCheck_1 q (by omega) h1
      · by_cases h2 : q < 123
        · exact checkRange_sound 41 82 smallDivCheck_2 q (by omega) h2
        · exact checkRange_sound 40 123 smallDivCheck_3 q (by omega) (by omega)
  have heq : decide (q ∈ smallDivPrimes) = isPrimeBelow162 q := by
    simpa only [smallDivCheck, beq_iff_eq] using h
  rw [← isPrimeBelow162_iff hq, ← heq, decide_eq_true_eq]

private def isPrimeBelow26400 (k : ℕ) : Bool :=
  decide (2 ≤ k) && checkDivList k smallDivPrimes

private lemma isPrimeBelow26400_iff {k : ℕ} (hk : k ≤ 26400) :
    isPrimeBelow26400 k = true ↔ k.Prime := by
  simp only [isPrimeBelow26400, Bool.and_eq_true, decide_eq_true_eq,
    checkDivList_eq_true_iff k smallDivPrimes smallDivPrimes_sorted]
  constructor
  · rintro ⟨hk2, hnodiv⟩
    by_contra hnp
    have hq_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hq_sq' : k.minFac * k.minFac ≤ k := by simpa [sq] using hq_sq
    have hq_le162 : k.minFac ≤ 162 := by nlinarith
    have hq_mem : k.minFac ∈ smallDivPrimes := (mem_smallDivPrimes_iff hq_le162).mpr hq_prime
    have hdvd : k.minFac ∣ k := Nat.minFac_dvd k
    exact hnodiv k.minFac hq_mem hq_sq' (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun q hq hq2 hmod ↦ ?_⟩
    have hq_le162 : q ≤ 162 := by nlinarith
    have hq_prime : q.Prime := (mem_smallDivPrimes_iff hq_le162).mp hq
    have hdvd : q ∣ k := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · exact hq_prime.ne_one h1
    · have : 2 ≤ q := hq_prime.two_le
      nlinarith

private def expFloor1000 : ℕ → ℕ
  | 0 => 1000
  | 1 => 2718
  | 2 => 7389
  | 3 => 20085
  | 4 => 54598
  | 5 => 148412
  | 6 => 403427
  | 7 => 1096627
  | 8 => 2980941
  | 9 => 8103034
  | _ => 0

private lemma expFloor1000_le (q : ℕ) : (expFloor1000 q : ℝ) / 1000 ≤ Real.exp (q : ℝ) := by
  have he : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (271828 / 100000 : ℝ) ^ q ≤ Real.exp (q : ℝ) := by
    rw [show (q : ℝ) = (q : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) he q
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      exact le_trans (by simp only [expFloor1000]; norm_num) hpow
  | _ + 10 =>
      simp only [expFloor1000, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le

private def checkRosserPrime (idx k : ℕ) : Bool :=
  let m := idx + 1
  decide (m * 1000 * m ≤ expFloor1000 (k / m) * (m + k % m))

private lemma checkRosserPrime_sound {idx k : ℕ} (h : checkRosserPrime idx k = true) :
    (idx + 1 : ℝ) * Real.log (idx + 1 : ℝ) ≤ (k : ℝ) := by
  simp only [checkRosserPrime, decide_eq_true_eq] at h
  set mN : ℕ := idx + 1
  set q : ℕ := k / mN
  set r : ℕ := k % mN
  set m : ℝ := (mN : ℝ)
  have hm_pos : 0 < m := by positivity
  have hR : m * 1000 * m ≤ (expFloor1000 q : ℝ) * (m + (r : ℝ)) := by
    simp only [m]; exact_mod_cast h
  have hdiv : m ≤ ((expFloor1000 q : ℝ) / 1000) * (1 + (r : ℝ) / m) := by
    have hid : ((expFloor1000 q : ℝ) / 1000) * (1 + (r : ℝ) / m) =
        ((expFloor1000 q : ℝ) * (m + (r : ℝ))) / (1000 * m) := by
      field_simp [hm_pos.ne']
    rw [hid, le_div_iff₀ (by positivity)]
    linarith
  have hk_eq : (k : ℝ) / m = (q : ℝ) + (r : ℝ) / m := by
    have hnat : k = mN * q + r := (Nat.div_add_mod k mN).symm
    have hreal : (k : ℝ) = m * (q : ℝ) + (r : ℝ) := by simp only [m]; exact_mod_cast hnat
    rw [hreal]; field_simp [hm_pos.ne']
  have hexp : ((expFloor1000 q : ℝ) / 1000) * (1 + (r : ℝ) / m) ≤ Real.exp ((k : ℝ) / m) := by
    rw [hk_eq, Real.exp_add]
    have h1 : (expFloor1000 q : ℝ) / 1000 ≤ Real.exp (q : ℝ) := expFloor1000_le q
    have h2 : 1 + (r : ℝ) / m ≤ Real.exp ((r : ℝ) / m) := by
      linarith [Real.add_one_le_exp ((r : ℝ) / m)]
    exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  have hlog : Real.log m ≤ (k : ℝ) / m :=
    (Real.log_le_iff_le_exp hm_pos).mpr (hdiv.trans hexp)
  have hres : m * Real.log m ≤ (k : ℝ) := (le_div_iff₀' hm_pos).mp hlog
  simpa only [m, mN, Nat.cast_add, Nat.cast_one] using hres

private def checkChunk : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, idx => some idx
  | rem + 1, k, idx =>
      if isPrimeBelow26400 k then
        if checkRosserPrime idx k then checkChunk rem (k + 1) (idx + 1)
        else none
      else checkChunk rem (k + 1) idx

private lemma checkChunk_sound : ∀ rem k idx endIdx : ℕ,
    k + rem ≤ 26401 → idx = Nat.primeCounting' k →
    checkChunk rem k idx = some endIdx →
    endIdx = Nat.primeCounting' (k + rem) ∧
      ∀ j, idx ≤ j → j < endIdx →
        (j + 1 : ℝ) * Real.log (j + 1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ)
  | 0, k, idx, endIdx, _, hidx, hchk => by
      simp only [checkChunk, Option.some.injEq] at hchk
      subst hchk
      exact ⟨hidx, fun j hj1 hj2 ↦ by omega⟩
  | rem + 1, k, idx, endIdx, hbound, hidx, hchk => by
      have hk_le : k ≤ 26400 := by omega
      simp only [checkChunk] at hchk
      by_cases hp : isPrimeBelow26400 k = true
      · have hkp : k.Prime := (isPrimeBelow26400_iff hk_le).mp hp
        simp only [hp, ↓reduceIte] at hchk
        by_cases hcr : checkRosserPrime idx k = true
        · simp only [hcr, ↓reduceIte] at hchk
          have hidx' : idx + 1 = Nat.primeCounting' (k + 1) := by
            rw [Nat.primeCounting', Nat.count_succ]
            simp only [hkp, ↓reduceIte]
            rw [Nat.primeCounting'] at hidx
            omega
          obtain ⟨hend, hall⟩ := checkChunk_sound rem (k + 1) (idx + 1) endIdx
            (by omega) hidx' hchk
          refine ⟨by rwa [show k + (rem + 1) = k + 1 + rem by omega], fun j hj1 hj2 ↦ ?_⟩
          by_cases hjeq : j = idx
          · rw [hjeq]
            have hnth : Nat.nth Nat.Prime idx = k := by
              rw [hidx, Nat.primeCounting']; exact Nat.nth_count hkp
            rw [hnth]
            exact checkRosserPrime_sound hcr
          · exact hall j (by omega) hj2
        · simp only [hcr] at hchk
          cases hchk
      · have hknp : ¬ k.Prime := fun h ↦ hp ((isPrimeBelow26400_iff hk_le).mpr h)
        simp only [hp] at hchk
        have hidx' : idx = Nat.primeCounting' (k + 1) := by
          rw [Nat.primeCounting', Nat.count_succ]
          simp only [hknp, ↓reduceIte]
          exact hidx
        obtain ⟨hend, hall⟩ := checkChunk_sound rem (k + 1) idx endIdx
          (by omega) hidx' hchk
        exact ⟨by rwa [show k + (rem + 1) = k + 1 + rem by omega], hall⟩

private def checkBlocks : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, idx => some idx
  | b + 1, step, k, idx =>
      match checkChunk step k idx with
      | none => none
      | some idx' => checkBlocks b step (k + step) idx'

private lemma checkBlocks_sound : ∀ b step k idx endIdx : ℕ,
    k + b * step ≤ 26401 → idx = Nat.primeCounting' k →
    checkBlocks b step k idx = some endIdx →
    endIdx = Nat.primeCounting' (k + b * step) ∧
      ∀ j, idx ≤ j → j < endIdx →
        (j + 1 : ℝ) * Real.log (j + 1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ)
  | 0, step, k, idx, endIdx, _, hidx, hchk => by
      simp only [checkBlocks, Option.some.injEq] at hchk
      subst hchk
      exact ⟨by simpa using hidx, fun j hj1 hj2 ↦ by omega⟩
  | b + 1, step, k, idx, endIdx, hbound, hidx, hchk => by
      simp only [checkBlocks] at hchk
      cases hmid : checkChunk step k idx with
      | none => rw [hmid] at hchk; cases hchk
      | some idx' =>
          rw [hmid] at hchk
          have hk1 : k + step ≤ 26401 := by
            have : step ≤ (b + 1) * step := Nat.le_mul_of_pos_left step (Nat.succ_pos b)
            omega
          obtain ⟨hidx', hall1⟩ := checkChunk_sound step k idx idx' hk1 hidx hmid
          have hk2 : k + step + b * step ≤ 26401 := by
            have : (b + 1) * step = step + b * step := by ring
            omega
          obtain ⟨hend, hall2⟩ := checkBlocks_sound b step (k + step) idx' endIdx hk2 hidx' hchk
          refine ⟨by rwa [show k + (b + 1) * step = k + step + b * step by ring],
            fun j hj1 hj2 ↦ ?_⟩
          by_cases hlt : j < idx'
          · exact hall1 j hj1 hlt
          · exact hall2 j (by omega) hj2

private lemma checkBlocks_step {k idx idx' endIdx : ℕ} (hb : k + 1200 ≤ 26401)
    (h1 : checkBlocks 30 40 k idx = some idx')
    (h2 : idx' = Nat.primeCounting' (k + 1200) →
      ∀ j, idx' ≤ j → j < endIdx →
        (j + 1 : ℝ) * Real.log (j + 1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ))
    (hidx : idx = Nat.primeCounting' k) :
    ∀ j, idx ≤ j → j < endIdx →
      (j + 1 : ℝ) * Real.log (j + 1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
  obtain ⟨hidx', hall⟩ := checkBlocks_sound 30 40 k idx idx' hb hidx h1
  intro j hj1 hj2
  by_cases hlt : j < idx'
  · exact hall j hj1 hlt
  · exact h2 hidx' j (by omega) hj2

private lemma blk0 : checkBlocks 30 40 0 0 = some 196 := by decide

private lemma blk1 : checkBlocks 30 40 1200 196 = some 357 := by decide

private lemma blk2 : checkBlocks 30 40 2400 357 = some 503 := by decide

private lemma blk3 : checkBlocks 30 40 3600 503 = some 646 := by decide

private lemma blk4 : checkBlocks 30 40 4800 646 = some 783 := by decide

private lemma blk5 : checkBlocks 30 40 6000 783 = some 919 := by decide

private lemma blk6 : checkBlocks 30 40 7200 919 = some 1051 := by decide

private lemma blk7 : checkBlocks 30 40 8400 1051 = some 1184 := by decide

private lemma blk8 : checkBlocks 30 40 9600 1184 = some 1315 := by decide

private lemma blk9 : checkBlocks 30 40 10800 1315 = some 1438 := by decide

private lemma blk10 : checkBlocks 30 40 12000 1438 = some 1570 := by decide

private lemma blk11 : checkBlocks 30 40 13200 1570 = some 1686 := by decide

private lemma blk12 : checkBlocks 30 40 14400 1686 = some 1818 := by decide

private lemma blk13 : checkBlocks 30 40 15600 1818 = some 1939 := by decide

private lemma blk14 : checkBlocks 30 40 16800 1939 = some 2064 := by decide

private lemma blk15 : checkBlocks 30 40 18000 2064 = some 2176 := by decide

private lemma blk16 : checkBlocks 30 40 19200 2176 = some 2305 := by decide

private lemma blk17 : checkBlocks 30 40 20400 2305 = some 2425 := by decide

private lemma blk18 : checkBlocks 30 40 21600 2425 = some 2547 := by decide

private lemma blk19 : checkBlocks 30 40 22800 2547 = some 2668 := by decide

private lemma blk20 : checkBlocks 30 40 24000 2668 = some 2781 := by decide

private lemma blk21 : checkBlocks 30 40 25200 2781 = some 2900 := by decide

private lemma mul_log_le_nth_prime_small {n : ℕ} (hn : n < 2900) :
    (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
  have h22 : (2900 : ℕ) = Nat.primeCounting' 26400 →
      ∀ j : ℕ, 2900 ≤ j → j < 2900 →
        (j + 1 : ℝ) * Real.log (j + 1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
    fun _ _ h1 h2 ↦ by omega
  have h21 := checkBlocks_step (by norm_num) blk21 h22
  have h20 := checkBlocks_step (by norm_num) blk20 h21
  have h19 := checkBlocks_step (by norm_num) blk19 h20
  have h18 := checkBlocks_step (by norm_num) blk18 h19
  have h17 := checkBlocks_step (by norm_num) blk17 h18
  have h16 := checkBlocks_step (by norm_num) blk16 h17
  have h15 := checkBlocks_step (by norm_num) blk15 h16
  have h14 := checkBlocks_step (by norm_num) blk14 h15
  have h13 := checkBlocks_step (by norm_num) blk13 h14
  have h12 := checkBlocks_step (by norm_num) blk12 h13
  have h11 := checkBlocks_step (by norm_num) blk11 h12
  have h10 := checkBlocks_step (by norm_num) blk10 h11
  have h9 := checkBlocks_step (by norm_num) blk9 h10
  have h8 := checkBlocks_step (by norm_num) blk8 h9
  have h7 := checkBlocks_step (by norm_num) blk7 h8
  have h6 := checkBlocks_step (by norm_num) blk6 h7
  have h5 := checkBlocks_step (by norm_num) blk5 h6
  have h4 := checkBlocks_step (by norm_num) blk4 h5
  have h3 := checkBlocks_step (by norm_num) blk3 h4
  have h2 := checkBlocks_step (by norm_num) blk2 h3
  have h1 := checkBlocks_step (by norm_num) blk1 h2
  have h0 := checkBlocks_step (by norm_num) blk0 h1
  exact h0 (by decide) n (Nat.zero_le n) hn

/-! ### 4. Main Theorem: Rosser's Explicit `n`-th Prime Lower Bound -/

public section

/-- **Rosser's Explicit `n`-th Prime Lower Bound** (Rosser 1939, Theorem 1):
for every natural number `n`, `(n + 1) * log (n + 1) ≤ p_n`. -/
theorem rosser_nth_prime_lower_bound (n : ℕ) :
    (n + 1 : ℝ) * Real.log (n + 1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
  by_cases hn : 2900 ≤ n
  · exact mul_log_le_nth_prime_large hn
  · exact mul_log_le_nth_prime_small (lt_of_not_ge hn)

end

end Nat
