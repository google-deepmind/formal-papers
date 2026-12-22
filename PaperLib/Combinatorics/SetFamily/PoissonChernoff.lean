module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Binomial Poisson–Chernoff Lower Tail and Hypergeometric / Prefix Binomial Bounds

This module develops finite combinatorial probability and analytic tail estimates:

1. **Moment-generating identity and Poisson–Chernoff lower tail
   (`PaperLib.Combinatorics.SetFamily.sum_prod_weight_mul_pow_count`,
   `PaperLib.Combinatorics.SetFamily.binomial_poisson_chernoff_lt`)**: elementary MGF identity on
   `Fin k → α` and multiplicative lower-tail bound for independent hits of a weighted subset
   `F : Finset α` with `0 < ε ≤ ∑ v ∈ F, w v`, `0 < θ < 1`, and `(t : ℝ) ≤ θ * k * ε`.
2. **Hypergeometric ratio and arbitrary-order Taylor product splitting
   (`PaperLib.Combinatorics.SetFamily.choose_sub_div_choose_eq_prod`,
   `PaperLib.Combinatorics.SetFamily.log_one_sub_le_neg_sum`,
   `PaperLib.Combinatorics.SetFamily.prod_ratio_le_exp_split`)**: exact product representation of
   `((m + k - t).choose m) / ((m + k).choose m)`, the `n`-th order Taylor upper bound for
   `Real.log (1 - x)` on `[0, 1)`, and its two-piece split at an arbitrary index `m₁ ≤ m`.
3. **Binomial prefix sum and Stirling-type bounds
   (`PaperLib.Combinatorics.SetFamily.sum_choose_Iic_le_ratio`,
   `PaperLib.Combinatorics.SetFamily.sum_choose_Iic_le_of_mul_le`,
   `PaperLib.Combinatorics.SetFamily.choose_le_exp_div_pow`,
   `PaperLib.Combinatorics.SetFamily.sum_choose_Iic_le_exp`)**: exact geometric prefix bound for
   `2 * d ≤ N`, ratio-parameterized prefix bound for `(r + 1) * d ≤ N`, and standalone
   Stirling-type upper bound on `N.choose d` for `2 ≤ d`.

Compatibility specializations in `namespace SetFamily` are retained at the end of the file for
existing downstream callers.

## Main declarations

- `PaperLib.Combinatorics.SetFamily.sum_prod_weight_mul_pow_count`
- `PaperLib.Combinatorics.SetFamily.binomial_poisson_chernoff_lt`
- `PaperLib.Combinatorics.SetFamily.choose_sub_div_choose_eq_prod`
- `PaperLib.Combinatorics.SetFamily.log_one_sub_le_neg_sum`
- `PaperLib.Combinatorics.SetFamily.prod_ratio_le_exp_split`
- `PaperLib.Combinatorics.SetFamily.sum_choose_Iic_le_ratio`
- `PaperLib.Combinatorics.SetFamily.sum_choose_Iic_le_of_mul_le`
- `PaperLib.Combinatorics.SetFamily.choose_le_exp_div_pow`
- `PaperLib.Combinatorics.SetFamily.sum_choose_Iic_le_exp`

## References

* Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang Zhou, *Piercing Independent Sets in Graphs without
  Large Induced Matching*, arXiv:2403.19737 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace PaperLib.Combinatorics.SetFamily

open Finset

section CombinatorialProbability

/-- Moment-generating-function identity on `Fin k → α`:
if `w : α → ℝ` satisfies `∑ v, w v = 1`, `F : Finset α`, and `p = ∑ v ∈ F, w v`, then
`∑ z : Fin k → α, (∏ j, w (z j)) * y ^ #{j | z j ∈ F} = (1 - p + p * y) ^ k`. -/
theorem sum_prod_weight_mul_pow_count {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (w : α → ℝ) (hw1 : ∑ v : α, w v = 1) (F : Finset α) (y : ℝ) :
    ∑ z : Fin k → α, (∏ j : Fin k, w (z j)) * y ^ #{j : Fin k | z j ∈ F} =
      (1 - (∑ v ∈ F, w v) + (∑ v ∈ F, w v) * y) ^ k := by
  have hterm : ∀ z : Fin k → α,
      (∏ j : Fin k, w (z j)) * y ^ #{j : Fin k | z j ∈ F} =
        ∏ j : Fin k, (if z j ∈ F then w (z j) * y else w (z j)) := by
    intro z
    have hpow : y ^ #{j : Fin k | z j ∈ F} = ∏ j : Fin k, (if z j ∈ F then y else 1) := by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
    rw [hpow, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun _ v ↦ if v ∈ F then w v * y else w v)]
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  have hsplit : ∑ v : α, (if v ∈ F then w v * y else w v) =
      ∑ v ∈ F, w v * y + ∑ v ∈ univ \ F, w v := by
    rw [← sum_sdiff (subset_univ F), add_comm]
    congr 1
    · refine sum_congr rfl fun v hv ↦ by simp [hv]
    · refine sum_congr rfl fun v hv ↦ ?_
      rw [mem_sdiff] at hv
      simp [hv.2]
  have hcomp : ∑ v ∈ univ \ F, w v = 1 - ∑ v ∈ F, w v := by
    have hs := sum_sdiff (subset_univ F) (f := w)
    rw [hw1] at hs
    linarith
  rw [hsplit, hcomp, ← sum_mul]
  ring

/-- **Binomial Poisson–Chernoff lower tail.** If `w : α → ℝ` is a probability weight on `α`,
`0 < ε ≤ ∑ v ∈ F, w v`, `0 < θ < 1`, and `(t : ℝ) ≤ θ * k * ε`, then
`∑ z : Fin k → α, (∏ j, w (z j)) * (if #{j | z j ∈ F} < t then 1 else 0) ≤
  Real.exp (-(k : ℝ) * ε * (θ * Real.log θ + 1 - θ))`. -/
theorem binomial_poisson_chernoff_lt {α : Type*} [Fintype α] [DecidableEq α]
    {k t : ℕ} {w : α → ℝ} (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∑ v : α, w v = 1)
    {F : Finset α} {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : ε ≤ ∑ v ∈ F, w v) (ht_le : (t : ℝ) ≤ θ * (k : ℝ) * ε) :
    ∑ z : Fin k → α, (∏ j : Fin k, w (z j)) * (if #{j : Fin k | z j ∈ F} < t then 1 else 0) ≤
      Real.exp (-(k : ℝ) * ε * (θ * Real.log θ + 1 - θ)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have h0 : ∑ z : Fin k → α,
        (∏ j : Fin k, w (z j)) * (if #{j : Fin k | z j ∈ F} < 0 then 1 else 0) = 0 := by
      simp
    rw [h0]
    exact (Real.exp_pos _).le
  have ht1 : 1 ≤ t := ht_pos
  set p : ℝ := ∑ v ∈ F, w v
  have hp_pos : 0 < p := lt_of_lt_of_le hε hp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    by_contra hk0
    have hkeq : k = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      · exfalso; exact hk0 (Nat.cast_pos.mpr hk)
    rw [hkeq] at ht_le
    have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    simp at ht_le
    linarith
  set a : ℝ := (t : ℝ) / (k : ℝ)
  have ha_pos : 0 < a := div_pos (by exact_mod_cast ht1) hk_pos
  have ha_le_θε : a ≤ θ * ε := (div_le_iff₀ hk_pos).mpr (by nlinarith [ht_le])
  have ha_lt_p : a < p := lt_of_le_of_lt ha_le_θε (by nlinarith)
  set y : ℝ := a / p
  have hy_pos : 0 < y := div_pos ha_pos hp_pos
  have hy_le_one : y ≤ 1 := (div_le_one hp_pos).mpr ha_lt_p.le
  have hmgf : ∑ z : Fin k → α, (∏ j : Fin k, w (z j)) *
        (if #{j : Fin k | z j ∈ F} < t then 1 else 0) ≤
      (p / a) ^ t * (1 - p + p * y) ^ k := by
    calc ∑ z : Fin k → α, (∏ j : Fin k, w (z j)) *
          (if #{j : Fin k | z j ∈ F} < t then 1 else 0)
        ≤ ∑ z : Fin k → α, (∏ j : Fin k, w (z j)) *
            (y ^ (#{j : Fin k | z j ∈ F}) * (p / a) ^ t) := by
          refine sum_le_sum fun z _ ↦ ?_
          have hwz : 0 ≤ ∏ j : Fin k, w (z j) := prod_nonneg fun j _ ↦ hw0 (z j)
          split_ifs with hlt
          · rw [mul_one]
            calc ∏ j : Fin k, w (z j) = (∏ j : Fin k, w (z j)) * 1 := (mul_one _).symm
              _ ≤ (∏ j : Fin k, w (z j)) * (y ^ (#{j : Fin k | z j ∈ F}) * (p / a) ^ t) := by
                refine mul_le_mul_of_nonneg_left ?_ hwz
                have hinv : (p / a) ^ t = (y⁻¹) ^ t := by simp [y, inv_div]
                rw [hinv, inv_pow, ← one_div, mul_one_div, one_le_div (pow_pos hy_pos t)]
                exact pow_le_pow_of_le_one hy_pos.le hy_le_one (by omega)
          · rw [mul_zero]
            exact mul_nonneg hwz (mul_nonneg (pow_nonneg hy_pos.le _)
              (pow_nonneg (div_pos hp_pos ha_pos).le _))
      _ = (p / a) ^ t * ∑ z : Fin k → α, (∏ j : Fin k, w (z j)) * y ^ #{j : Fin k | z j ∈ F} := by
          rw [mul_sum]
          refine sum_congr rfl fun z _ ↦ by ring
      _ = (p / a) ^ t * (1 - p + p * y) ^ k := by
          rw [sum_prod_weight_mul_pow_count k w hw1 F y]
  have h1 : (p / a) ^ t * (1 - p + p * y) ^ k ≤
      Real.exp (-(k : ℝ) * (a * Real.log (a / p) + p - a)) := by
    have hpy : 1 - p + p * y ≤ Real.exp (a - p) := by
      have h1e := Real.add_one_le_exp (a - p)
      have heq : 1 - p + p * y = (a - p) + 1 := by
        have : p * y = a := mul_div_cancel₀ a hp_pos.ne'
        linarith
      rwa [heq]
    have hpow : (1 - p + p * y) ^ k ≤ Real.exp ((k : ℝ) * (a - p)) := by
      have hnonneg : 0 ≤ 1 - p + p * y := by
        have : p * y = a := mul_div_cancel₀ a hp_pos.ne'
        have hp1 : p ≤ 1 := by
          rw [← hw1]
          exact sum_le_univ_sum_of_nonneg hw0
        linarith
      calc (1 - p + p * y) ^ k ≤ (Real.exp (a - p)) ^ k := pow_le_pow_left₀ hnonneg hpy k
        _ = Real.exp ((k : ℝ) * (a - p)) := by rw [← Real.exp_natCast_mul]
    have hpa : (p / a) ^ t = Real.exp ((t : ℝ) * Real.log (p / a)) := by
      rw [← Real.exp_log (div_pos hp_pos ha_pos), ← Real.exp_natCast_mul]
      simp
    calc (p / a) ^ t * (1 - p + p * y) ^ k
        ≤ Real.exp ((t : ℝ) * Real.log (p / a)) * Real.exp ((k : ℝ) * (a - p)) :=
          mul_le_mul hpa.le hpow (pow_nonneg (by
            have : p * y = a := mul_div_cancel₀ a hp_pos.ne'
            have hp1 : p ≤ 1 := by rw [← hw1]; exact sum_le_univ_sum_of_nonneg hw0
            linarith) k) (Real.exp_pos _).le
      _ = Real.exp ((t : ℝ) * Real.log (p / a) + (k : ℝ) * (a - p)) := (Real.exp_add _ _).symm
      _ = Real.exp (-(k : ℝ) * (a * Real.log (a / p) + p - a)) := by
          congr 1
          have ht_eq : (t : ℝ) = (k : ℝ) * a := (mul_div_cancel₀ (t : ℝ) hk_pos.ne').symm
          have hlog_inv : Real.log (p / a) = -Real.log (a / p) := by
            rw [Real.log_div hp_pos.ne' ha_pos.ne', Real.log_div ha_pos.ne' hp_pos.ne']
            ring
          rw [ht_eq, hlog_inv]
          ring
  have hkl : ε * (θ * Real.log θ + 1 - θ) ≤ a * Real.log (a / p) + p - a := by
    have hstep1 : a * Real.log (a / ε) + ε - a ≤ a * Real.log (a / p) + p - a := by
      have hlog : Real.log (p / ε) ≤ p / ε - 1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hε)
      have ha_mul : a * Real.log (p / ε) ≤ a * (p / ε - 1) :=
        mul_le_mul_of_nonneg_left hlog ha_pos.le
      have hmul2 : a * (p / ε - 1) ≤ p - ε := by
        have ha_le_ε : a ≤ ε := ha_le_θε.trans (by nlinarith)
        have hpe_nonneg : 0 ≤ p / ε - 1 := sub_nonneg.mpr ((one_le_div hε).mpr hp)
        calc a * (p / ε - 1) ≤ ε * (p / ε - 1) := mul_le_mul_of_nonneg_right ha_le_ε hpe_nonneg
          _ = p - ε := by field_simp
      have hlog_eq : Real.log (a / ε) - Real.log (a / p) = Real.log (p / ε) := by
        rw [Real.log_div ha_pos.ne' hε.ne', Real.log_div ha_pos.ne' hp_pos.ne',
          Real.log_div hp_pos.ne' hε.ne']
        ring
      have hmul_eq : a * Real.log (a / ε) - a * Real.log (a / p) = a * Real.log (p / ε) := by
        rw [← mul_sub, hlog_eq]
      linarith [ha_mul, hmul2, hmul_eq]
    have hstep2 : ε * (θ * Real.log θ + 1 - θ) ≤ a * Real.log (a / ε) + ε - a := by
      have hlog1 : Real.log ((θ * ε) / a) ≤ (θ * ε) / a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (mul_pos hθ0 hε) ha_pos)
      have hlog2 : 1 - (θ * ε) / a ≤ Real.log (a / (θ * ε)) := by
        have : Real.log (a / (θ * ε)) = -Real.log ((θ * ε) / a) := by
          rw [Real.log_div ha_pos.ne' (mul_pos hθ0 hε).ne',
            Real.log_div (mul_pos hθ0 hε).ne' ha_pos.ne']
          ring
        linarith
      have h2 : a - θ * ε ≤ a * Real.log (a / (θ * ε)) := by
        calc a - θ * ε = a * (1 - (θ * ε) / a) := by field_simp
          _ ≤ a * Real.log (a / (θ * ε)) := mul_le_mul_of_nonneg_left hlog2 ha_pos.le
      have h3 : a * Real.log (a / (θ * ε)) = a * Real.log (a / ε) - a * Real.log θ := by
        rw [Real.log_div ha_pos.ne' (mul_pos hθ0 hε).ne', Real.log_div ha_pos.ne' hε.ne',
          Real.log_mul hθ0.ne' hε.ne']
        ring
      have hlogθ : Real.log θ ≤ 0 := (Real.log_nonpos_iff hθ0.le).mpr hθ1.le
      have h4 : (θ * ε) * Real.log θ ≤ a * Real.log θ :=
        mul_le_mul_of_nonpos_right ha_le_θε hlogθ
      linarith [h2, h3, h4]
    exact hstep2.trans hstep1
  refine (hmgf.trans h1).trans (Real.exp_le_exp.mpr ?_)
  have : -(k : ℝ) * (a * Real.log (a / p) + p - a) ≤ -(k : ℝ) * (ε * (θ * Real.log θ + 1 - θ)) :=
    mul_le_mul_of_nonpos_left hkl (by linarith)
  linarith

/-- Hypergeometric miss probability ratio identity:
for `t ≤ k`, `((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ) =
  ∏ i ∈ Icc 1 m, ((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ)`. -/
theorem choose_sub_div_choose_eq_prod (m k t : ℕ) (ht : t ≤ k) :
    ((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ) =
      ∏ i ∈ Icc 1 m, ((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ) := by
  have hdesc : ∀ a : ℕ, (m + a).descFactorial m = ∏ i ∈ Icc 1 m, (a + i) := by
    intro a
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + a = (m + a) + 1 by omega]
      rw [Nat.succ_descFactorial_succ, ih]
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, prod_insert (by simp)]
      ring_nf
  have hnum : ((m + k - t).choose m : ℝ) * (m ! : ℝ) =
      ∏ i ∈ Icc 1 m, ((k - t + i : ℕ) : ℝ) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose (m + k - t) m
    have heq : m + k - t = m + (k - t) := by omega
    rw [heq, hdesc (k - t)] at hnat
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simp only [Nat.cast_prod, Nat.cast_mul] at hcast
    rw [← heq] at hcast
    linarith
  have hden : ((m + k).choose m : ℝ) * (m ! : ℝ) = ∏ i ∈ Icc 1 m, ((k + i : ℕ) : ℝ) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose (m + k) m
    rw [hdesc k] at hnat
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simp only [Nat.cast_prod, Nat.cast_mul] at hcast
    linarith
  have hden_pos : (0 : ℝ) < ((m + k).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + k)
  have hprod_ne : (∏ i ∈ Icc 1 m, ((k + i : ℕ) : ℝ)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro i hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    positivity
  rw [prod_div_distrib, div_eq_div_iff hden_pos.ne' hprod_ne]
  calc ((m + k - t).choose m : ℝ) * ∏ i ∈ Icc 1 m, ((k + i : ℕ) : ℝ)
      = ((m + k - t).choose m : ℝ) * (((m + k).choose m : ℝ) * (m ! : ℝ)) := by rw [← hden]
    _ = (∏ i ∈ Icc 1 m, ((k - t + i : ℕ) : ℝ)) * ((m + k).choose m : ℝ) := by
        rw [← hnum]; ring

/-- Arbitrary-order Taylor upper bound for `Real.log (1 - x)` on `[0, 1)`:
for every `n : ℕ` and `x ∈ [0, 1)`, `Real.log (1 - x) ≤ -(∑ j ∈ Icc 1 n, x ^ j / (j : ℝ))`. -/
theorem log_one_sub_le_neg_sum (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -(∑ j ∈ Icc 1 n, x ^ j / (j : ℝ)) := by
  let P : ℝ → ℝ := fun y ↦ ∑ j ∈ Icc 1 n, y ^ j / (j : ℝ)
  let P' : ℝ → ℝ := fun y ↦ ∑ j ∈ range n, y ^ j
  have hderivP : ∀ (m : ℕ) (y : ℝ),
      HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Icc 1 m, t ^ j / (j : ℝ)) (∑ j ∈ range m, y ^ j) y := by
    intro m y
    induction m with
    | zero =>
      have h1 : (fun t : ℝ ↦ ∑ j ∈ Icc (1 : ℕ) 0, t ^ j / (j : ℝ)) = fun _ ↦ 0 := by
        ext t
        simp
      rw [h1, range_zero, sum_empty]
      exact hasDerivAt_const y 0
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      have hnotmem : m + 1 ∉ Icc 1 m := by simp
      have hfun : (fun t : ℝ ↦ ∑ j ∈ Icc 1 (m + 1), t ^ j / (j : ℝ)) =
          fun t : ℝ ↦ (∑ j ∈ Icc 1 m, t ^ j / (j : ℝ)) + t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
        ext t
        rw [hIcc, sum_insert hnotmem, add_comm]
      rw [hfun, sum_range_succ]
      have hterm : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (y ^ m) y := by
        have hd := (hasDerivAt_pow (m + 1) y).div_const ((m + 1 : ℕ) : ℝ)
        have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hval : ((m + 1 : ℕ) : ℝ) * y ^ (m + 1 - 1) / ((m + 1 : ℕ) : ℝ) = y ^ m := by
          rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hm0]
        rwa [hval] at hd
      exact ih.fun_add hterm
  have hgeom : ∀ (m : ℕ) (y : ℝ), (∑ j ∈ range m, y ^ j) * (1 - y) = 1 - y ^ m := by
    intro m y
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  let F : ℝ → ℝ := fun y ↦ P y + Real.log (1 - y)
  let F' : ℝ → ℝ := fun y ↦ P' y + (-1) / (1 - y)
  have hanti : AntitoneOn F (Set.Ico 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Ico 0 1) ?_ ?_ ?_
    · refine (continuous_iff_continuousAt.mpr fun y ↦ (hderivP n y).continuousAt).continuousOn
        |>.add ?_
      refine ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun y hy ↦ ?_
      linarith [hy.2]
    · intro y hy
      rw [interior_Ico] at hy
      have hy1 : 1 - y ≠ 0 := by linarith [hy.2]
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - y)) y :=
        ((hasDerivAt_id y).const_sub 1).log hy1
      exact ((hderivP n y).fun_add hd2).hasDerivWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have hy_pos : 0 < 1 - y := by linarith [hy.2]
      have heq : F' y = -y ^ n / (1 - y) := by
        have hg := hgeom n y
        dsimp [F', P']
        rw [eq_div_iff hy_pos.ne', add_mul, hg, div_mul_cancel₀ _ hy_pos.ne']
        ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hy.1.le n)) hy_pos.le
  have hle := hanti ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  have hP0 : P 0 = 0 := by
    dsimp [P]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by
      rw [mem_Icc] at hj
      omega
    rw [zero_pow hj0, zero_div]
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [hP0]
    simp
  rw [hF0] at hle
  dsimp [F, P] at hle
  linarith

/-- Two-piece product-splitting upper bound via `log_one_sub_le_neg_sum` at an arbitrary
split index `m₁ ≤ m`, first-block upper bound `b₁ ≥ m₁`, and Taylor order `n : ℕ`. -/
theorem prod_ratio_le_exp_split {m m₁ k t n : ℕ} (hm₁ : m₁ ≤ m) (ht : t ≤ k) {b₁ : ℝ}
    (hb₁ : (m₁ : ℝ) ≤ b₁) (hx1 : (t : ℝ) < (k : ℝ) + b₁) :
    let x₁ := (t : ℝ) / ((k : ℝ) + b₁)
    let x₂ := (t : ℝ) / ((k : ℝ) + (m : ℝ))
    let pn := fun x : ℝ ↦ ∑ j ∈ Icc 1 n, x ^ j / (j : ℝ)
    ∏ i ∈ Icc 1 m, ((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ) ≤
      Real.exp (-(((m₁ : ℝ) * pn x₁) + ((m - m₁ : ℕ) : ℝ) * pn x₂)) := by
  intro x₁ x₂ pn
  have hterm_pos : ∀ i ∈ Icc 1 m, (0 : ℝ) < ((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    positivity
  have hprod_pos : 0 < ∏ i ∈ Icc 1 m, ((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ) :=
    prod_pos hterm_pos
  rw [← Real.exp_log hprod_pos, Real.exp_le_exp,
    Real.log_prod fun i hi ↦ (hterm_pos i hi).ne']
  have hterm_eq : ∀ i ∈ Icc 1 m,
      ((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ) = 1 - (t : ℝ) / ((k : ℝ) + (i : ℝ)) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hki : (0 : ℝ) < (k : ℝ) + (i : ℝ) := by positivity
    have hnum : ((k - t + i : ℕ) : ℝ) = (k : ℝ) + (i : ℝ) - (t : ℝ) := by
      have hkt : t ≤ k + i := by omega
      have h1 : k - t + i = k + i - t := by omega
      rw [h1, Nat.cast_sub hkt, Nat.cast_add]
    rw [hnum, Nat.cast_add]
    field_simp
  have hden1_pos : (0 : ℝ) < (k : ℝ) + b₁ := lt_of_le_of_lt (Nat.cast_nonneg t) hx1
  have hx1_nonneg : 0 ≤ x₁ := div_nonneg (Nat.cast_nonneg _) hden1_pos.le
  have hx1_lt1 : x₁ < 1 := (div_lt_one hden1_pos).mpr hx1
  have hsplit : Icc 1 m = Icc 1 m₁ ∪ Icc (m₁ + 1) m := by
    ext i
    simp only [mem_Icc, mem_union]
    omega
  have hdisj : Disjoint (Icc 1 m₁) (Icc (m₁ + 1) m) := by
    rw [disjoint_left]
    intro i hi1 hi2
    rw [mem_Icc] at hi1 hi2
    omega
  rw [hsplit, sum_union hdisj]
  have hs1 : ∑ i ∈ Icc 1 m₁, Real.log (((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ)) ≤
      -((m₁ : ℝ) * pn x₁) := by
    calc ∑ i ∈ Icc 1 m₁, Real.log (((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ))
        ≤ ∑ _i ∈ Icc 1 m₁, -(pn x₁) := by
          refine sum_le_sum fun i hi ↦ ?_
          have him : i ∈ Icc 1 m := by
            rw [mem_Icc] at hi ⊢
            exact ⟨hi.1, hi.2.trans hm₁⟩
          rw [hterm_eq i him]
          have hi_le : (i : ℝ) ≤ b₁ :=
            le_trans (by exact_mod_cast (mem_Icc.mp hi).2) hb₁
          have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
          have hki : (0 : ℝ) < (k : ℝ) + (i : ℝ) := by positivity
          have hx_le : x₁ ≤ (t : ℝ) / ((k : ℝ) + (i : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hki (by linarith)
          have hlog_mono : Real.log (1 - (t : ℝ) / ((k : ℝ) + (i : ℝ))) ≤ Real.log (1 - x₁) := by
            refine Real.log_le_log ?_ (by linarith)
            have htk : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
            have : (t : ℝ) / ((k : ℝ) + (i : ℝ)) < 1 := (div_lt_one hki).mpr (by linarith)
            linarith
          exact hlog_mono.trans (log_one_sub_le_neg_sum n hx1_nonneg hx1_lt1)
      _ = -((m₁ : ℝ) * pn x₁) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_neg]
  have hs2 : ∑ i ∈ Icc (m₁ + 1) m, Real.log (((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ)) ≤
      -(((m - m₁ : ℕ) : ℝ) * pn x₂) := by
    rcases eq_or_lt_of_le hm₁ with rfl | hm₁_lt
    · have hempty : Icc (m₁ + 1) m₁ = ∅ := by
        rw [Icc_eq_empty]
        omega
      rw [hempty, sum_empty, Nat.sub_self, Nat.cast_zero, zero_mul, neg_zero]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hden2_pos : (0 : ℝ) < (k : ℝ) + (m : ℝ) := by positivity
      have htk : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
      have hx2_nonneg : 0 ≤ x₂ := div_nonneg (Nat.cast_nonneg _) hden2_pos.le
      have hx2_lt1 : x₂ < 1 := (div_lt_one hden2_pos).mpr (by linarith)
      calc ∑ i ∈ Icc (m₁ + 1) m, Real.log (((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ))
          ≤ ∑ _i ∈ Icc (m₁ + 1) m, -(pn x₂) := by
            refine sum_le_sum fun i hi ↦ ?_
            have him : i ∈ Icc 1 m := by
              rw [mem_Icc] at hi ⊢
              exact ⟨by omega, hi.2⟩
            rw [hterm_eq i him]
            have hi_le : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hi).2
            have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (mem_Icc.mp him).1
            have hki : (0 : ℝ) < (k : ℝ) + (i : ℝ) := by positivity
            have hx_le : x₂ ≤ (t : ℝ) / ((k : ℝ) + (i : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hki (by linarith)
            have hlog_mono :
                Real.log (1 - (t : ℝ) / ((k : ℝ) + (i : ℝ))) ≤ Real.log (1 - x₂) := by
              refine Real.log_le_log ?_ (by linarith)
              have : (t : ℝ) / ((k : ℝ) + (i : ℝ)) < 1 := (div_lt_one hki).mpr (by linarith)
              linarith
            exact hlog_mono.trans (log_one_sub_le_neg_sum n hx2_nonneg hx2_lt1)
        _ = -(((m - m₁ : ℕ) : ℝ) * pn x₂) := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul,
              show m + 1 - (m₁ + 1) = m - m₁ by omega, mul_neg]
  linarith

/-- Geometric-ratio bound for a binomial prefix sum:
for `2 * d ≤ N`,
`∑ i ∈ Iic d, N.choose i ≤ ((N - d + 1) / (N - 2 * d + 1)) * N.choose d`. -/
theorem sum_choose_Iic_le_ratio {d N : ℕ} (hN : 2 * d ≤ N) :
    (∑ i ∈ Iic d, (N.choose i : ℝ)) ≤
      (((N - d + 1 : ℕ) : ℝ) / ((N - 2 * d + 1 : ℕ) : ℝ)) * (N.choose d : ℝ) := by
  let q : ℝ := (d : ℝ) / ((N - d + 1 : ℕ) : ℝ)
  have hNd1_pos : (0 : ℝ) < ((N - d + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N - d + 1)
  have hN2d1_pos : (0 : ℝ) < ((N - 2 * d + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N - 2 * d + 1)
  have hq_nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hNd1_pos.le
  have h1subq : 1 - q = ((N - 2 * d + 1 : ℕ) : ℝ) / ((N - d + 1 : ℕ) : ℝ) := by
    dsimp [q]
    rw [one_sub_div hNd1_pos.ne']
    congr 1
    have hnat : N - d + 1 = (N - 2 * d + 1) + d := by omega
    have hcast : ((N - d + 1 : ℕ) : ℝ) = ((N - 2 * d + 1 : ℕ) : ℝ) + (d : ℝ) := by
      exact_mod_cast hnat
    linarith
  have h1subq_pos : 0 < 1 - q := by
    rw [h1subq]
    exact div_pos hN2d1_pos hNd1_pos
  have hterm : ∀ j : ℕ, j ≤ d → (N.choose (d - j) : ℝ) ≤ q ^ j * (N.choose d : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ d := by omega
      have hsub := ih hj'
      let i := d - (j + 1)
      have hi_lt : i + 1 = d - j := by omega
      have hnat_step : N.choose i * (N - d + 1) ≤ N.choose (i + 1) * d := by
        have h := Nat.choose_succ_right_eq N i
        have h1 : N - d + 1 ≤ N - i := by omega
        have h2 : i + 1 ≤ d := by omega
        calc N.choose i * (N - d + 1)
            ≤ N.choose i * (N - i) := Nat.mul_le_mul_left _ h1
          _ = N.choose (i + 1) * (i + 1) := h.symm
          _ ≤ N.choose (i + 1) * d := Nat.mul_le_mul_left _ h2
      have hstep : (N.choose i : ℝ) ≤ q * (N.choose (i + 1) : ℝ) := by
        have hcast : (N.choose i : ℝ) * ((N - d + 1 : ℕ) : ℝ) ≤
            (N.choose (i + 1) : ℝ) * (d : ℝ) := by
          exact_mod_cast hnat_step
        dsimp [q]
        rw [div_mul_eq_mul_div, le_div_iff₀ hNd1_pos, mul_comm (d : ℝ)]
        exact hcast
      calc (N.choose (d - (j + 1)) : ℝ) = (N.choose i : ℝ) := rfl
        _ ≤ q * (N.choose (i + 1) : ℝ) := hstep
        _ = q * (N.choose (d - j) : ℝ) := by rw [hi_lt]
        _ ≤ q * (q ^ j * (N.choose d : ℝ)) := mul_le_mul_of_nonneg_left hsub hq_nonneg
        _ = q ^ (j + 1) * (N.choose d : ℝ) := by rw [pow_succ']; ring
  have hgeom : ∀ n : ℕ, ∑ j ∈ range n, q ^ j ≤ 1 / (1 - q) := by
    intro n
    have hpow : (∑ j ∈ range n, q ^ j) * (1 - q) = 1 - q ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, add_mul, ih, pow_succ]
        ring
    have hnn : 0 ≤ q ^ n := pow_nonneg hq_nonneg n
    rw [le_div_iff₀ h1subq_pos, hpow]
    linarith
  have hbij : ∑ i ∈ Iic d, (N.choose i : ℝ) =
      ∑ j ∈ range (d + 1), (N.choose (d - j) : ℝ) := by
    refine sum_nbij' (fun i ↦ d - i) (fun j ↦ d - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Iic] at hi; rw [mem_range]; omega
    · intro j hj; rw [mem_range] at hj; rw [mem_Iic]; omega
    · intro i hi; rw [mem_Iic] at hi; omega
    · intro j hj; rw [mem_range] at hj; omega
    · intro i hi; rw [mem_Iic] at hi; rw [show d - (d - i) = i by omega]
  rw [hbij]
  calc ∑ j ∈ range (d + 1), (N.choose (d - j) : ℝ)
      ≤ ∑ j ∈ range (d + 1), q ^ j * (N.choose d : ℝ) :=
        sum_le_sum fun j hj ↦ hterm j (by rw [mem_range] at hj; omega)
    _ = (∑ j ∈ range (d + 1), q ^ j) * (N.choose d : ℝ) := (sum_mul _ _ _).symm
    _ ≤ (1 / (1 - q)) * (N.choose d : ℝ) :=
        mul_le_mul_of_nonneg_right (hgeom (d + 1)) (Nat.cast_nonneg _)
    _ = (((N - d + 1 : ℕ) : ℝ) / ((N - 2 * d + 1 : ℕ) : ℝ)) * (N.choose d : ℝ) := by
        rw [h1subq, one_div_div]

/-- Ratio-parameterized geometric prefix bound:
for any `r > 1` with `(r + 1) * d ≤ N`,
`∑ i ∈ Iic d, N.choose i ≤ (r / (r - 1)) * N.choose d`. -/
theorem sum_choose_Iic_le_of_mul_le {d N : ℕ} {r : ℝ} (hr : 1 < r)
    (hN : (r + 1) * (d : ℝ) ≤ (N : ℝ)) :
    (∑ i ∈ Iic d, (N.choose i : ℝ)) ≤ (r / (r - 1)) * (N.choose d : ℝ) := by
  have h2d : 2 * d ≤ N := by
    have h2d_r : ((2 * d : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      push_cast
      nlinarith
    exact_mod_cast h2d_r
  have hratio : (((N - d + 1 : ℕ) : ℝ) / ((N - 2 * d + 1 : ℕ) : ℝ)) ≤ r / (r - 1) := by
    have hden1 : (0 : ℝ) < ((N - 2 * d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N - 2 * d + 1)
    have hden2 : (0 : ℝ) < r - 1 := by linarith
    rw [div_le_div_iff₀ hden1 hden2]
    have h1 : ((N - d + 1 : ℕ) : ℝ) = (N : ℝ) - (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : ((N - 2 * d + 1 : ℕ) : ℝ) = (N : ℝ) - 2 * (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub h2d, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [h1, h2]
    nlinarith
  exact (sum_choose_Iic_le_ratio h2d).trans
    (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))

/-- Standalone Stirling-type upper bound on a single binomial coefficient:
for `2 ≤ d`, `N.choose d ≤ (2 / Real.exp 2) * (Real.exp 1 * N / d) ^ d`. -/
theorem choose_le_exp_div_pow {d N : ℕ} (hd : 2 ≤ d) :
    (N.choose d : ℝ) ≤ (2 / Real.exp 2) * (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by
  have hfac_bound : ∀ k : ℕ, 2 ≤ k →
      (Real.exp 2 / 2 : ℝ) * (k : ℝ) ^ k ≤ (k ! : ℝ) * Real.exp 1 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hk1 : k = 1 := by omega
        subst hk1
        simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.factorial_two]
        rw [show Real.exp 2 = Real.exp 1 ^ 2 from by rw [← Real.exp_natCast_mul]; norm_num]
        ring_nf
        rfl
      · have hk2 : 2 ≤ k := by omega
        have ih' := ih hk2
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hstep : ((k + 1 : ℕ) : ℝ) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k := by
          have h1e : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
            have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 := by
              rw [Nat.cast_succ]
              field_simp
              ring
            rw [heq]
            exact Real.add_one_le_exp _
          have hpow := pow_le_pow_left₀ (by positivity) h1e k
          rw [div_pow, ← Real.exp_natCast_mul, mul_one_div_cancel hk_pos.ne'] at hpow
          rw [div_le_iff₀ (pow_pos hk_pos k)] at hpow
          exact hpow
        have hfac : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac, pow_succ', pow_succ']
        calc (Real.exp 2 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k)
            ≤ (Real.exp 2 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * (Real.exp 1 * (k : ℝ) ^ k)) := by
              gcongr
          _ = ((k + 1 : ℕ) : ℝ) * Real.exp 1 * ((Real.exp 2 / 2 : ℝ) * (k : ℝ) ^ k) := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * Real.exp 1 * ((k ! : ℝ) * Real.exp 1 ^ k) := by gcongr
          _ = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) * (Real.exp 1 * Real.exp 1 ^ k) := by ring
  have hdesc : (N.choose d : ℝ) * (d ! : ℝ) ≤ (N : ℝ) ^ d := by
    have hnat : N.choose d * d ! ≤ N ^ d := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N d
    exact_mod_cast hnat
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlow := hfac_bound d hd
  have hmul : (N.choose d : ℝ) * ((Real.exp 2 / 2 : ℝ) * (d : ℝ) ^ d) ≤
      (N : ℝ) ^ d * Real.exp 1 ^ d := by
    calc (N.choose d : ℝ) * ((Real.exp 2 / 2 : ℝ) * (d : ℝ) ^ d)
        ≤ (N.choose d : ℝ) * ((d ! : ℝ) * Real.exp 1 ^ d) :=
          mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
      _ = (N.choose d : ℝ) * (d ! : ℝ) * Real.exp 1 ^ d := by ring
      _ ≤ (N : ℝ) ^ d * Real.exp 1 ^ d := by gcongr
  have hre : (N.choose d : ℝ) * (d : ℝ) ^ d ≤
      (2 / Real.exp 2) * (Real.exp 1 ^ d * (N : ℝ) ^ d) := by
    calc (N.choose d : ℝ) * (d : ℝ) ^ d
        = (2 / Real.exp 2) * ((N.choose d : ℝ) * ((Real.exp 2 / 2 : ℝ) * (d : ℝ) ^ d)) := by
          field_simp
      _ ≤ (2 / Real.exp 2) * ((N : ℝ) ^ d * Real.exp 1 ^ d) := by gcongr
      _ = (2 / Real.exp 2) * (Real.exp 1 ^ d * (N : ℝ) ^ d) := by ring
  rw [div_pow, mul_pow, mul_div_assoc', le_div_iff₀ (pow_pos hd_pos d)]
  exact hre

/-- Combined geometric-ratio and Stirling-type binomial prefix sum bound:
for `2 ≤ d` and `2 * d ≤ N`,
`∑ i ∈ Iic d, N.choose i ≤
  ((N - d + 1) / (N - 2 * d + 1)) * (2 / Real.exp 2) * (Real.exp 1 * N / d) ^ d`. -/
theorem sum_choose_Iic_le_exp {d N : ℕ} (hd : 2 ≤ d) (hN : 2 * d ≤ N) :
    (∑ i ∈ Iic d, (N.choose i : ℝ)) ≤
      (((N - d + 1 : ℕ) : ℝ) / ((N - 2 * d + 1 : ℕ) : ℝ)) * (2 / Real.exp 2) *
        (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by
  have h1 := sum_choose_Iic_le_ratio hN
  have h2 := choose_le_exp_div_pow (N := N) hd
  calc ∑ i ∈ Iic d, (N.choose i : ℝ)
      ≤ (((N - d + 1 : ℕ) : ℝ) / ((N - 2 * d + 1 : ℕ) : ℝ)) * (N.choose d : ℝ) := h1
    _ ≤ (((N - d + 1 : ℕ) : ℝ) / ((N - 2 * d + 1 : ℕ) : ℝ)) *
          ((2 / Real.exp 2) * (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d) := by gcongr
    _ = (((N - d + 1 : ℕ) : ℝ) / ((N - 2 * d + 1 : ℕ) : ℝ)) * (2 / Real.exp 2) *
          (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by ring

end CombinatorialProbability

end PaperLib.Combinatorics.SetFamily

namespace SetFamily

open Finset

section CombinatorialProbability

private lemma sum_Icc_four (x : ℝ) :
    ∑ j ∈ Icc (1 : ℕ) 4, x ^ j / (j : ℝ) = x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 := by
  have h : Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  push_cast
  ring

/-- Compatibility wrapper for `PaperLib.Combinatorics.SetFamily.binomial_poisson_chernoff_lt`. -/
theorem binomial_poisson_chernoff_lt {α : Type*} [Fintype α] [DecidableEq α]
    {k t : ℕ} {w : α → ℝ} (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∑ v : α, w v = 1)
    {F : Finset α} {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : ε ≤ ∑ v ∈ F, w v) (ht1 : 1 ≤ t) (ht_le : (t : ℝ) ≤ θ * (k : ℝ) * ε) :
    ∑ z : Fin k → α, (∏ j : Fin k, w (z j)) * (if #{j : Fin k | z j ∈ F} < t then 1 else 0) ≤
      Real.exp (-(k : ℝ) * ε * (θ * Real.log θ + 1 - θ)) := by
  have _ := ht1
  exact PaperLib.Combinatorics.SetFamily.binomial_poisson_chernoff_lt
    hw0 hw1 hε hθ0 hθ1 hp ht_le

/-- Compatibility wrapper for `PaperLib.Combinatorics.SetFamily.choose_sub_div_choose_eq_prod`. -/
theorem choose_sub_div_choose_eq_prod (m k t : ℕ) (ht : t ≤ k) :
    ((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ) =
      ∏ i ∈ Icc 1 m, ((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ) :=
  PaperLib.Combinatorics.SetFamily.choose_sub_div_choose_eq_prod m k t ht

/-- Fourth-order specialization of `PaperLib.Combinatorics.SetFamily.log_one_sub_le_neg_sum`. -/
theorem log_one_sub_le_neg_poly4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4) := by
  have h := PaperLib.Combinatorics.SetFamily.log_one_sub_le_neg_sum 4 hx0 hx1
  rwa [sum_Icc_four] at h

/-- Fourth-order midpoint specialization of
`PaperLib.Combinatorics.SetFamily.prod_ratio_le_exp_split`. -/
theorem prod_ratio_le_exp_split {m k t : ℕ} (ht : t ≤ k)
    (hx1 : (t : ℝ) < (k : ℝ) + (m : ℝ) / 2) :
    let m₁ := m / 2
    let x₁ := (t : ℝ) / ((k : ℝ) + (m : ℝ) / 2)
    let x₂ := (t : ℝ) / ((k : ℝ) + (m : ℝ))
    let p4 := fun x : ℝ ↦ x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4
    ∏ i ∈ Icc 1 m, ((k - t + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ) ≤
      Real.exp (-(((m₁ : ℝ) * p4 x₁) + ((m - m₁ : ℕ) : ℝ) * p4 x₂)) := by
  have hb₁ : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
    have h2 : 2 * (m / 2) ≤ m := by omega
    have h2r : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
    linarith
  have h := PaperLib.Combinatorics.SetFamily.prod_ratio_le_exp_split (n := 4)
    (Nat.div_le_self m 2) ht hb₁ hx1
  dsimp only at h ⊢
  rwa [sum_Icc_four, sum_Icc_four] at h

/-- Specialization of `PaperLib.Combinatorics.SetFamily.sum_choose_Iic_le_of_mul_le` and
`PaperLib.Combinatorics.SetFamily.choose_le_exp_div_pow` to `17 * d ≤ N`. -/
theorem sum_choose_Iic_le {d N : ℕ} (hd : 2 ≤ d) (hN : 17 * d ≤ N) :
    (∑ i ∈ Iic d, (N.choose i : ℝ)) ≤
      (16 / 15 : ℝ) * (2 / Real.exp 2) * (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by
  have hNr : ((16 : ℝ) + 1) * (d : ℝ) ≤ (N : ℝ) := by
    have hcast : ((17 * d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at hcast
    linarith
  have h1 := PaperLib.Combinatorics.SetFamily.sum_choose_Iic_le_of_mul_le (r := 16)
    (by norm_num) hNr
  have h2 := PaperLib.Combinatorics.SetFamily.choose_le_exp_div_pow (N := N) hd
  calc ∑ i ∈ Iic d, (N.choose i : ℝ)
      ≤ (16 / (16 - 1) : ℝ) * (N.choose d : ℝ) := h1
    _ = (16 / 15 : ℝ) * (N.choose d : ℝ) := by norm_num
    _ ≤ (16 / 15 : ℝ) * ((2 / Real.exp 2) * (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d) := by gcongr
    _ = (16 / 15 : ℝ) * (2 / Real.exp 2) * (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by ring

end CombinatorialProbability

end SetFamily
