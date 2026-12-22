/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.WeightedHardy

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Discrete Copson Inequalities and the `c = 3 / 2` Potential Improvement

This module establishes Copson's discrete weighted inequality (`1 < c ≤ p`) over `[RCLike 𝕜]`
and its pointwise potential improvement for linear weights `q_n = n`, `S_n = n (n + 1) / 2`
at the critical exponent `c = 3 / 2`:

* **Standard Copson inequality (`1 < c ≤ p`)**: finite-horizon and infinite-series forms via
  Bernoulli's inequality, weighted Young, and Hölder summation, plus the gradient specialization for
  `p = 2`, `q_n = n`, `1 < c ≤ 2`.
* **Improved discrete Copson inequality (`1 < c ≤ 2`)**: reduction to the weighted discrete Hardy
  potential `copsonWeight c n` (`g_n = √n`, `λ_n = n / S_n^{2-c}`), strict monotonicity
  `S_{n+1}^{2-c} / (n + 1) < S_n^{2-c} / n` for `3 / 2 ≤ c ≤ 2`, quadratic lower bounds for
  `3 / 2 ≤ c ≤ 2` and `1 < c ≤ 3 / 2`, strict pointwise improvement over `(n / 16) / (S_n √S_n)`
  at `c = 3 / 2`, and optimality of `copsonWeight (3 / 2)` on `C_c(ℕ₀)`.

## Main declarations

* `SequenceSpace.copson_inequality_finset_nonneg`, `SequenceSpace.copson_inequality_finset`,
  `SequenceSpace.summable_copson_of_summable`, `SequenceSpace.copson_inequality_tsum`,
  `SequenceSpace.copson_inequality_linear_weight_finset`,
  `SequenceSpace.copson_inequality_linear_weight`.
* `SequenceSpace.copsonWeight`, `SequenceSpace.copsonWeight_eq`,
  `SequenceSpace.copson_weight_div_strictAnti`, `SequenceSpace.copsonWeight_gt_of_ge_three_halves`,
  `SequenceSpace.copson_lower_bound_of_le_three_halves`,
  `SequenceSpace.copsonWeight_gt_three_halves`, `SequenceSpace.discrete_copson_eq`,
  `SequenceSpace.discrete_copson_improved_finset`,
  `SequenceSpace.discrete_copson_improved_finsupp`,
  `SequenceSpace.discrete_copson_improved_lt`, `SequenceSpace.copsonWeight_optimal`.

## References

* Bikram Das, Atanu Manna, *On the improvements of Hardy and Copson inequalities*,
  arXiv:2209.02612 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped BigOperators

namespace SequenceSpace

private lemma sum_Icc_one_eq_sum_range_cp {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) :=
  (Finset.sum_bij (fun n _ ↦ n + 1)
    (fun _ hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 1, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma finsupp_eq_zero_of_sup_lt_cp {𝕜 : Type*} [Zero 𝕜] (φ : ℕ →₀ 𝕜) {n : ℕ}
    (hn : φ.support.sup id < n) : φ n = 0 := by
  by_contra hne
  have hle : n ≤ φ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  omega

/-! ### Section 1: Standard discrete Copson inequality (`1 < c ≤ p`) -/

section CopsonInequality

private lemma one_sub_rpow_le_one_sub_mul_cp {t r : ℝ} (ht1 : t ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (1 - t) ^ r ≤ 1 - r * t := by
  rcases hr1.eq_or_lt with rfl | _
  · simp
  · have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := r) (w₂ := 1 - r) (p₁ := 1 - t)
      (p₂ := 1) hr0.le (by linarith) (by linarith) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at h
    exact h.trans_eq (by ring)

private lemma copson_step_zero {c p q₁ a₁ : ℝ} (hq₁ : 0 < q₁) (ha₁ : 0 ≤ a₁) (hc1 : 1 < c)
    (hcp : c ≤ p) :
    (c - 1) * q₁ * q₁ ^ (-c) * (q₁ * a₁) ^ p -
        p * q₁ * a₁ * q₁ ^ (1 - c) * (q₁ * a₁) ^ (p - 1) ≤
      -(q₁ ^ (1 - c) * (q₁ * a₁) ^ p) := by
  have hp1 : 1 < p := hc1.trans_le hcp
  have hB0 : 0 ≤ q₁ * a₁ := mul_nonneg hq₁.le ha₁
  have hQ : q₁ * q₁ ^ (-c) = q₁ ^ (1 - c) := by
    rw [← Real.rpow_one_add' hq₁.le (by linarith : 1 + -c ≠ 0)]; congr 1
  have hB : (q₁ * a₁) * (q₁ * a₁) ^ (p - 1) = (q₁ * a₁) ^ p := by
    rcases hB0.eq_or_lt with h0 | _
    · simp [← h0, show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
    · rw [← Real.rpow_one_add' hB0 (by linarith : 1 + (p - 1) ≠ 0)]; congr 1; ring
  have hlhs : (c - 1) * q₁ * q₁ ^ (-c) * (q₁ * a₁) ^ p -
      p * q₁ * a₁ * q₁ ^ (1 - c) * (q₁ * a₁) ^ (p - 1) =
      (c - 1 - p) * (q₁ ^ (1 - c) * (q₁ * a₁) ^ p) := by
    calc (c - 1) * q₁ * q₁ ^ (-c) * (q₁ * a₁) ^ p -
          p * q₁ * a₁ * q₁ ^ (1 - c) * (q₁ * a₁) ^ (p - 1)
        = (c - 1) * (q₁ * q₁ ^ (-c)) * (q₁ * a₁) ^ p -
            p * q₁ ^ (1 - c) * ((q₁ * a₁) * (q₁ * a₁) ^ (p - 1)) := by ring
      _ = (c - 1 - p) * (q₁ ^ (1 - c) * (q₁ * a₁) ^ p) := by rw [hQ, hB]; ring
  rw [hlhs]
  have hpow0 : 0 ≤ q₁ ^ (1 - c) * (q₁ * a₁) ^ p :=
    mul_nonneg (Real.rpow_nonneg hq₁.le _) (Real.rpow_nonneg hB0 _)
  nlinarith

private lemma copson_step_succ {c p Q_prev q_curr Q_curr B_prev B_curr : ℝ}
    (hc1 : 1 < c) (hcp : c ≤ p) (hQp : 0 < Q_prev) (hq : 0 < q_curr)
    (hQrel : Q_curr = Q_prev + q_curr) (hBp : 0 ≤ B_prev) (hBc : 0 ≤ B_curr) :
    (c - 1) * q_curr * Q_curr ^ (-c) * B_curr ^ p -
        p * (B_curr - B_prev) * Q_curr ^ (1 - c) * B_curr ^ (p - 1) ≤
      Q_prev ^ (1 - c) * B_prev ^ p - Q_curr ^ (1 - c) * B_curr ^ p := by
  have hp1 : 1 < p := hc1.trans_le hcp
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have hQc : 0 < Q_curr := by linarith
  have hc_sub : 0 < c - 1 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp1, by field_simp [hp0.ne', hp_sub.ne']; ring⟩
  let w₁ : ℝ := Q_prev ^ ((1 - c) / p) * B_prev
  let w₂ : ℝ := (Q_curr ^ (1 - c) / Q_prev ^ ((1 - c) / p)) * B_curr ^ (p - 1)
  have hw₁ : w₁ ^ p = Q_prev ^ (1 - c) * B_prev ^ p := by
    dsimp [w₁]
    rw [Real.mul_rpow (Real.rpow_nonneg hQp.le _) hBp, ← Real.rpow_mul hQp.le,
      div_mul_cancel₀ _ hp0.ne']
  have hw₂ : w₂ ^ (p / (p - 1)) =
      Q_curr ^ (1 - c) * (Q_prev / Q_curr) ^ ((c - 1) / (p - 1)) * B_curr ^ p := by
    dsimp [w₂]
    have hq_div : Q_curr ^ (1 - c) / Q_prev ^ ((1 - c) / p) =
        Q_curr ^ (1 - c) * Q_prev ^ (-((1 - c) / p)) := by
      rw [div_eq_mul_inv, Real.rpow_neg hQp.le]
    rw [hq_div, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hQc.le _) (Real.rpow_nonneg hQp.le _))
      (Real.rpow_nonneg hBc _), Real.mul_rpow (Real.rpow_nonneg hQc.le _)
      (Real.rpow_nonneg hQp.le _), ← Real.rpow_mul hBc,
      show (p - 1) * (p / (p - 1)) = p by field_simp [hp_sub.ne'],
      ← Real.rpow_mul hQc.le, ← Real.rpow_mul hQp.le,
      show -((1 - c) / p) * (p / (p - 1)) = (c - 1) / (p - 1) by
        field_simp [hp0.ne', hp_sub.ne']; ring]
    have hsplit : Q_curr ^ ((1 - c) * (p / (p - 1))) =
        Q_curr ^ (1 - c) * Q_curr ^ (-((c - 1) / (p - 1))) := by
      rw [← Real.rpow_add hQc]
      congr 1
      field_simp [hp_sub.ne']; ring
    rw [hsplit, Real.div_rpow hQp.le hQc.le, Real.rpow_neg hQc.le, div_eq_mul_inv]
    ring
  have hyoung := Real.young_inequality_of_nonneg (a := w₁) (b := w₂)
    (by positivity) (by positivity) hpq
  have hprod : w₁ * w₂ = Q_curr ^ (1 - c) * B_prev * B_curr ^ (p - 1) := by
    dsimp [w₁, w₂]
    have hpos : Q_prev ^ ((1 - c) / p) ≠ 0 := (Real.rpow_pos_of_pos hQp _).ne'
    field_simp [hpos]
  have hp_young : p * (Q_curr ^ (1 - c) * B_prev * B_curr ^ (p - 1)) ≤
      Q_prev ^ (1 - c) * B_prev ^ p +
        (p - 1) * (Q_curr ^ (1 - c) * (Q_prev / Q_curr) ^ ((c - 1) / (p - 1)) * B_curr ^ p) := by
    have hmul := mul_le_mul_of_nonneg_left hyoung hp0.le
    rw [hprod, hw₁, hw₂, mul_add] at hmul
    refine hmul.trans_eq ?_
    field_simp [hp0.ne', hp_sub.ne']
  have hBpow : B_curr * B_curr ^ (p - 1) = B_curr ^ p := by
    rcases hBc.eq_or_lt with rfl | _
    · simp [hp0.ne', hp_sub.ne']
    · rw [← Real.rpow_one_add' hBc (by linarith : 1 + (p - 1) ≠ 0)]; congr 1; ring
  have hBern : (Q_prev / Q_curr) ^ ((c - 1) / (p - 1)) ≤
      1 - ((c - 1) / (p - 1)) * (q_curr / Q_curr) := by
    have hfrac : Q_prev / Q_curr = 1 - q_curr / Q_curr := by
      rw [hQrel]; field_simp [hQc.ne']; ring
    rw [hfrac]
    exact one_sub_rpow_le_one_sub_mul_cp ((div_le_one hQc).2 (by linarith))
      (div_pos hc_sub hp_sub) ((div_le_one hp_sub).2 (by linarith))
  have hQpow : q_curr * Q_curr ^ (-c) = (q_curr / Q_curr) * Q_curr ^ (1 - c) := by
    rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hQc]
    congr 2; ring
  have hBern_term :
      (p - 1) * (Q_curr ^ (1 - c) * (Q_prev / Q_curr) ^ ((c - 1) / (p - 1)) * B_curr ^ p) ≤
        (p - 1) * (Q_curr ^ (1 - c) * B_curr ^ p) -
          (c - 1) * q_curr * Q_curr ^ (-c) * B_curr ^ p := by
    have hnonneg : 0 ≤ (p - 1) * (Q_curr ^ (1 - c) * B_curr ^ p) :=
      mul_nonneg hp_sub.le (mul_nonneg (Real.rpow_nonneg hQc.le _) (Real.rpow_nonneg hBc _))
    calc (p - 1) * (Q_curr ^ (1 - c) * (Q_prev / Q_curr) ^ ((c - 1) / (p - 1)) * B_curr ^ p)
        = ((p - 1) * (Q_curr ^ (1 - c) * B_curr ^ p)) *
            (Q_prev / Q_curr) ^ ((c - 1) / (p - 1)) := by ring
      _ ≤ ((p - 1) * (Q_curr ^ (1 - c) * B_curr ^ p)) *
            (1 - ((c - 1) / (p - 1)) * (q_curr / Q_curr)) := mul_le_mul_of_nonneg_left hBern hnonneg
      _ = (p - 1) * (Q_curr ^ (1 - c) * B_curr ^ p) -
            (c - 1) * ((q_curr / Q_curr) * Q_curr ^ (1 - c)) * B_curr ^ p := by
            field_simp [hp_sub.ne']
      _ = (p - 1) * (Q_curr ^ (1 - c) * B_curr ^ p) -
            (c - 1) * q_curr * Q_curr ^ (-c) * B_curr ^ p := by rw [← hQpow]; ring
  have hsub_eq : p * (B_curr - B_prev) * Q_curr ^ (1 - c) * B_curr ^ (p - 1) =
      p * Q_curr ^ (1 - c) * B_curr ^ p -
        p * (Q_curr ^ (1 - c) * B_prev * B_curr ^ (p - 1)) := by
    calc p * (B_curr - B_prev) * Q_curr ^ (1 - c) * B_curr ^ (p - 1)
        = p * Q_curr ^ (1 - c) * (B_curr * B_curr ^ (p - 1)) -
            p * (Q_curr ^ (1 - c) * B_prev * B_curr ^ (p - 1)) := by ring
      _ = _ := by rw [hBpow]
  linarith [hp_young, hBern_term, hsub_eq]

/-- **Finite-horizon Copson's inequality for nonnegative sequences**: for `1 < c ≤ p`, positive
weights `q_n > 0`, and `a_n ≥ 0`,
`∑ n ∈ Icc 1 N, q_n Q_n^{-c} (∑_{k=1}^n q_k a_k)^p` is at most
`(p / (c - 1))^p ∑ n ∈ Icc 1 N, q_n Q_n^{p-c} a_n^p`. -/
theorem copson_inequality_finset_nonneg {c p : ℝ} (hc1 : 1 < c) (hcp : c ≤ p)
    {q a : ℕ → ℝ} (hq : ∀ n ≥ 1, 0 < q n) (ha : ∀ n ≥ 1, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, q n * (∑ k ∈ Finset.Icc 1 n, q k) ^ (-c) *
        (∑ k ∈ Finset.Icc 1 n, q k * a k) ^ p ≤
      (p / (c - 1)) ^ p * ∑ n ∈ Finset.Icc 1 N,
        q n * (∑ k ∈ Finset.Icc 1 n, q k) ^ (p - c) * (a n) ^ p := by
  have hp1 : 1 < p := hc1.trans_le hcp
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have hc_sub : 0 < c - 1 := by linarith
  let Q : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, q k
  let B : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, q k * a k
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hB0 : B 0 = 0 := by simp [B]
  have hQ_pos : ∀ n ≥ 1, 0 < Q n := fun n hn ↦
    Finset.sum_pos (fun k hk ↦ hq k (Finset.mem_Icc.1 hk).1)
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩
  have hB_nonneg : ∀ n, 0 ≤ B n := fun n ↦
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hq k (Finset.mem_Icc.1 hk).1).le
      (ha k (Finset.mem_Icc.1 hk).1)
  have hQ_succ : ∀ n, Q (n + 1) = Q n + q (n + 1) := fun n ↦ by
    simp only [Q, sum_Icc_one_eq_sum_range_cp, Finset.sum_range_succ]
  have hB_succ : ∀ n, B (n + 1) = B n + q (n + 1) * a (n + 1) := fun n ↦ by
    simp only [B, sum_Icc_one_eq_sum_range_cp, Finset.sum_range_succ]
  let S : ℝ := ∑ n ∈ Finset.Icc 1 N, q n * (Q n) ^ (-c) * (B n) ^ p
  let R : ℝ := ∑ n ∈ Finset.Icc 1 N, q n * (Q n) ^ (p - c) * (a n) ^ p
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun n hn ↦
    mul_nonneg (mul_nonneg (hq n (Finset.mem_Icc.1 hn).1).le
      (Real.rpow_nonneg (hQ_pos n (Finset.mem_Icc.1 hn).1).le _))
      (Real.rpow_nonneg (hB_nonneg n) _)
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun n hn ↦
    mul_nonneg (mul_nonneg (hq n (Finset.mem_Icc.1 hn).1).le
      (Real.rpow_nonneg (hQ_pos n (Finset.mem_Icc.1 hn).1).le _))
      (Real.rpow_nonneg (ha n (Finset.mem_Icc.1 hn).1) _)
  let T : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (Q n) ^ (1 - c) * (B n) ^ p
  have hstep : ∀ n : ℕ,
      (c - 1) * q (n + 1) * (Q (n + 1)) ^ (-c) * (B (n + 1)) ^ p -
        p * (q (n + 1) * a (n + 1)) * (Q (n + 1)) ^ (1 - c) * (B (n + 1)) ^ (p - 1) ≤
        T n - T (n + 1) := fun n ↦ by
    cases n with
    | zero =>
      simp only [Nat.zero_add, T, ↓reduceIte, one_ne_zero]
      rw [show Q 1 = q 1 by simpa [hQ0] using hQ_succ 0,
        show B 1 = q 1 * a 1 by simpa [hB0] using hB_succ 0, zero_sub]
      simpa only [mul_assoc] using copson_step_zero (hq 1 le_rfl) (ha 1 le_rfl) hc1 hcp
    | succ m =>
      have hB_diff : B (m + 2) - B (m + 1) = q (m + 2) * a (m + 2) := by
        rw [hB_succ (m + 1)]; ring
      simp only [T, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [← hB_diff]
      exact copson_step_succ hc1 hcp (hQ_pos (m + 1) (by omega)) (hq (m + 2) (by omega))
        (hQ_succ (m + 1)) (hB_nonneg (m + 1)) (hB_nonneg (m + 2))
  have hsum_teles : (c - 1) * S ≤ p * ∑ n ∈ Finset.Icc 1 N,
      q n * a n * (Q n) ^ (1 - c) * (B n) ^ (p - 1) := by
    have hsum := Finset.sum_le_sum (s := Finset.range N) fun n _ ↦ hstep n
    have hteles : ∑ n ∈ Finset.range N, (T n - T (n + 1)) = T 0 - T N := by
      simpa using Finset.sum_range_sub' T N
    have hTN_nonneg : 0 ≤ T N := by
      dsimp [T]
      split_ifs with hN0
      · exact le_rfl
      · exact mul_nonneg (Real.rpow_nonneg (hQ_pos N (Nat.pos_of_ne_zero hN0)).le _)
          (Real.rpow_nonneg (hB_nonneg N) _)
    rw [hteles, show T 0 = 0 from rfl, zero_sub] at hsum
    have hS_eq : ∑ n ∈ Finset.range N,
        (c - 1) * q (n + 1) * (Q (n + 1)) ^ (-c) * (B (n + 1)) ^ p = (c - 1) * S := by
      simp only [S, sum_Icc_one_eq_sum_range_cp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hcross_eq : ∑ n ∈ Finset.range N,
        p * (q (n + 1) * a (n + 1)) * (Q (n + 1)) ^ (1 - c) * (B (n + 1)) ^ (p - 1) =
        p * ∑ n ∈ Finset.Icc 1 N, q n * a n * (Q n) ^ (1 - c) * (B n) ^ (p - 1) := by
      simp only [sum_Icc_one_eq_sum_range_cp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [Finset.sum_sub_distrib, hS_eq, hcross_eq] at hsum
    linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp1, by field_simp [hp0.ne', hp_sub.ne']; ring⟩
  let F : ℕ → ℝ := fun n ↦ (q n) ^ (1 / p) * (Q n) ^ ((p - c) / p) * a n
  let G : ℕ → ℝ := fun n ↦ (q n) ^ ((p - 1) / p) * (Q n) ^ (-c * (p - 1) / p) * (B n) ^ (p - 1)
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.Icc 1 N) (f := F) (g := G) hpq
    (fun n hn ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hq n (Finset.mem_Icc.1 hn).1).le _)
      (Real.rpow_nonneg (hQ_pos n (Finset.mem_Icc.1 hn).1).le _)) (ha n (Finset.mem_Icc.1 hn).1))
    (fun n hn ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hq n (Finset.mem_Icc.1 hn).1).le _)
      (Real.rpow_nonneg (hQ_pos n (Finset.mem_Icc.1 hn).1).le _))
      (Real.rpow_nonneg (hB_nonneg n) _))
  have hFG : ∑ n ∈ Finset.Icc 1 N, F n * G n =
      ∑ n ∈ Finset.Icc 1 N, q n * a n * (Q n) ^ (1 - c) * (B n) ^ (p - 1) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hqn := hq n (Finset.mem_Icc.1 hn).1
    have hQn := hQ_pos n (Finset.mem_Icc.1 hn).1
    have hq_mul : (q n) ^ (1 / p) * (q n) ^ ((p - 1) / p) = q n := by
      rw [← Real.rpow_add hqn, show 1 / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring,
        Real.rpow_one]
    have hQ_mul : (Q n) ^ ((p - c) / p) * (Q n) ^ (-c * (p - 1) / p) = (Q n) ^ (1 - c) := by
      rw [← Real.rpow_add hQn]
      congr 1; field_simp [hp0.ne']; ring
    calc F n * G n
        = ((q n) ^ (1 / p) * (q n) ^ ((p - 1) / p)) *
            ((Q n) ^ ((p - c) / p) * (Q n) ^ (-c * (p - 1) / p)) * a n * (B n) ^ (p - 1) := by
            dsimp [F, G]; ring
      _ = q n * a n * (Q n) ^ (1 - c) * (B n) ^ (p - 1) := by rw [hq_mul, hQ_mul]; ring
  have hFp : ∑ n ∈ Finset.Icc 1 N, (F n) ^ p = R := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hqn := hq n (Finset.mem_Icc.1 hn).1
    have hQn := hQ_pos n (Finset.mem_Icc.1 hn).1
    have han := ha n (Finset.mem_Icc.1 hn).1
    dsimp [F]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hqn.le _) (Real.rpow_nonneg hQn.le _)) han,
      Real.mul_rpow (Real.rpow_nonneg hqn.le _) (Real.rpow_nonneg hQn.le _),
      ← Real.rpow_mul hqn.le, ← Real.rpow_mul hQn.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one, div_mul_cancel₀ _ hp0.ne']
  have hGq : ∑ n ∈ Finset.Icc 1 N, (G n) ^ (p / (p - 1)) = S := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hqn := hq n (Finset.mem_Icc.1 hn).1
    have hQn := hQ_pos n (Finset.mem_Icc.1 hn).1
    have hBn := hB_nonneg n
    dsimp [G]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hqn.le _) (Real.rpow_nonneg hQn.le _))
        (Real.rpow_nonneg hBn _),
      Real.mul_rpow (Real.rpow_nonneg hqn.le _) (Real.rpow_nonneg hQn.le _),
      ← Real.rpow_mul hqn.le, ← Real.rpow_mul hQn.le, ← Real.rpow_mul hBn,
      show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp_sub.ne'],
      Real.rpow_one,
      show -c * (p - 1) / p * (p / (p - 1)) = -c by field_simp [hp0.ne', hp_sub.ne'],
      show (p - 1) * (p / (p - 1)) = p by field_simp [hp_sub.ne']]
  rw [hFG, hFp, hGq] at hholder
  change S ≤ (p / (c - 1)) ^ p * R
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · rw [← hS0]; exact mul_nonneg (Real.rpow_nonneg (div_nonneg hp0.le hc_sub.le) _) hR_nonneg
  · have hS_le : S ≤ (p / (c - 1)) * (R ^ (1 / p) * S ^ (1 / (p / (p - 1)))) := by
      have := mul_le_mul_of_nonneg_left hholder hp0.le
      have hdiv := div_le_div_of_nonneg_right (hsum_teles.trans this) hc_sub.le
      rw [mul_div_cancel_left₀ _ hc_sub.ne'] at hdiv
      exact hdiv.trans_eq (by ring)
    have hS_split : S = S ^ (1 / p) * S ^ (1 / (p / (p - 1))) := by
      rw [← Real.rpow_add hSpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    have hSp_le : S ^ (1 / p) ≤ (p / (c - 1)) * R ^ (1 / p) :=
      le_of_mul_le_mul_right (by linarith [hS_le, hS_split])
        (Real.rpow_pos_of_pos hSpos (1 / (p / (p - 1))))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSpos.le (1 / p)) hSp_le hp0.le
    rw [← Real.rpow_mul hSpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg hp0.le hc_sub.le) (Real.rpow_nonneg hR_nonneg (1 / p)),
      ← Real.rpow_mul hR_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    exact hpow

/-- **Finite-horizon Copson's inequality** over `[RCLike 𝕜]`: for `1 < c ≤ p` and positive
weights `q_n > 0` (`n ≥ 1`),
`∑ n ∈ Icc 1 N, q_n Q_n^{-c} ‖∑_{k=1}^n q_k a_k‖^p` is at most
`(p / (c - 1))^p ∑ n ∈ Icc 1 N, q_n Q_n^{p-c} ‖a_n‖^p`. -/
theorem copson_inequality_finset {𝕜 : Type*} [RCLike 𝕜] {c p : ℝ} (hc1 : 1 < c) (hcp : c ≤ p)
    {q : ℕ → ℝ} (hq : ∀ n ≥ 1, 0 < q n) (a : ℕ → 𝕜) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, q n * (∑ k ∈ Finset.Icc 1 n, q k) ^ (-c) *
        ‖∑ k ∈ Finset.Icc 1 n, (q k : 𝕜) * a k‖ ^ p ≤
      (p / (c - 1)) ^ p * ∑ n ∈ Finset.Icc 1 N,
        q n * (∑ k ∈ Finset.Icc 1 n, q k) ^ (p - c) * ‖a n‖ ^ p := by
  have hp0 : 0 < p := by linarith
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
    (copson_inequality_finset_nonneg hc1 hcp hq (fun k _ ↦ norm_nonneg (a k)) N)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hq n (Finset.mem_Icc.1 hn).1).le
    (Real.rpow_nonneg (Finset.sum_nonneg fun k hk ↦ (hq k (Finset.mem_Icc.1 hk).1).le) _))
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hq k (Finset.mem_Icc.1 hk).1)]

/-- Summability of the Copson left-hand series when the weighted right-hand series is summable. -/
theorem summable_copson_of_summable {𝕜 : Type*} [RCLike 𝕜] {c p : ℝ} (hc1 : 1 < c) (hcp : c ≤ p)
    {q : ℕ → ℝ} (hq : ∀ n ≥ 1, 0 < q n) {a : ℕ → 𝕜}
    (hsum : Summable fun n : ℕ ↦
      q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (p - c) * ‖a (n + 1)‖ ^ p) :
    Summable fun n : ℕ ↦
      q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (-c) *
        ‖∑ k ∈ Finset.Icc 1 (n + 1), (q k : 𝕜) * a k‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hc_sub : 0 < c - 1 := by linarith
  refine summable_of_sum_range_le
    (c := (p / (c - 1)) ^ p * ∑' n : ℕ,
      q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (p - c) * ‖a (n + 1)‖ ^ p)
    (fun n ↦ mul_nonneg (mul_nonneg (hq (n + 1) (by omega)).le
      (Real.rpow_nonneg (Finset.sum_nonneg fun k hk ↦ (hq k (Finset.mem_Icc.1 hk).1).le) _))
      (Real.rpow_nonneg (norm_nonneg _) _))
    fun N ↦ ?_
  rw [← sum_Icc_one_eq_sum_range_cp (fun n ↦ q n * (∑ k ∈ Finset.Icc 1 n, q k) ^ (-c) *
    ‖∑ k ∈ Finset.Icc 1 n, (q k : 𝕜) * a k‖ ^ p) N]
  refine (copson_inequality_finset hc1 hcp hq a N).trans ?_
  rw [sum_Icc_one_eq_sum_range_cp (fun n ↦ q n * (∑ k ∈ Finset.Icc 1 n, q k) ^ (p - c) *
    ‖a n‖ ^ p) N]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg (mul_nonneg (hq (k + 1) (by omega)).le
        (Real.rpow_nonneg (Finset.sum_nonneg fun j hj ↦ (hq j (Finset.mem_Icc.1 hj).1).le) _))
        (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg (div_nonneg hp0.le hc_sub.le) _)

/-- **Infinite-series Copson's inequality** over `[RCLike 𝕜]`: for `1 < c ≤ p` and positive
weights `q_n > 0` (`n ≥ 1`), under summability of the right-hand side. -/
theorem copson_inequality_tsum {𝕜 : Type*} [RCLike 𝕜] {c p : ℝ} (hc1 : 1 < c) (hcp : c ≤ p)
    {q : ℕ → ℝ} (hq : ∀ n ≥ 1, 0 < q n) {a : ℕ → 𝕜}
    (hsum : Summable fun n : ℕ ↦
      q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (p - c) * ‖a (n + 1)‖ ^ p) :
    ∑' n : ℕ, q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (-c) *
        ‖∑ k ∈ Finset.Icc 1 (n + 1), (q k : 𝕜) * a k‖ ^ p ≤
      (p / (c - 1)) ^ p * ∑' n : ℕ,
        q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (p - c) * ‖a (n + 1)‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hc_sub : 0 < c - 1 := by linarith
  refine (summable_copson_of_summable hc1 hcp hq hsum).tsum_le_of_sum_range_le fun N ↦ ?_
  rw [← sum_Icc_one_eq_sum_range_cp (fun n ↦ q n * (∑ k ∈ Finset.Icc 1 n, q k) ^ (-c) *
    ‖∑ k ∈ Finset.Icc 1 n, (q k : 𝕜) * a k‖ ^ p) N]
  refine (copson_inequality_finset hc1 hcp hq a N).trans ?_
  rw [sum_Icc_one_eq_sum_range_cp (fun n ↦ q n * (∑ k ∈ Finset.Icc 1 n, q k) ^ (p - c) *
    ‖a n‖ ^ p) N]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg (mul_nonneg (hq (k + 1) (by omega)).le
        (Real.rpow_nonneg (Finset.sum_nonneg fun j hj ↦ (hq j (Finset.mem_Icc.1 hj).1).le) _))
        (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg (div_nonneg hp0.le hc_sub.le) _)

private lemma sum_Icc_nat_cast_cp (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_one_eq_sum_range_cp, Finset.sum_range_succ, ← sum_Icc_one_eq_sum_range_cp, ih]
    push_cast; ring

/-- **Linear-weight discrete Copson inequality** (`p = 2`, `q_n = n`, `S_n = n(n+1)/2`,
`1 < c ≤ 2`) in finite-horizon gradient form for `A : ℕ → 𝕜` with `A 0 = 0`. -/
theorem copson_inequality_linear_weight_finset {𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc1 : 1 < c) (hc2 : c ≤ 2) {A : ℕ → 𝕜} (hA0 : A 0 = 0) (N : ℕ) :
    ((c - 1) ^ 2 / 4) * ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c) * ‖A n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) * ‖A n - A (n - 1)‖ ^ 2 / (n : ℝ) := by
  let a : ℕ → 𝕜 := fun n ↦ (A n - A (n - 1)) / (n : 𝕜)
  have hAn : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) : 𝕜) * a k = A n := fun n ↦ by
    induction n with
    | zero => simp [hA0]
    | succ n ih =>
      rw [sum_Icc_one_eq_sum_range_cp (fun k ↦ ((k : ℝ) : 𝕜) * a k), Finset.sum_range_succ,
        ← sum_Icc_one_eq_sum_range_cp (fun k ↦ ((k : ℝ) : 𝕜) * a k), ih]
      have hne : ((n + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [a, Nat.add_sub_cancel, RCLike.ofReal_natCast]
      rw [mul_div_cancel₀ _ hne]; ring
  have hcop := copson_inequality_finset (𝕜 := 𝕜) hc1 hc2 (q := fun k ↦ (k : ℝ))
    (fun n hn ↦ Nat.cast_pos.mpr (by omega)) a N
  have hlhs_eq : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) ^ (-c) *
      ‖∑ k ∈ Finset.Icc 1 n, ((k : ℝ) : 𝕜) * a k‖ ^ (2 : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c) * ‖A n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hSn : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have := (Finset.mem_Icc.1 hn).1; positivity
    rw [sum_Icc_nat_cast_cp, hAn, Real.rpow_two, Real.rpow_neg hSn.le, ← div_eq_mul_inv]
  have hrhs_eq : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) ^ (2 - c) *
      ‖a n‖ ^ (2 : ℝ) =
      ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) * ‖A n - A (n - 1)‖ ^ 2 / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.1 hn).1
    rw [sum_Icc_nat_cast_cp, Real.rpow_two]
    have ha_norm : ‖a n‖ = ‖A n - A (n - 1)‖ / (n : ℝ) := by
      simp [a, norm_div]
    rw [ha_norm]; field_simp [hn_pos.ne']
  rw [hlhs_eq, hrhs_eq, Real.rpow_two] at hcop
  have hc_sub : 0 < c - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcop
    (div_nonneg (sq_nonneg (c - 1)) (by norm_num : (0 : ℝ) ≤ 4))
  have hcancel : (c - 1) ^ 2 / 4 * (2 / (c - 1)) ^ 2 = 1 := by
    field_simp [hc_sub.ne']; ring
  calc ((c - 1) ^ 2 / 4) * _ ≤ ((c - 1) ^ 2 / 4) * ((2 / (c - 1)) ^ 2 * _) := hmul
    _ = _ := by rw [← mul_assoc, hcancel, one_mul]

/-- **Infinite-series linear-weight discrete Copson inequality** (`p = 2`, `q_n = n`, `1 < c ≤ 2`)
under summability of the weighted gradient energy. -/
theorem copson_inequality_linear_weight {𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc1 : 1 < c) (hc2 : c ≤ 2) {A : ℕ → 𝕜} (hA0 : A 0 = 0)
    (hsum : Summable fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) *
        ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    ((c - 1) ^ 2 / 4) * ∑' n : ℕ,
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ c) *
          ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) *
        ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hnonneg_lhs (n : ℕ) : 0 ≤ (((n + 1 : ℕ) : ℝ) /
      (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ c) * ‖A (n + 1)‖ ^ 2 := by positivity
  have hnonneg_rhs (n : ℕ) : 0 ≤ (((n + 1 : ℕ) : ℝ) *
      (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) * ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
    positivity
  have hpartial (N : ℕ) : ((c - 1) ^ 2 / 4) * ∑ n ∈ Finset.range N,
      (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ c) *
        ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) *
        ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
    rw [← sum_Icc_one_eq_sum_range_cp
      (fun k ↦ ((k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) / 2) ^ c) * ‖A k‖ ^ 2) N]
    refine (copson_inequality_linear_weight_finset hc1 hc2 hA0 N).trans ?_
    rw [sum_Icc_one_eq_sum_range_cp
      (fun k ↦ ((k : ℝ) * ((k : ℝ) + 1) / 2) ^ (2 - c) * ‖A k - A (k - 1)‖ ^ 2 / (k : ℝ)) N]
    simpa only [Nat.add_sub_cancel] using hsum.sum_le_tsum (Finset.range N) fun k _ ↦ hnonneg_rhs k
  have hc_pos : 0 < (c - 1) ^ 2 / 4 := by positivity
  have hsum_lhs : Summable fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ c) *
        ‖A (n + 1)‖ ^ 2 :=
    summable_of_sum_range_le
      (c := (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) *
        ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) / ((c - 1) ^ 2 / 4))
      hnonneg_lhs fun N ↦ (le_div_iff₀ hc_pos).2 (by simpa only [mul_comm] using hpartial N)
  rw [← tsum_mul_left]
  exact (hsum_lhs.mul_left ((c - 1) ^ 2 / 4)).tsum_le_of_sum_range_le fun N ↦ by
    simpa only [Finset.mul_sum] using hpartial N

end CopsonInequality

/-! ### Section 2: Improved linear-weight discrete Copson inequality (`c = 3 / 2`) -/

section ImprovedCopson

/-- Auxiliary weighted linear-Copson step weight `λ_n = n / S_n^{2-c}` (`S_n = n(n + 1) / 2`). -/
noncomputable def copsonLam (c : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c)

private lemma copsonLam_pos (c : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < copsonLam c n := by
  dsimp [copsonLam]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  exact div_pos hn_pos (Real.rpow_pos_of_pos (by positivity) _)

private lemma one_div_copsonLam (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 / copsonLam c n = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  dsimp [copsonLam]
  rw [one_div_div]

/-- Improved discrete Copson weight `copsonWeight c n` (`V_n`) for linear weights
`S_n = n(n + 1) / 2`. -/
noncomputable def copsonWeight (c : ℝ) (n : ℕ) : ℝ :=
  hardyPotentialWeight (copsonLam c) (fun k ↦ Real.sqrt k) n

theorem copsonWeight_def (c : ℝ) (n : ℕ) :
    copsonWeight c n = hardyPotentialWeight (copsonLam c) (fun k ↦ Real.sqrt k) n :=
  (rfl)

@[simp]
theorem copsonWeight_zero (c : ℝ) : copsonWeight c 0 = 0 :=
  hardyPotentialWeight_zero _ _

/-- Closed-form expression for `copsonWeight c n` (`n ≥ 1`) in terms of `S_n = n(n + 1) / 2`. -/
theorem copsonWeight_eq (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    copsonWeight c n =
      ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) +
        (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1) -
        (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ)) * Real.sqrt (1 - 1 / (n : ℝ)) -
        ((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1)) *
          Real.sqrt (1 + 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hr2 : Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (1 + 1 / (n : ℝ)) := by
    rw [← Real.sqrt_div (Nat.cast_nonneg _)]
    congr 1; push_cast; field_simp [hn_pos.ne']
  rw [copsonWeight_def, hardyPotentialWeight_eq_of_zero (by simp : Real.sqrt ((0 : ℕ) : ℝ) = 0) hn]
  have h1 : 1 / copsonLam c n = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) :=
    one_div_copsonLam c hn
  have h2 : 1 / copsonLam c (n + 1) =
      (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1) := by
    rw [one_div_copsonLam c (by omega)]; push_cast; ring_nf
  have h3 : Real.sqrt ((n - 1 : ℕ) : ℝ) / (copsonLam c n * Real.sqrt (n : ℝ)) =
      (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ)) * Real.sqrt (1 - 1 / (n : ℝ)) := by
    have hsq : Real.sqrt ((n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (1 - 1 / (n : ℝ)) := by
      rw [← Real.sqrt_div (Nat.cast_nonneg _)]
      congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn_pos.ne']
    rw [show Real.sqrt ((n - 1 : ℕ) : ℝ) / (copsonLam c n * Real.sqrt (n : ℝ)) =
        (1 / copsonLam c n) * (Real.sqrt ((n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) by ring, h1, hsq]
  have h4 : Real.sqrt ((n + 1 : ℕ) : ℝ) / (copsonLam c (n + 1) * Real.sqrt (n : ℝ)) =
      ((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1)) *
        Real.sqrt (1 + 1 / (n : ℝ)) := by
    rw [show Real.sqrt ((n + 1 : ℕ) : ℝ) / (copsonLam c (n + 1) * Real.sqrt (n : ℝ)) =
        (1 / copsonLam c (n + 1)) * (Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) by ring,
      h2, hr2]
  rw [h1, h2, h3, h4]

/-- Monotonicity of `S_n^{2-c} / n` for `3 / 2 ≤ c`: `S_{n+1}^{2-c} / (n + 1) < S_n^{2-c} / n`. -/
theorem copson_weight_div_strictAnti {c : ℝ} (hc1 : 3 / 2 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1) <
      ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hSn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) / 2 := by positivity
  have hSn1_pos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by positivity
  have hratio_ge1 : 1 ≤ (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
    rw [one_le_div hSn_pos]; nlinarith
  have hpow_le : (((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) * ((n : ℝ) + 1) / 2)) ^
      (2 - c)) ≤
      (((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) * ((n : ℝ) + 1) / 2)) ^
        ((1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hratio_ge1 (by linarith)
  have hsq_lt : ((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) * ((n : ℝ) + 1) / 2)) ^
      ((1 : ℝ) / 2) < ((n : ℝ) + 1) / (n : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity), div_pow]
    have heq : ((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) * ((n : ℝ) + 1) / 2)) =
        ((n : ℝ) + 2) / (n : ℝ) := by
      field_simp [hn_pos.ne', show (n : ℝ) + 1 ≠ 0 by linarith]
    rw [heq, div_lt_div_iff₀ hn_pos (pow_pos hn_pos 2)]
    nlinarith [hn_pos]
  have hr_lt := hpow_le.trans_lt hsq_lt
  rw [Real.div_rpow hSn1_pos.le hSn_pos.le] at hr_lt
  have hmul := (div_lt_div_iff₀ (Real.rpow_pos_of_pos hSn_pos _) hn_pos).1 hr_lt
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hn_pos]
  nlinarith [hn_pos]

/-- Lower bound for `copsonWeight c n` when `3 / 2 ≤ c`:
`(1 / (8 * n^2)) (S_n^{2-c}/n + S_{n+1}^{2-c}/(n+1)) < copsonWeight c n`. -/
theorem copsonWeight_gt_of_ge_three_halves {c : ℝ} (hc1 : 3 / 2 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (8 * (n : ℝ) ^ 2)) *
        (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) +
          (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1)) <
      copsonWeight c n := by
  have hlam_mono : ∀ k ≥ 1, copsonLam c k ≤ copsonLam c (k + 1) := fun k hk ↦ by
    have hlt := copson_weight_div_strictAnti hc1 hk
    rw [← one_div_copsonLam c hk,
      show (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) ^ (2 - c) / ((k : ℝ) + 1) =
        1 / copsonLam c (k + 1) by rw [one_div_copsonLam c (by omega)]; push_cast; ring_nf] at hlt
    exact (one_div_le_one_div (copsonLam_pos c (by omega)) (copsonLam_pos c hk)).1 hlt.le
  have hgt := hardyPotentialWeight_power_gt (β := 1 / 2) (by norm_num) (by norm_num)
    (fun k hk ↦ copsonLam_pos c hk) hlam_mono hn
  have hsqrt_fn : (fun k : ℕ ↦ (k : ℝ) ^ ((1 : ℝ) / 2)) = fun k : ℕ ↦ Real.sqrt (k : ℝ) := by
    ext k; rw [← Real.sqrt_eq_rpow]
  rw [hsqrt_fn] at hgt
  have h1 : 1 / copsonLam c n = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) :=
    one_div_copsonLam c hn
  have h2 : 1 / copsonLam c (n + 1) =
      (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1) := by
    rw [one_div_copsonLam c (by omega)]; push_cast; ring_nf
  have hcoeff : ((1 : ℝ) / 2) * (1 - 1 / 2) / (2 * (n : ℝ) ^ 2) = 1 / (8 * (n : ℝ) ^ 2) := by
    ring
  rw [h1, h2, hcoeff] at hgt
  exact hgt

/-- Lower comparison for `1 < c ≤ 3 / 2`:
`((c - 1)^2 / 4) (n / S_n^c) < (1 / (8 * n^2)) (S_n^{2-c}/n + S_{n+1}^{2-c}/(n+1))`. -/
theorem copson_lower_bound_of_le_three_halves {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) {n : ℕ}
    (hn : 1 ≤ n) :
    ((c - 1) ^ 2 / 4) * ((n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c) <
      (1 / (8 * (n : ℝ) ^ 2)) *
        (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) +
          (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hSn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) / 2 := by positivity
  have hSn_rpow_pos : 0 < ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c := Real.rpow_pos_of_pos hSn_pos c
  have h8 : 8 * (c - 1) ^ 2 ≤ 2 := by nlinarith
  have hterm1 : 1 < (1 + 1 / (n : ℝ)) ^ 2 := by
    have : 0 < 1 / (n : ℝ) := one_div_pos.2 hn_pos
    nlinarith
  have hterm2 : 1 < (1 + 1 / (n : ℝ)) * (1 + 2 / (n : ℝ)) ^ (2 - c) := by
    have h1 : 1 < 1 + 1 / (n : ℝ) := lt_add_of_pos_right 1 (one_div_pos.2 hn_pos)
    have h2 : 1 < (1 + 2 / (n : ℝ)) ^ (2 - c) :=
      Real.one_lt_rpow (lt_add_of_pos_right 1 (div_pos (by norm_num) hn_pos)) (by linarith)
    nlinarith
  have hineq : 8 * (c - 1) ^ 2 <
      (1 + 1 / (n : ℝ)) ^ 2 + (1 + 1 / (n : ℝ)) * (1 + 2 / (n : ℝ)) ^ (2 - c) := by
    linarith
  have hmul : 8 * (c - 1) ^ 2 * ((n : ℝ) / 32) <
      ((1 + 1 / (n : ℝ)) ^ 2 + (1 + 1 / (n : ℝ)) * (1 + 2 / (n : ℝ)) ^ (2 - c)) *
        ((n : ℝ) / 32) :=
    mul_lt_mul_of_pos_right hineq (by positivity)
  have hrhs_id :
      ((1 + 1 / (n : ℝ)) ^ 2 + (1 + 1 / (n : ℝ)) * (1 + 2 / (n : ℝ)) ^ (2 - c)) * ((n : ℝ) / 32) =
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c *
          ((1 / (8 * (n : ℝ) ^ 2)) *
            (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) +
              (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1))) := by
    have hp1 : ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c * ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) =
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
      rw [← Real.rpow_add hSn_pos, show c + (2 - c) = (2 : ℝ) by ring, Real.rpow_two]
    have hp2 : ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c *
        (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) =
        (n : ℝ) ^ c * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ (2 - c) / 4 := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow (by positivity) (by norm_num),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have hmid : ((n : ℝ) + 1) ^ c * ((n : ℝ) + 1) ^ (2 - c) = ((n : ℝ) + 1) ^ 2 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1),
          show c + (2 - c) = (2 : ℝ) by ring, Real.rpow_two]
      have hden : (2 : ℝ) ^ c * (2 : ℝ) ^ (2 - c) = 4 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show c + (2 - c) = (2 : ℝ) by ring,
          Real.rpow_two]; norm_num
      calc ((n : ℝ) ^ c * ((n : ℝ) + 1) ^ c / (2 : ℝ) ^ c) *
            (((n : ℝ) + 1) ^ (2 - c) * ((n : ℝ) + 2) ^ (2 - c) / (2 : ℝ) ^ (2 - c))
          = (n : ℝ) ^ c * (((n : ℝ) + 1) ^ c * ((n : ℝ) + 1) ^ (2 - c)) *
              ((n : ℝ) + 2) ^ (2 - c) / ((2 : ℝ) ^ c * (2 : ℝ) ^ (2 - c)) := by ring
        _ = (n : ℝ) ^ c * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ (2 - c) / 4 := by rw [hmid, hden]
    have hdiv_rpow : (1 + 2 / (n : ℝ)) ^ (2 - c) = ((n : ℝ) + 2) ^ (2 - c) / (n : ℝ) ^ (2 - c) := by
      rw [← Real.div_rpow (by positivity) hn_pos.le]
      congr 1; field_simp [hn_pos.ne']
    have hnc_prod : (n : ℝ) ^ c * (n : ℝ) ^ (2 - c) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn_pos, show c + (2 - c) = (2 : ℝ) by ring, Real.rpow_two]
    have ht1 : (1 + 1 / (n : ℝ)) ^ 2 * ((n : ℝ) / 32) =
        (1 / (8 * (n : ℝ) ^ 2)) * (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    have ht2 : (1 + 1 / (n : ℝ)) * (1 + 2 / (n : ℝ)) ^ (2 - c) * ((n : ℝ) / 32) =
        (1 / (8 * (n : ℝ) ^ 2)) *
          (((n : ℝ) ^ c * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ (2 - c) / 4) / ((n : ℝ) + 1)) := by
      rw [hdiv_rpow]
      have hn_rpow_ne : (n : ℝ) ^ (2 - c) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (2 - c)).ne'
      have hsub2 : (n : ℝ) ^ c = (n : ℝ) ^ 2 / (n : ℝ) ^ (2 - c) := by
        rw [eq_div_iff hn_rpow_ne, hnc_prod]
      rw [hsub2]
      field_simp [hn_pos.ne', show (n : ℝ) + 1 ≠ 0 by linarith, hn_rpow_ne]
      ring
    rw [add_mul, ht1, ht2, ← mul_add, mul_left_comm (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c)]
    congr 1
    calc ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 / (n : ℝ) +
          ((n : ℝ) ^ c * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ (2 - c) / 4) / ((n : ℝ) + 1)
        = (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c * ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c)) /
              (n : ℝ) +
            (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c * (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c)) /
              ((n : ℝ) + 1) := by rw [hp1, hp2]
      _ = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c *
            (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) +
              (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1)) := by ring
  rw [hrhs_id] at hmul
  have hlhs_id : 8 * (c - 1) ^ 2 * ((n : ℝ) / 32) = ((c - 1) ^ 2 / 4) * (n : ℝ) := by ring
  rw [hlhs_id] at hmul
  rw [mul_div_assoc', div_lt_iff₀ hSn_rpow_pos, mul_comm _ (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c)]
  exact hmul

/-- Two-step pointwise lower bound at the critical exponent `c = 3 / 2`:
`(1 / 16) (n / (S_n √S_n)) < (1 / (8 n^2)) (√S_n / n + √S_{n+1} / (n+1)) < copsonWeight (3/2) n`. -/
theorem copsonWeight_gt_three_halves {n : ℕ} (hn : 1 ≤ n) :
    (1 / 16 : ℝ) * ((n : ℝ) / (((n : ℝ) * ((n : ℝ) + 1) / 2) *
        Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) / 2))) <
      (1 / (8 * (n : ℝ) ^ 2)) *
        (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) / 2) / (n : ℝ) +
          Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) + 1)) ∧
      (1 / (8 * (n : ℝ) ^ 2)) *
        (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) / 2) / (n : ℝ) +
          Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) + 1)) <
        copsonWeight (3 / 2) n := by
  have hSn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn; positivity
  have h1 := copson_lower_bound_of_le_three_halves (c := 3 / 2) (by norm_num) le_rfl hn
  have h2 := copsonWeight_gt_of_ge_three_halves (c := 3 / 2) le_rfl hn
  have hpow_half : ∀ x : ℝ, x ^ (2 - (3 : ℝ) / 2) = Real.sqrt x := fun x ↦ by
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hpow_three_half : ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ ((3 : ℝ) / 2) =
      ((n : ℝ) * ((n : ℝ) + 1) / 2) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hSn_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hc : ((3 : ℝ) / 2 - 1) ^ 2 / 4 = 1 / 16 := by norm_num
  rw [hpow_half, hpow_half] at h1 h2
  rw [hpow_three_half, hc] at h1
  exact ⟨h1, h2⟩

/-- Exact finite-horizon identity for the improved Copson potential (`1 < c ≤ 2`) by
specializing `discrete_weighted_hardy_eq` to `λ_n = n / S_n^{2-c}` and `g_n = √n`. -/
theorem discrete_copson_eq {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) {A : ℕ → 𝕜} (hA0 : A 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) * ‖A n - A (n - 1)‖ ^ 2 / (n : ℝ) -
        ∑ n ∈ Finset.Icc 1 N, copsonWeight c n * ‖A n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 2 N,
        (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ)) *
          ‖(Real.sqrt (Real.sqrt ((n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) : 𝕜) * A n -
            (Real.sqrt (Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ)) : 𝕜) * A (n - 1)‖ ^ 2 +
        (if N = 0 then 0 else
          ((Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ)) *
            ((((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) / ((N + 1 : ℕ) : ℝ)) *
              ‖A N‖ ^ 2) := by
  have heq := discrete_weighted_hardy_eq (lam := copsonLam c) (g := fun k ↦ Real.sqrt k)
    (fun k hk ↦ copsonLam_pos c hk) (fun k hk ↦ Real.sqrt_pos.2 (Nat.cast_pos.2 hk)) hA0 N
  have hlhs1 : ∑ n ∈ Finset.Icc 1 N, ‖A n - A (n - 1)‖ ^ 2 / copsonLam c n =
      ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) * ‖A n - A (n - 1)‖ ^ 2 / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [div_eq_mul_inv, ← one_div, one_div_copsonLam c (Finset.mem_Icc.1 hn).1]
    ring
  have hrhs1 : ∑ n ∈ Finset.Icc 2 N,
      ‖(Real.sqrt (Real.sqrt ((n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) : 𝕜) * A n -
          (Real.sqrt (Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ)) : 𝕜) * A (n - 1)‖ ^ 2 /
        copsonLam c n =
      ∑ n ∈ Finset.Icc 2 N, (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ)) *
        ‖(Real.sqrt (Real.sqrt ((n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) : 𝕜) * A n -
          (Real.sqrt (Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ)) : 𝕜) * A (n - 1)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.1 hn).1; omega
    rw [div_eq_mul_inv, ← one_div, one_div_copsonLam c hn1]
    ring
  have hbd : (if N = 0 then 0 else (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) /
      (copsonLam c (N + 1) * Real.sqrt (N : ℝ)) * ‖A N‖ ^ 2) =
      if N = 0 then 0 else
        ((Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ)) *
          ((((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) / ((N + 1 : ℕ) : ℝ)) *
            ‖A N‖ ^ 2 := by
    split_ifs with hN0
    · rfl
    · rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv, ← one_div (copsonLam c (N + 1)),
        one_div_copsonLam c (by omega)]
  rw [hlhs1, hrhs1, hbd] at heq
  exact heq

/-- Finite-horizon improved Copson inequality for any `c : ℝ` and `A 0 = 0`:
`∑ n ∈ Icc 1 N, V_n ‖A_n‖^2 ≤ ∑ n ∈ Icc 1 N, S_n^{2-c} ‖A_n - A_{n-1}‖^2 / n`. -/
theorem discrete_copson_improved_finset {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) {A : ℕ → 𝕜}
    (hA0 : A 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, copsonWeight c n * ‖A n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) * ‖A n - A (n - 1)‖ ^ 2 / (n : ℝ) := by
  have hineq := discrete_weighted_hardy_le_finset (lam := copsonLam c) (g := fun k ↦ Real.sqrt k)
    (fun k hk ↦ copsonLam_pos c hk) (fun k hk ↦ Real.sqrt_pos.2 (Nat.cast_pos.2 hk)) hA0 N
    (Or.inr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)))
  refine hineq.trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
  rw [div_eq_mul_inv, ← one_div, one_div_copsonLam c (Finset.mem_Icc.1 hn).1]
  ring

/-- Infinite-series improved Copson inequality on finitely supported `A : ℕ →₀ 𝕜` (`A 0 = 0`). -/
theorem discrete_copson_improved_finsupp {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) {A : ℕ →₀ 𝕜}
    (hA0 : A 0 = 0) :
    ∑' n : ℕ, copsonWeight c (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ,
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) *
          ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  let N : ℕ := A.support.sup id + 1
  have hzero1 : ∀ n ∉ Finset.range N, copsonWeight c (n + 1) * ‖A (n + 1)‖ ^ 2 = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_cp A (by omega : A.support.sup id < n + 1)]
  have hzero2 : ∀ n ∉ Finset.range N,
      (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) *
        ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [finsupp_eq_zero_of_sup_lt_cp A (by omega : A.support.sup id < n + 1),
      finsupp_eq_zero_of_sup_lt_cp A (by omega : A.support.sup id < n)]
  have hrhs_eq : ∑ n ∈ Finset.range N,
      (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) *
        ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 N,
        ((k : ℝ) * ((k : ℝ) + 1) / 2) ^ (2 - c) * ‖A k - A (k - 1)‖ ^ 2 / (k : ℝ) := by
    rw [sum_Icc_one_eq_sum_range_cp]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [Nat.add_sub_cancel]
  rw [tsum_eq_sum hzero1, tsum_eq_sum hzero2,
    ← sum_Icc_one_eq_sum_range_cp (fun k ↦ copsonWeight c k * ‖A k‖ ^ 2) N, hrhs_eq]
  exact discrete_copson_improved_finset c hA0 N

/-- **Strict improvement of Copson's inequality at `c = 3 / 2`** for any non-null `A ∈ C_c(ℕ₀)`
with `A 0 = 0`. -/
theorem discrete_copson_improved_lt {𝕜 : Type*} [RCLike 𝕜] {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0)
    (hA_ne : A ≠ 0) :
    ((1 / 16 : ℝ) * ∑' n : ℕ,
        (((n + 1 : ℕ) : ℝ) / ((((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) *
          Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2))) * ‖A (n + 1)‖ ^ 2 <
        ∑' n : ℕ, copsonWeight (3 / 2) (n + 1) * ‖A (n + 1)‖ ^ 2) ∧
      ∑' n : ℕ, copsonWeight (3 / 2) (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) *
          ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hineq := discrete_copson_improved_finsupp (3 / 2) hA0
  have hsqrt_fn : ∀ n : ℕ,
      (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - (3 : ℝ) / 2) =
        Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) := fun n ↦ by
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  simp_rw [hsqrt_fn] at hineq
  refine ⟨?_, hineq⟩
  let N : ℕ := A.support.sup id + 1
  have hzero1 : ∀ n ∉ Finset.range N,
      (((n + 1 : ℕ) : ℝ) / ((((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) *
        Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2))) * ‖A (n + 1)‖ ^ 2 = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_cp A (by omega : A.support.sup id < n + 1)]
  have hzero2 : ∀ n ∉ Finset.range N, copsonWeight (3 / 2) (n + 1) * ‖A (n + 1)‖ ^ 2 = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_cp A (by omega : A.support.sup id < n + 1)]
  rw [tsum_eq_sum hzero1, tsum_eq_sum hzero2, Finset.mul_sum]
  obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.2 hA_ne
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra hk0
    have heq0 : k₀ = 0 := by omega
    rw [Finsupp.mem_support_iff, heq0, hA0] at hk₀
    exact hk₀ rfl
  have hk₀_mem : k₀ - 1 ∈ Finset.range N := by
    rw [Finset.mem_range]
    have hle : k₀ ≤ A.support.sup id := Finset.le_sup (f := id) hk₀
    omega
  refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨k₀ - 1, hk₀_mem, ?_⟩
  · have hlt := (copsonWeight_gt_three_halves (n := n + 1) (by omega)).1.trans
      (copsonWeight_gt_three_halves (n := n + 1) (by omega)).2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
  · have hlt := (copsonWeight_gt_three_halves hk₀_pos).1.trans
      (copsonWeight_gt_three_halves hk₀_pos).2
    have hnorm : 0 < ‖A k₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (Finsupp.mem_support_iff.1 hk₀))
    rw [Nat.sub_add_cancel hk₀_pos, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hlt hnorm

/-- **Optimality of the improved Copson weight `V_n = copsonWeight (3 / 2) n`**: any pointwise
larger sequence `Vtilde ≥ copsonWeight (3 / 2)` satisfying the `c = 3 / 2` linear-weight Copson
inequality on all `A ∈ C_c(ℕ₀)` vanishing at `0` coincides with `copsonWeight (3 / 2)`. -/
theorem copsonWeight_optimal {𝕜 : Type*} [RCLike 𝕜] {Vtilde : ℕ → ℝ}
    (hV_le : ∀ n ≥ 1, copsonWeight (3 / 2) n ≤ Vtilde n)
    (hineq : ∀ A : ℕ →₀ 𝕜, A 0 = 0 →
      ∑' n : ℕ, Vtilde (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) *
          ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    ∀ n ≥ 1, Vtilde n = copsonWeight (3 / 2) n := by
  have hlam1 : ∀ n ≥ 1, 1 ≤ copsonLam (3 / 2) n := fun n hn ↦ by
    dsimp [copsonLam]
    have hpow_le : ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - (3 : ℝ) / 2) ≤ (n : ℝ) := by
      rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg n, ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact (one_le_div (Real.rpow_pos_of_pos (by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn; positivity) _)).2 hpow_le
  have hsqrt_fn : (fun k : ℕ ↦ (k : ℝ) ^ ((1 : ℝ) / 2)) = fun k : ℕ ↦ Real.sqrt (k : ℝ) := by
    ext k; rw [← Real.sqrt_eq_rpow]
  have hw_le' :
      ∀ n ≥ 1, hardyPotentialWeight (copsonLam (3 / 2)) (fun k ↦ (k : ℝ) ^ ((1 : ℝ) / 2)) n ≤
        Vtilde n := by
    intro n hn; rw [hsqrt_fn]; exact hV_le n hn
  have hineq' : ∀ A : ℕ →₀ 𝕜, A 0 = 0 →
      ∑' n : ℕ, Vtilde (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / copsonLam (3 / 2) (n + 1) := by
    intro A hA0
    refine (hineq A hA0).trans_eq (tsum_congr fun n ↦ ?_)
    have heq := one_div_copsonLam (3 / 2) (n := n + 1) (by omega)
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at heq
    rw [show Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) *
          ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) =
        (Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) / ((n + 1 : ℕ) : ℝ)) *
          ‖A (n + 1) - A n‖ ^ 2 by ring, ← heq]
    ring
  have hopt := hardyPotentialWeight_power_optimal (β := 1 / 2) (by norm_num) le_rfl hlam1
    hw_le' hineq'
  intro n hn
  rw [copsonWeight_def, ← hsqrt_fn]
  exact hopt n hn

end ImprovedCopson

end SequenceSpace
