/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Binomial Type Bounds and Base-2 Binary Entropy Asymptotics

This module formalizes non-asymptotic and asymptotic method-of-types bounds linking binomial
coefficients $\binom{n}{k}$, binomial tail/type probabilities $p^k (1 - p)^{n-k}$, and the
base-$2$ binary entropy $h_2(k/n)$ (`PaperLib.InformationTheory.binEntropyBase2`).
All results are proved unconditionally under standard Lean axioms.

1. **Binomial term bound (`InformationTheory.choose_mul_pow_le_one`)**: for $0 \le k \le n$ and
   $p \in [0, 1]$, $\binom{n}{k} p^k (1 - p)^{n - k} \le 1$.
2. **Upper and lower exponential type bounds
   (`InformationTheory.choose_le_two_rpow_binEntropyBase2`,
   `InformationTheory.two_rpow_binEntropyBase2_le_add_one_mul_choose`)**: for $0 < n$ and
   $0 \le k \le n$,
   \[
     \frac{2^{n h_2(k/n)}}{n + 1} \le \binom{n}{k} \le 2^{n h_2(k/n)}.
   \]
3. **Logarithmic bounds (`InformationTheory.logb_choose_le`,
   `InformationTheory.sub_logb_le_logb_choose`,
   `InformationTheory.abs_logb_choose_sub_mul_binEntropyBase2_le`)**:
   $\bigl|\log_2 \binom{n}{k} - n h_2(k/n)\bigr| \le \log_2(n + 1)$.
4. **Type-class likelihood bound
   (`InformationTheory.pow_mul_one_sub_pow_le_two_rpow_neg_binEntropyBase2`)**:
   via nonnegativity of discrete Kullback--Leibler divergence
   (`InformationTheory.discreteKLDiv_nonneg`), for any $p \in [0, 1]$, $0 < n$, and
   $0 \le k \le n$, $p^k (1 - p)^{n - k} \le 2^{-n h_2(k/n)}$.
5. **Asymptotic growth rate (`InformationTheory.tendsto_div_logb_choose_of_tendsto`)**: if
   $k_n \le n$ and $k_n / n \to p \in [0, 1]$, then $\frac{1}{n}\log_2 \binom{n}{k_n} \to h_2(p)$.

## Main results

* `InformationTheory.choose_mul_pow_le_one`: single binomial term is at most $1$.
* `InformationTheory.choose_le_two_rpow_binEntropyBase2`: exponential upper bound
  $\binom{n}{k} \le 2^{n h_2(k/n)}$.
* `InformationTheory.two_rpow_binEntropyBase2_le_add_one_mul_choose`: polynomial-factor lower
  bound $2^{n h_2(k/n)} \le (n + 1)\binom{n}{k}$.
* `InformationTheory.logb_choose_le`: base-$2$ logarithmic upper bound.
* `InformationTheory.sub_logb_le_logb_choose`: base-$2$ logarithmic lower bound.
* `InformationTheory.abs_logb_choose_sub_mul_binEntropyBase2_le`: absolute error bound
  $\bigl|\log_2 \binom{n}{k} - n h_2(k/n)\bigr| \le \log_2(n + 1)$.
* `InformationTheory.pow_mul_one_sub_pow_le_two_rpow_neg_binEntropyBase2`: type probability bound
  $p^k (1 - p)^{n - k} \le 2^{-n h_2(k/n)}$.
* `InformationTheory.tendsto_div_logb_choose_of_tendsto`: asymptotic normalized log-binomial limit
  $\frac{1}{n}\log_2 \binom{n}{k_n} \to h_2(p)$.
* `InformationTheory.binomialTypes_benchmark_four_two`,
  `InformationTheory.binomialTypes_benchmark_four_zero`: concrete sharpness benchmarks at
  $(n, k) = (4, 2)$ and $(n, k) = (4, 0)$.

## References

* I. Csiszár, *The method of types*, IEEE Transactions on Information Theory (1998),
  doi:10.1109/18.720546.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9, Zbl 1140.94001.
* Brani Vidakovic, *Adjusted Kolmogorov Complexity of Binary Words with Empirical Entropy
  Normalization*, arXiv:2512.21193 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Topology
open Filter PaperLib.InformationTheory

namespace InformationTheory

section ExponentialBounds

private lemma sum_choose_mul_pow_one_sub (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  ring

/-- Every individual binomial term $\binom{n}{k} p^k (1 - p)^{n - k}$ with $k \le n$ and
$p \in [0, 1]$ is at most $1$. -/
theorem choose_mul_pow_le_one {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
  refine le_trans ?_ (sum_choose_mul_pow_one_sub n p).le
  refine Finset.single_le_sum (f := fun j ↦ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j))
    (fun j _ ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma pow_mul_one_sub_pow_eq_two_rpow_neg_binEntropyBase2 {n k : ℕ} (hk : k ≤ n)
    (hn : 0 < n) :
    ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) =
      (2 : ℝ) ^ (-((n : ℝ) * binEntropyBase2 ((k : ℝ) / n))) := by
  by_cases hk0 : k = 0
  · simp [hk0]
  by_cases hkn : k = n
  · have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    simp [hkn, div_self hn_ne]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hkn_lt : k < n := lt_of_le_of_ne hk hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_pos : (0 : ℝ) < (k : ℝ) / n := div_pos (Nat.cast_pos.mpr hk_pos) hn_pos
  have hq_lt1 : (k : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn_lt)
  have h1q_pos : 0 < 1 - (k : ℝ) / n := sub_pos.mpr hq_lt1
  have hprod_pos : 0 < ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) :=
    mul_pos (pow_pos hq_pos k) (pow_pos h1q_pos (n - k))
  have hlog :
      Real.logb 2 (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) =
        -((n : ℝ) * binEntropyBase2 ((k : ℝ) / n)) := by
    rw [Real.logb_mul (pow_pos hq_pos k).ne' (pow_pos h1q_pos (n - k)).ne',
      Real.logb_pow, Real.logb_pow, binEntropyBase2_eq_logb, Nat.cast_sub hk]
    field_simp [hn_pos.ne']
    ring
  rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hprod_pos, hlog]

/-- Method-of-types exponential upper bound on binomial coefficients: for $0 < n$ and $k \le n$,
$\binom{n}{k} \le 2^{n h_2(k/n)}$. -/
theorem choose_le_two_rpow_binEntropyBase2 {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k : ℝ) / n)) := by
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hq0 : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg k) hn_nonneg
  have hq1 : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hk) hn_nonneg
  have hle := choose_mul_pow_le_one hk hq0 hq1
  rw [mul_assoc, pow_mul_one_sub_pow_eq_two_rpow_neg_binEntropyBase2 hk hn] at hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k : ℝ) / n)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  rw [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, mul_one,
    one_mul] at hmul
  exact hmul

private lemma choose_mul_pow_step_lt {n k j : ℕ} (hk : k ≤ n) (hjk : j < k) :
    n.choose j * k ^ j * (n - k) ^ (n - j) ≤
      n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) := by
  have hjn : j < n := lt_of_lt_of_le hjk hk
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  have hchoose : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  have hcoeff : (j + 1) * (n - k) ≤ (n - j) * k := by
    zify [hk, hjn.le]
    nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos j)
  calc
    (j + 1) * (n.choose j * k ^ j * (n - k) ^ (n - j))
        = (j + 1) * (n.choose j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k))) := by
            rw [hsub, pow_succ]
    _ = ((j + 1) * (n - k)) * (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) := by ring
    _ ≤ ((n - j) * k) * (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) :=
          Nat.mul_le_mul_right _ hcoeff
    _ = ((n - j) * n.choose j) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) := by
          rw [pow_succ]; ring
    _ = (j + 1) * (n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1))) := by
          rw [← hchoose]; ring

private lemma choose_mul_pow_step_ge {n k j : ℕ} (hk : k ≤ n) (hkj : k ≤ j) (hjn : j < n) :
    n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) ≤
      n.choose j * k ^ j * (n - k) ^ (n - j) := by
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  have hchoose : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  have hcoeff : (n - j) * k ≤ (j + 1) * (n - k) := by
    zify [hk, hjn.le]
    nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos j)
  calc
    (j + 1) * (n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)))
        = ((j + 1) * n.choose (j + 1)) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) := by ring
    _ = ((n - j) * k) * (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) := by
          rw [hchoose, pow_succ]; ring
    _ ≤ ((j + 1) * (n - k)) * (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) :=
          Nat.mul_le_mul_right _ hcoeff
    _ = (j + 1) * (n.choose j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k))) := by ring
    _ = (j + 1) * (n.choose j * k ^ j * (n - k) ^ (n - j)) := by rw [← pow_succ, ← hsub]

private lemma choose_mul_pow_le_mode {n k j : ℕ} (hk : k ≤ n) (hjn : j ≤ n) :
    n.choose j * k ^ j * (n - k) ^ (n - j) ≤
      n.choose k * k ^ k * (n - k) ^ (n - k) := by
  let f : ℕ → ℕ := fun i ↦ n.choose i * k ^ i * (n - k) ^ (n - i)
  change f j ≤ f k
  rcases le_total j k with hjk | hkj
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
    have hinc : ∀ m, j + m ≤ k → f j ≤ f (j + m) := by
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ih =>
        intro hm
        have hm' : j + m < k := by omega
        exact (ih hm'.le).trans (choose_mul_pow_step_lt hk hm')
    simpa [hd] using hinc d hd.ge
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkj
    have hdec : ∀ m, k + m ≤ n → f (k + m) ≤ f k := by
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ih =>
        intro hm
        have hm' : k + m < n := by omega
        exact (choose_mul_pow_step_ge hk (Nat.le_add_right k m) hm').trans (ih hm'.le)
    simpa [hd] using hdec d (hd ▸ hjn)

/-- Method-of-types lower bound on binomial coefficients: for $0 < n$ and $k \le n$,
$2^{n h_2(k/n)} \le (n + 1)\binom{n}{k}$. -/
theorem two_rpow_binEntropyBase2_le_add_one_mul_choose {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k : ℝ) / n)) ≤ ((n : ℝ) + 1) * (n.choose k : ℝ) := by
  have hsum :
      ∑ j ∈ Finset.range (n + 1), n.choose j * k ^ j * (n - k) ^ (n - j) = n ^ n := by
    have h := (add_pow k (n - k) n).symm
    rw [Nat.add_sub_of_le hk] at h
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    simp only [Nat.cast_id]
    ring
  have hle_nat : n ^ n ≤ (n + 1) * (n.choose k * k ^ k * (n - k) ^ (n - k)) := by
    rw [← hsum]
    have hle_sum :
        ∑ j ∈ Finset.range (n + 1), n.choose j * k ^ j * (n - k) ^ (n - j) ≤
          ∑ _j ∈ Finset.range (n + 1), (n.choose k * k ^ k * (n - k) ^ (n - k)) :=
      Finset.sum_le_sum fun j hj ↦
        choose_mul_pow_le_mode hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hle_sum
  have hle_real :
      (n : ℝ) ^ n ≤
        ((n : ℝ) + 1) * ((n.choose k : ℝ) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
    exact_mod_cast hle_nat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
  have hdiv :
      1 ≤ ((n : ℝ) + 1) * (n.choose k : ℝ) *
        (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) := by
    have hpow_eq :
        ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) =
          ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) / (n : ℝ) ^ n := by
      have h1q : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
        rw [Nat.cast_sub hk]
        field_simp [hn_pos.ne']
      rw [h1q, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hk]
    have hstep := div_le_div_of_nonneg_right hle_real hnn_pos.le
    rw [div_self hnn_pos.ne'] at hstep
    refine hstep.trans_eq ?_
    rw [hpow_eq]
    ring
  rw [pow_mul_one_sub_pow_eq_two_rpow_neg_binEntropyBase2 hk hn] at hdiv
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k : ℝ) / n)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hdiv htwo_pos.le
  rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
    mul_one] at hmul
  exact hmul

end ExponentialBounds

section LogarithmicAndKLBounds

/-- Base-$2$ logarithmic upper bound on binomial coefficients: for $0 < n$ and $k \le n$,
$\log_2 \binom{n}{k} \le n h_2(k / n)$. -/
theorem logb_choose_le {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    Real.logb 2 (n.choose k : ℝ) ≤ (n : ℝ) * binEntropyBase2 ((k : ℝ) / n) := by
  have hpos : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos
    (choose_le_two_rpow_binEntropyBase2 hk hn)
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h

/-- Base-$2$ logarithmic lower bound on binomial coefficients: for $0 < n$ and $k \le n$,
$n h_2(k / n) - \log_2(n + 1) \le \log_2 \binom{n}{k}$. -/
theorem sub_logb_le_logb_choose {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    (n : ℝ) * binEntropyBase2 ((k : ℝ) / n) - Real.logb 2 ((n : ℝ) + 1) ≤
      Real.logb 2 (n.choose k : ℝ) := by
  have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * binEntropyBase2 ((k : ℝ) / n)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hrpow_pos
    (two_rpow_binEntropyBase2_le_add_one_mul_choose hk hn)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hch_ne : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
  rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_mul hn1_ne hch_ne] at h
  linarith

/-- Symmetric logarithmic approximation error for binomial types: for $0 < n$ and $k \le n$,
$\bigl|\log_2 \binom{n}{k} - n h_2(k / n)\bigr| \le \log_2(n + 1)$. -/
theorem abs_logb_choose_sub_mul_binEntropyBase2_le {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    |Real.logb 2 (n.choose k : ℝ) - (n : ℝ) * binEntropyBase2 ((k : ℝ) / n)| ≤
      Real.logb 2 ((n : ℝ) + 1) := by
  have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := Real.logb_nonneg (by norm_num) hn1_ge
  rw [abs_le]
  exact ⟨by linarith [sub_logb_le_logb_choose hk hn],
    by linarith [logb_choose_le hk hn]⟩

private lemma nat_mul_log_div_eq_sub {m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (m : ℝ) * Real.log (a / b) = Real.log (a ^ m) - Real.log (b ^ m) := by
  rw [Real.log_div ha.ne' hb.ne', Real.log_pow, Real.log_pow]
  ring

/-- Type-class likelihood upper bound: for $0 < n$, $k \le n$, and $p \in [0, 1]$,
$p^k (1 - p)^{n - k} \le 2^{-n h_2(k/n)}$, proved via nonnegativity of the binary KL divergence
`InformationTheory.discreteKLDiv_nonneg`. -/
theorem pow_mul_one_sub_pow_le_two_rpow_neg_binEntropyBase2 {n k : ℕ} (hk : k ≤ n) (hn : 0 < n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ k * (1 - p) ^ (n - k) ≤ (2 : ℝ) ^ (-((n : ℝ) * binEntropyBase2 ((k : ℝ) / n))) := by
  by_cases hzero : p ^ k * (1 - p) ^ (n - k) = 0
  · rw [hzero]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have hpk_ne : p ^ k ≠ 0 := left_ne_zero_of_mul hzero
  have h1pk_ne : (1 - p) ^ (n - k) ≠ 0 := right_ne_zero_of_mul hzero
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hlhs_pos : 0 < p ^ k * (1 - p) ^ (n - k) :=
    lt_of_le_of_ne (mul_nonneg (pow_nonneg hp0 k) (pow_nonneg h1p0 (n - k))) (Ne.symm hzero)
  let q : ℝ := (k : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg k) hn_pos.le
  have hq1 : q ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hk) hn_pos.le
  let u : Bool → ℝ := fun b ↦ if b then q else 1 - q
  let v : Bool → ℝ := fun b ↦ if b then p else 1 - p
  have hu0 : ∀ b, 0 ≤ u b := fun b ↦ by cases b <;> simp [u, hq0, sub_nonneg.mpr hq1]
  have hv0 : ∀ b, 0 ≤ v b := fun b ↦ by cases b <;> simp [v, hp0, h1p0]
  have hu1 : ∑ b, u b = 1 := by rw [Fintype.sum_bool]; simp [u]
  have hv1 : ∑ b, v b = 1 := by rw [Fintype.sum_bool]; simp [v]
  have hsupp : ∀ b, v b = 0 → u b = 0 := by
    intro b hb
    cases b with
    | true =>
      have hp_eq : p = 0 := hb
      have hk0 : k = 0 := by
        by_contra hkne
        exact hpk_ne (by rw [hp_eq, zero_pow hkne])
      simp [u, q, hk0]
    | false =>
      have h1p_eq : 1 - p = 0 := hb
      have hnk0 : n - k = 0 := by
        by_contra hne
        exact h1pk_ne (by rw [h1p_eq, zero_pow hne])
      have hkn : k = n := by omega
      simp [u, q, hkn, div_self hn_pos.ne']
  have hkl : 0 ≤ discreteKLDiv u v := discreteKLDiv_nonneg hu0 hv0 hu1 hv1 hsupp
  rw [discreteKLDiv_eq_sum, Fintype.sum_bool] at hkl
  have hmul : 0 ≤ (n : ℝ) * (u true * Real.log (u true / v true) +
      u false * Real.log (u false / v false)) := mul_nonneg hn_pos.le hkl
  have hk_mul : (n : ℝ) * u true = (k : ℝ) := by
    simp only [u, ↓reduceIte, q]
    field_simp [hn_pos.ne']
  have hnk_mul : (n : ℝ) * u false = ((n - k : ℕ) : ℝ) := by
    simp only [u, Bool.false_eq_true, ↓reduceIte, q]
    rw [Nat.cast_sub hk]
    field_simp [hn_pos.ne']
  have hterm1 : (k : ℝ) * Real.log (q / p) = Real.log (q ^ k) - Real.log (p ^ k) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hk_pos) hn_pos
      have hp_pos : 0 < p := lt_of_le_of_ne hp0 fun h ↦ hpk_ne (by rw [← h, zero_pow hk0])
      exact nat_mul_log_div_eq_sub hq_pos hp_pos
  have hterm2 : ((n - k : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p)) =
      Real.log ((1 - q) ^ (n - k)) - Real.log ((1 - p) ^ (n - k)) := by
    by_cases hnk0 : n - k = 0
    · rw [hnk0]; simp
    · have hkn : k < n := by omega
      have h1q_pos : 0 < 1 - q := sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn))
      have h1p_pos : 0 < 1 - p := lt_of_le_of_ne h1p0 fun h ↦ h1pk_ne (by rw [← h, zero_pow hnk0])
      exact nat_mul_log_div_eq_sub h1q_pos h1p_pos
  have hqpow_pos : 0 < q ^ k := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hn_pos) k
  have h1qpow_pos : 0 < (1 - q) ^ (n - k) := by
    by_cases hnk0 : n - k = 0
    · simp [hnk0]
    · have hkn : k < n := by omega
      exact pow_pos (sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn))) _
  have hlog_ineq :
      Real.log (p ^ k * (1 - p) ^ (n - k)) ≤ Real.log (q ^ k * (1 - q) ^ (n - k)) := by
    have h1 : (n : ℝ) * (u true * Real.log (u true / v true) +
        u false * Real.log (u false / v false)) =
        (k : ℝ) * Real.log (q / p) + ((n - k : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p)) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hk_mul, hnk_mul]
      rfl
    rw [h1, hterm1, hterm2] at hmul
    rw [Real.log_mul hpk_ne h1pk_ne, Real.log_mul hqpow_pos.ne' h1qpow_pos.ne']
    linarith
  have hrhs_pos : 0 < q ^ k * (1 - q) ^ (n - k) := mul_pos hqpow_pos h1qpow_pos
  have hle_q := (Real.log_le_log_iff hlhs_pos hrhs_pos).mp hlog_ineq
  exact hle_q.trans_eq (pow_mul_one_sub_pow_eq_two_rpow_neg_binEntropyBase2 hk hn)

end LogarithmicAndKLBounds

section Asymptotics

/-- Asymptotic logarithmic growth rate of binomial coefficients: if $k_n \le n$ and
$k_n / n \to p \in [0, 1]$ as $n \to \infty$, then
$\frac{1}{n}\log_2 \binom{n}{k_n} \to h_2(p)$. -/
theorem tendsto_div_logb_choose_of_tendsto {k : ℕ → ℕ} {p : ℝ} (hk : ∀ n, k n ≤ n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) Filter.atTop (nhds p)) :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n.choose (k n) : ℝ) / n) Filter.atTop
      (nhds (binEntropyBase2 p)) := by
  have hcont : Continuous binEntropyBase2 := by
    have hfn : binEntropyBase2 = fun x : ℝ ↦ Real.binEntropy x / Real.log 2 :=
      funext binEntropyBase2_def
    rw [hfn]
    exact Real.binEntropy_continuous.div_const (Real.log 2)
  have hmem : ∀ᶠ n : ℕ in Filter.atTop, (k n : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr (hk n)) (Nat.cast_nonneg _)⟩
  have h_ent : Filter.Tendsto (fun n : ℕ ↦ binEntropyBase2 ((k n : ℝ) / n)) Filter.atTop
      (nhds (binEntropyBase2 p)) :=
    ((hcont.continuousOn (s := Set.Icc (0 : ℝ) 1)).continuousWithinAt ⟨hp0, hp1⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, hmem⟩)
  have h_err :
      Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) + 1) / n) Filter.atTop (nhds 0) := by
    have hreal := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-1) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine hreal.congr fun n ↦ ?_
    simp only [Function.comp_def, pow_one, one_mul]
    ring_nf
  have hlow : ∀ᶠ n : ℕ in Filter.atTop,
      binEntropyBase2 ((k n : ℝ) / n) - Real.logb 2 ((n : ℝ) + 1) / n ≤
        Real.logb 2 (n.choose (k n) : ℝ) / n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsub := div_le_div_of_nonneg_right (sub_logb_le_logb_choose (hk n) hn) hn_pos.le
    refine le_trans (le_of_eq ?_) hsub
    rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
  have hupp : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (n.choose (k n) : ℝ) / n ≤ binEntropyBase2 ((k n : ℝ) / n) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle := div_le_div_of_nonneg_right (logb_choose_le (hk n) hn) hn_pos.le
    refine hle.trans_eq ?_
    rw [mul_div_cancel_left₀ _ hn_pos.ne']
  have hlow_lim : Filter.Tendsto
      (fun n : ℕ ↦ binEntropyBase2 ((k n : ℝ) / n) - Real.logb 2 ((n : ℝ) + 1) / n)
      Filter.atTop (nhds (binEntropyBase2 p)) := by
    simpa only [sub_zero] using h_ent.sub h_err
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim h_ent hlow hupp

end Asymptotics

section Benchmarks

/-- Concrete sharpness benchmark at $(n, k) = (4, 2)$ and $p = 1/2$:
$\binom{4}{2} = 6 \le 2^{4 h_2(2/4)} = 16 \le (4 + 1)\binom{4}{2} = 30$, with equality in the
type-likelihood bound at $p = 1/2$. -/
theorem binomialTypes_benchmark_four_two :
    ((4 : ℕ).choose 2 : ℝ) = 6 ∧
      (2 : ℝ) ^ ((4 : ℝ) * binEntropyBase2 ((2 : ℝ) / 4)) = 16 ∧
      ((4 : ℕ).choose 2 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) * binEntropyBase2 ((2 : ℝ) / 4)) ∧
      (2 : ℝ) ^ ((4 : ℝ) * binEntropyBase2 ((2 : ℝ) / 4)) ≤
        ((4 : ℝ) + 1) * ((4 : ℕ).choose 2 : ℝ) ∧
      (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ (4 - 2) =
        (2 : ℝ) ^ (-((4 : ℝ) * binEntropyBase2 ((2 : ℝ) / 4))) := by
  have hch : ((4 : ℕ).choose 2 : ℝ) = 6 := by
    rw [show (4 : ℕ).choose 2 = 6 by decide]
    norm_num
  have h24 : (2 : ℝ) / 4 = 2⁻¹ := by norm_num
  have hbin : binEntropyBase2 ((2 : ℝ) / 4) = 1 := by
    rw [h24, binEntropyBase2_def, Real.binEntropy_two_inv,
      div_self (Real.log_pos (by norm_num)).ne']
  have hpow : (2 : ℝ) ^ ((4 : ℝ) * binEntropyBase2 ((2 : ℝ) / 4)) = 16 := by
    rw [hbin, mul_one]
    norm_num
  have hneg : (2 : ℝ) ^ (-((4 : ℝ) * binEntropyBase2 ((2 : ℝ) / 4))) = 1 / 16 := by
    rw [hbin, mul_one, Real.rpow_neg (by norm_num)]
    norm_num
  refine ⟨hch, hpow, ?_, ?_, ?_⟩
  · rw [hch, hpow]; norm_num
  · rw [hch, hpow]; norm_num
  · rw [hneg]; norm_num

/-- Concrete boundary sharpness benchmark at $(n, k) = (4, 0)$ and $p = 0$: equality holds in
both the exponential and logarithmic binomial bounds as well as the type-likelihood bound. -/
theorem binomialTypes_benchmark_four_zero :
    ((4 : ℕ).choose 0 : ℝ) = (2 : ℝ) ^ ((4 : ℝ) * binEntropyBase2 ((0 : ℝ) / 4)) ∧
      Real.logb 2 ((4 : ℕ).choose 0 : ℝ) = (4 : ℝ) * binEntropyBase2 ((0 : ℝ) / 4) ∧
      (0 : ℝ) ^ 0 * (1 - 0 : ℝ) ^ (4 - 0) =
        (2 : ℝ) ^ (-((4 : ℝ) * binEntropyBase2 ((0 : ℝ) / 4))) := by
  simp

end Benchmarks

end InformationTheory

end
