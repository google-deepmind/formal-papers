/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssAbsSubspace
public import PaperLib.NumberTheory.DiophantineApproximation.EssExtHeights
public import PaperLib.NumberTheory.DiophantineApproximation.EssSmallHeight

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Explicit Cardinality and Regime-Combination Bounds for the Quantitative Subspace Theorem

This module proves the five elementary real/natural arithmetic bounds needed to assemble the
small-, medium-, and large-height subspace counts into the Evertse–Schlickewei–Schmidt bound
`Real.exp ((6 * n) ^ (3 * n) * (r + 1))`:

* `ess_inductive_factor_le`: absorbs the inductive factor into `(1 / 4) * (6n)^(3n) * (r + 1)`.
* `ess_small_height_card_le`: bounds the small-height count by `exp((3/4) * (6n)^(3n) * (r + 1))`.
* `ess_medium_height_card_le`: bounds the medium-height count by the same budget.
* `ess_large_height_card_le`: bounds the large-height count by the same budget.
* `ess_combine_regime_bounds`: combines the three regimes with the inductive factor.
-/

public noncomputable section

open Finset

namespace TauCeti

section AuxBounds

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) < 4 := by
    rw [← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2)]

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

private theorem log_three_le_two : Real.log 3 ≤ 2 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.add_one_le_exp (2 : ℝ)]

private theorem log_eight_le_three : Real.log 8 ≤ 3 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  rw [← Real.exp_natCast_mul] at h3; norm_num at h3; exact h3

private theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  rw [← Real.exp_natCast_mul] at h2; norm_num at h2; exact h2

private theorem real_log_le_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

private theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa [← Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) h1 k

private theorem one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ Real.exp (x * (k : ℝ)) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 := pow_le_pow_left₀ (by linarith) h1 k
  rw [← Real.exp_natCast_mul, mul_comm] at h2; exact h2

private theorem ceil_log_div_log_two_add_one_le {A X : ℝ} (hA : 0 < A) (hX : 0 ≤ X)
    (hAX : A ≤ Real.exp (Real.exp X)) :
    ((Nat.ceil (Real.log A / Real.log 2) + 1 : ℕ) : ℝ) ≤ Real.exp (X + 2) := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_half
  have hlogA : Real.log A ≤ Real.exp X := by
    simpa [Real.log_exp] using Real.log_le_log hA hAX
  have hdiv : Real.log A / Real.log 2 ≤ 2 * Real.exp X := by
    calc Real.log A / Real.log 2 ≤ Real.exp X / Real.log 2 :=
          div_le_div_of_nonneg_right hlogA hlog2_pos.le
      _ ≤ Real.exp X / (1 / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos X).le (by norm_num) log_two_gt_half.le
      _ = 2 * Real.exp X := by ring
  have hceil : ((Nat.ceil (Real.log A / Real.log 2) + 1 : ℕ) : ℝ) ≤ 4 * Real.exp X := by
    push_cast
    have hexp1 : 1 ≤ Real.exp X := Real.one_le_exp hX
    by_cases h0 : 0 ≤ Real.log A / Real.log 2
    · linarith [Nat.ceil_lt_add_one h0]
    · push Not at h0
      rw [Nat.ceil_eq_zero.mpr h0.le]; norm_num; linarith
  calc ((Nat.ceil (Real.log A / Real.log 2) + 1 : ℕ) : ℝ)
      ≤ 4 * Real.exp X := hceil
    _ ≤ Real.exp 2 * Real.exp X := mul_le_mul_of_nonneg_right four_le_exp_two (Real.exp_pos X).le
    _ = Real.exp (X + 2) := by rw [← Real.exp_add, add_comm]

private theorem choose_le_two_pow_sub_one {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) :
    n.choose p ≤ 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.choose_succ_succ, ← Nat.sum_range_choose m]
  have hsub : ({q, q + 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; omega
  have hsum := Finset.sum_le_sum_of_subset (f := fun k ↦ m.choose k) hsub
  rwa [Finset.sum_pair (by omega : q ≠ q + 1)] at hsum

private def essNub (n : ℕ) : ℝ := (2 : ℝ) ^ (n - 1)

private def essInvEps04 (n : ℕ) : ℝ :=
  384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2

private def essMub (n : ℕ) : ℝ :=
  1 + 72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 *
    (4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1))

private theorem two_le_essNub {n : ℕ} (hn : 2 ≤ n) : 2 ≤ essNub n := by
  rw [essNub]
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n - 1)

private theorem essNub_pos {n : ℕ} (hn : 2 ≤ n) : 0 < essNub n := by
  linarith [two_le_essNub hn]

private theorem essInvEps04_pos {n : ℕ} (hn : 2 ≤ n) : 0 < essInvEps04 n := by
  rw [essInvEps04]
  have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have h2 := essNub_pos hn
  positivity

private theorem essMub_pos {n : ℕ} (hn : 2 ≤ n) : 0 < essMub n := by
  rw [essMub]; have := essNub_pos hn; positivity

private theorem essMub_ge_mul_n {n : ℕ} (hn : 2 ≤ n) :
    41472 * (n : ℝ) ≤ essMub n := by
  rw [essMub]
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hnp1 : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have hN : (2 : ℝ) ≤ essNub n := two_le_essNub hn
  have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hn1
  have h2 : (9 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h3 : (16 : ℝ) ≤ (essNub n) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (essNub n) ^ 4 := pow_le_pow_left₀ (by norm_num) hN 4
  have h4 : 4 * (n : ℝ) ≤ 4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1) := by nlinarith
  have ha : 72 * (1 : ℝ) * 9 * 16 ≤
      72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 := by
    have hab : (1 : ℝ) * 9 ≤ ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul h1 h2 (by norm_num) (by positivity)
    have habc : (1 : ℝ) * 9 * 16 ≤
        ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 :=
      mul_le_mul hab h3 (by norm_num) (by positivity)
    linarith
  have h5 := mul_le_mul ha h4 (by positivity) (by positivity)
  linarith

private theorem essMub_ge_Nub_mul_invEps04 {n : ℕ} (hn : 2 ≤ n) :
    essNub n * essInvEps04 n ≤ essMub n := by
  rw [essMub, essInvEps04]
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hnp1 : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have hN : (2 : ℝ) ≤ essNub n := two_le_essNub hn
  have hfac : (384 : ℝ) ≤
      72 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * essNub n *
        (4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1)) := by
    have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hn1
    have h2 : (18 : ℝ) ≤ 4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1) := by nlinarith
    have ha : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) := by nlinarith
    have hb : (6 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * essNub n := by nlinarith
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hfac
    (show 0 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 3 by positivity)
  have heq1 : (384 : ℝ) * (((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 3) =
      essNub n * (384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2) := by ring
  have heq2 : 72 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * essNub n *
        (4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1)) *
        (((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 3) =
      72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 *
        (4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1)) := by ring
  linarith

private theorem essMub_ge_cubic_Nub {n : ℕ} (hn : 2 ≤ n) :
    1 + 7 * essNub n + 10 * (essNub n) ^ 3 ≤ essMub n := by
  rw [essMub]
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hnp1 : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have hN : (2 : ℝ) ≤ essNub n := two_le_essNub hn
  have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hn1
  have h2 : (9 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h3 : (18 : ℝ) ≤ 4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1) := by nlinarith
  have h4 : (essNub n) ^ 3 ≤ (essNub n) ^ 4 := by
    calc (essNub n) ^ 3 = (essNub n) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (essNub n) ^ 3 * essNub n := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (essNub n) ^ 4 := by ring
  have ha : 72 * (1 : ℝ) * 9 ≤
      72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hb : 72 * (1 : ℝ) * 9 * (essNub n) ^ 3 ≤
      72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 :=
    mul_le_mul ha h4 (by positivity) (by positivity)
  have h5 := mul_le_mul hb h3 (by norm_num) (by positivity)
  have h6 : 7 * essNub n ≤ 7 * (essNub n) ^ 3 := by nlinarith [sq_nonneg (essNub n)]
  linarith

private theorem essMub_ge_two_sq {n : ℕ} (hn : 2 ≤ n) :
    2 * (n : ℝ) ^ 2 ≤ essMub n := by
  rw [essMub]
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hN : (2 : ℝ) ≤ essNub n := two_le_essNub hn
  have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hn1
  have h2 : (16 : ℝ) ≤ (essNub n) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (essNub n) ^ 4 := pow_le_pow_left₀ (by norm_num) hN 4
  have h3 : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1) := by nlinarith
  have ha : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hb : (n : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 :=
    (le_mul_of_one_le_left (by positivity) h1).trans
      (mul_le_mul_of_nonneg_left ha (by positivity))
  have hbc : 72 * (n : ℝ) ^ 2 * 16 ≤
      72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 :=
    mul_le_mul (by linarith) h2 (by norm_num) (by positivity)
  have hc := mul_le_mul hbc h3 (by norm_num) (by positivity)
  linarith [sq_nonneg (n : ℝ)]

private theorem two_mul_le_two_pow_sub_one {n : ℕ} (hn : 4 ≤ n) :
    2 * n ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      rw [Nat.add_sub_cancel]
      nth_rw 1 [show k = (k - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega

/-- Master exponent inequality dominating both medium- and large-height regimes (`n ≥ 2`). -/
private theorem ess_master_exponent_le {n : ℕ} (hn : 2 ≤ n) :
    3 * essMub n + essInvEps04 n + (essNub n) ^ 2 + (n : ℝ) + 4 + 40 * (n : ℝ) ^ 2 ≤
      (3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) := by
  by_cases hn2 : n = 2
  · subst hn2; norm_num [essMub, essInvEps04, essNub]
  by_cases hn3 : n = 3
  · subst hn3; norm_num [essMub, essInvEps04, essNub]
  have hn4 : 4 ≤ n := by omega
  have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hN_ge_2n : 2 * (n : ℝ) ≤ essNub n := by
    rw [essNub]; exact_mod_cast two_mul_le_two_pow_sub_one hn4
  have hN2 : (2 : ℝ) ≤ essNub n := two_le_essNub hn
  have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hnp1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ essNub n := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlin : 4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1) ≤ 4 * (essNub n) ^ 2 := by
    have h1 : 4 * ((n : ℝ) + 1) ≤ 2 * (essNub n) ^ 2 := by nlinarith
    have h2 : essNub n * (essNub n + 1) ≤ 2 * (essNub n) ^ 2 := by nlinarith
    linarith
  have hM : essMub n ≤ 1153 * (n : ℝ) ^ 6 * (essNub n) ^ 6 := by
    rw [essMub]
    have h1 : ((n - 1 : ℕ) : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hnm1 4
    have h2 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have ha : 72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 ≤
        72 * (n : ℝ) ^ 4 * (4 * (n : ℝ) ^ 2) :=
      mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    have hb : 72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 ≤
        72 * (n : ℝ) ^ 4 * (4 * (n : ℝ) ^ 2) * (essNub n) ^ 4 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have h3 := mul_le_mul hb hlin (by positivity) (by positivity)
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 6 * (essNub n) ^ 6 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) (one_le_pow₀ hN1)
    have hrew : 72 * (n : ℝ) ^ 4 * (4 * (n : ℝ) ^ 2) * (essNub n) ^ 4 * (4 * (essNub n) ^ 2) =
        1152 * (n : ℝ) ^ 6 * (essNub n) ^ 6 := by ring
    linarith
  have hI : essInvEps04 n ≤ 768 * (n : ℝ) ^ 6 * (essNub n) ^ 6 := by
    rw [essInvEps04]
    have h1 : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnm1 2
    have h2 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by omega)
    have h3 : (essNub n) ^ 2 ≤ (essNub n) ^ 6 := pow_le_pow_right₀ hN1 (by omega)
    have ha := mul_le_mul h1 hnp1 (by positivity) (by positivity)
    have hb : 384 * (((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1)) * (essNub n) ^ 2 ≤
        384 * ((n : ℝ) ^ 2 * (2 * (n : ℝ))) * (essNub n) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : (n : ℝ) ^ 3 * (essNub n) ^ 2 ≤ (n : ℝ) ^ 6 * (essNub n) ^ 6 :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have hrew1 : 384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2 =
        384 * (((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1)) * (essNub n) ^ 2 := by ring
    have hrew2 : 384 * ((n : ℝ) ^ 2 * (2 * (n : ℝ))) * (essNub n) ^ 2 =
        768 * ((n : ℝ) ^ 3 * (essNub n) ^ 2) := by ring
    linarith
  have hrem : (essNub n) ^ 2 + (n : ℝ) + 4 + 40 * (n : ℝ) ^ 2 ≤
      46 * (n : ℝ) ^ 6 * (essNub n) ^ 6 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn1
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by
      simpa using pow_le_pow_right₀ hn1 (by omega : 1 ≤ 6)
    have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by omega)
    have h4 : (1 : ℝ) ≤ (essNub n) ^ 6 := one_le_pow₀ hN1
    have h5 : (essNub n) ^ 2 ≤ (essNub n) ^ 6 := pow_le_pow_right₀ hN1 (by omega)
    have ha : (essNub n) ^ 2 ≤ (n : ℝ) ^ 6 * (essNub n) ^ 6 :=
      h5.trans (le_mul_of_one_le_left (by positivity) h1)
    have hb : (n : ℝ) ≤ (n : ℝ) ^ 6 * (essNub n) ^ 6 :=
      h2.trans (le_mul_of_one_le_right (by positivity) h4)
    have hc : (4 : ℝ) ≤ 4 * ((n : ℝ) ^ 6 * (essNub n) ^ 6) := by
      have := one_le_mul_of_one_le_of_one_le h1 h4; linarith
    have hd : 40 * (n : ℝ) ^ 2 ≤ 40 * ((n : ℝ) ^ 6 * (essNub n) ^ 6) := by
      have := h3.trans (le_mul_of_one_le_right (by positivity) h4); linarith
    linarith
  have hN6 : (essNub n) ^ 6 ≤ (216 : ℝ) ^ (n - 1) := by
    rw [essNub, ← pow_mul, mul_comm, pow_mul]
    norm_num
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (64 : ℝ) ≤ 216) (n - 1)
  have hnpow : 4096 * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ (3 * n) := by
    have h1 : (4096 : ℝ) ≤ (n : ℝ) ^ (3 * n - 6) := by
      calc (4096 : ℝ) = 4 ^ 6 := by norm_num
        _ ≤ (n : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hn4r 6
        _ ≤ (n : ℝ) ^ (3 * n - 6) := pow_le_pow_right₀ hn1 (by omega)
    calc 4096 * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ (3 * n - 6) * (n : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n : ℝ) ^ (3 * n) := by rw [← pow_add, show 3 * n - 6 + 6 = 3 * n by omega]
  have hrhs : (3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) =
      162 * (216 : ℝ) ^ (n - 1) * (n : ℝ) ^ (3 * n) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_mul]
    have h216 : ((6 : ℝ) ^ 3) ^ n = 216 * (216 : ℝ) ^ (n - 1) := by
      rw [show (6 : ℝ) ^ 3 = 216 by norm_num]
      nth_rw 1 [show n = (n - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    rw [h216]; ring
  rw [hrhs]
  have hmain : 4273 * ((n : ℝ) ^ 6 * (essNub n) ^ 6) ≤
      162 * (216 : ℝ) ^ (n - 1) * (n : ℝ) ^ (3 * n) := by
    have h1 : (essNub n) ^ 6 * (4096 * (n : ℝ) ^ 6) ≤
        (216 : ℝ) ^ (n - 1) * (n : ℝ) ^ (3 * n) :=
      mul_le_mul hN6 hnpow (by positivity) (by positivity)
    nlinarith [show 0 ≤ (n : ℝ) ^ 6 * (essNub n) ^ 6 by positivity]
  linarith

/-- Shared bounds on `essAuxPolyEps0`, `essAuxPolyM`, `essAuxPolySigma` for `p ∈ Finset.Ico 1 n`. -/
private theorem ess_auxPoly_params_bounds {n p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n) :
    let N := n.choose p
    let W_tot : ℝ := (N : ℝ) * (2 * (n : ℝ) + 1)
    let B_box : ℝ := (n : ℝ) + 1
    let ε_gap : ℝ := 1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2)
    essAuxPolyKerr N W_tot B_box ≤ 3 * ((n : ℝ) + 1) * (N : ℝ) ∧
    4 / essAuxPolyEps0 N W_tot B_box ε_gap ≤ essInvEps04 n ∧
    (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) ≤ essMub n ∧
    1 / essAuxPolySigma N (n + 1) W_tot B_box ε_gap ≤
      Real.exp (Real.exp (essMub n + essInvEps04 n)) := by
  intro N W_tot B_box ε_gap
  have hN2 : 2 ≤ N := two_le_choose hp1 hpn
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le : (N : ℝ) ≤ essNub n := by
    rw [essNub]; exact_mod_cast choose_le_two_pow_sub_one hp1 hpn
  have hNub_pos : 0 < essNub n := essNub_pos hn
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hnm1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hε_pos : 0 < ε_gap := by positivity
  have hW_nn : 0 ≤ W_tot := by positivity
  have hB_nn : 0 ≤ B_box := by positivity
  have hKerr_ge1 : 1 ≤ essAuxPolyKerr N W_tot B_box := one_le_essAuxPolyKerr N hW_nn hB_nn
  have hKerr_le : essAuxPolyKerr N W_tot B_box ≤ 3 * ((n : ℝ) + 1) * (N : ℝ) := by
    rw [essAuxPolyKerr_def]; dsimp only [W_tot, B_box]
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith
  have heps0_eq : essAuxPolyEps0 N W_tot B_box ε_gap =
      ε_gap / (16 * (N : ℝ) * essAuxPolyKerr N W_tot B_box) := by
    rw [essAuxPolyEps0_def, min_eq_right]
    rw [div_le_one (by positivity)]
    have h1 : ε_gap ≤ 1 := by
      dsimp only [ε_gap]; rw [div_le_one (by positivity)]; nlinarith
    have h2 : (1 : ℝ) ≤ 16 * (N : ℝ) * essAuxPolyKerr N W_tot B_box := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    linarith
  have hinvEps0 : 4 / essAuxPolyEps0 N W_tot B_box ε_gap ≤ essInvEps04 n := by
    rw [heps0_eq, essInvEps04]
    have hrew : 4 / (ε_gap / (16 * (N : ℝ) * essAuxPolyKerr N W_tot B_box)) =
        128 * ((n - 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) * essAuxPolyKerr N W_tot B_box := by
      dsimp only [ε_gap]; field_simp; ring
    rw [hrew]
    calc 128 * ((n - 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) * essAuxPolyKerr N W_tot B_box
        ≤ 128 * ((n - 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) * (3 * ((n : ℝ) + 1) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hKerr_le (by positivity)
      _ = 384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (N : ℝ) ^ 2 := by ring
      _ ≤ 384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN_pos.le hN_le 2) (by positivity)
  have hM_le : (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) ≤ essMub n := by
    rw [essAuxPolyM_def]
    have hlog_fac : Real.log (4 * ((n + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * (N : ℝ)) ≤
        4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1) := by
      have hfac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have hlog_Nfac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
        calc Real.log (N.factorial : ℝ) ≤ Real.log ((N : ℝ) ^ N) :=
              Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos N)) hfac
          _ = (N : ℝ) * Real.log (N : ℝ) := Real.log_pow _ _
          _ ≤ (N : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left (real_log_le_self hN_pos) hN_pos.le
      rw [Real.log_mul (by positivity) hN_pos.ne',
        Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne', Nat.cast_add,
        Nat.cast_one]
      have h1 := real_log_le_self (show (0 : ℝ) < 4 * ((n : ℝ) + 1) by positivity)
      have h2 := real_log_le_self hN_pos
      have h3 : (N : ℝ) * (N : ℝ) + (N : ℝ) ≤ essNub n * (essNub n + 1) := by nlinarith
      linarith
    have hinv_eta : 1 / (2 * (essAuxPolyEta N W_tot B_box ε_gap) ^ 2) ≤
        72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 := by
      rw [essAuxPolyEta_def]
      have hrew : 1 / (2 * (ε_gap / (2 * (N : ℝ) * essAuxPolyKerr N W_tot B_box)) ^ 2) =
          8 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((N : ℝ) * essAuxPolyKerr N W_tot B_box) ^ 2 := by
        dsimp only [ε_gap]; field_simp; ring
      rw [hrew]
      have hNK : (N : ℝ) * essAuxPolyKerr N W_tot B_box ≤
          3 * ((n : ℝ) + 1) * (essNub n) ^ 2 := by
        calc (N : ℝ) * essAuxPolyKerr N W_tot B_box
            ≤ (N : ℝ) * (3 * ((n : ℝ) + 1) * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hKerr_le hN_pos.le
          _ = 3 * ((n : ℝ) + 1) * (N : ℝ) ^ 2 := by ring
          _ ≤ 3 * ((n : ℝ) + 1) * (essNub n) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN_pos.le hN_le 2) (by positivity)
      calc 8 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((N : ℝ) * essAuxPolyKerr N W_tot B_box) ^ 2
          ≤ 8 * ((n - 1 : ℕ) : ℝ) ^ 4 * (3 * ((n : ℝ) + 1) * (essNub n) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNK 2) (by positivity)
        _ = 72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 := by ring
    have harg_le : Real.log (4 * ((n + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * (N : ℝ)) /
          (2 * (essAuxPolyEta N W_tot B_box ε_gap) ^ 2) ≤
        essMub n - 1 := by
      have hlog_nn : 0 ≤ Real.log (4 * ((n + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * (N : ℝ)) :=
        Real.log_nonneg (by
          have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          have h2 : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
          have h3 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          have h12 : 4 * ((n + 1 : ℕ) : ℝ) ≤
              4 * ((n + 1 : ℕ) : ℝ) * (N.factorial : ℝ) :=
            le_mul_of_one_le_right (by positivity) h2
          nlinarith)
      have hm := mul_le_mul hlog_fac hinv_eta (by positivity) (by positivity)
      rw [div_eq_mul_one_div, essMub]; linarith
    have hM_ge1 : 1 ≤ essMub n := by
      rw [essMub]
      have hpos : 0 ≤ 72 * ((n - 1 : ℕ) : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 2 * (essNub n) ^ 4 *
          (4 * ((n : ℝ) + 1) + essNub n * (essNub n + 1)) := by positivity
      linarith
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le hM_ge1 ?_
    by_cases h0 : 0 ≤ Real.log (4 * ((n + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * (N : ℝ)) /
        (2 * (essAuxPolyEta N W_tot B_box ε_gap) ^ 2)
    · linarith [Nat.ceil_lt_add_one h0]
    · push Not at h0
      rw [Nat.ceil_eq_zero.mpr h0.le, Nat.cast_zero]; exact (essMub_pos hn).le
  have hinvSigma : 1 / essAuxPolySigma N (n + 1) W_tot B_box ε_gap ≤
      Real.exp (Real.exp (essMub n + essInvEps04 n)) := by
    have heps0_pos : 0 < essAuxPolyEps0 N W_tot B_box ε_gap :=
      essAuxPolyEps0_pos (by omega) hW_nn hB_nn hε_pos
    have hsig_eq : essAuxPolySigma N (n + 1) W_tot B_box ε_gap =
        (essAuxPolyEps0 N W_tot B_box ε_gap / 4) ^
          (2 ^ (essAuxPolyM N (n + 1) W_tot B_box ε_gap - 1)) := by
      rw [essAuxPolySigma_def, min_eq_right]
      have hbase : essAuxPolyEps0 N W_tot B_box ε_gap / 4 ≤ 1 / 2 := by
        linarith [essAuxPolyEps0_le_one N W_tot B_box ε_gap]
      calc (essAuxPolyEps0 N W_tot B_box ε_gap / 4) ^
              (2 ^ (essAuxPolyM N (n + 1) W_tot B_box ε_gap - 1))
          ≤ (essAuxPolyEps0 N W_tot B_box ε_gap / 4) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by linarith) Nat.one_le_two_pow
        _ ≤ 1 / 2 := by simpa using hbase
    rw [hsig_eq, one_div, ← inv_pow, inv_div]
    set m := essAuxPolyM N (n + 1) W_tot B_box ε_gap
    have hbase_le : 4 / essAuxPolyEps0 N W_tot B_box ε_gap ≤ Real.exp (essInvEps04 n) :=
      hinvEps0.trans (by linarith [Real.add_one_le_exp (essInvEps04 n)])
    have hpow_le : (4 / essAuxPolyEps0 N W_tot B_box ε_gap) ^ (2 ^ (m - 1)) ≤
        Real.exp ((2 ^ (m - 1) : ℕ) * essInvEps04 n) := by
      simpa [← Real.exp_natCast_mul] using pow_le_pow_left₀ (by positivity) hbase_le (2 ^ (m - 1))
    refine hpow_le.trans (Real.exp_le_exp.mpr ?_)
    have h2m : ((2 ^ (m - 1) : ℕ) : ℝ) ≤ Real.exp (essMub n) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      refine (two_pow_le_exp (m - 1)).trans (Real.exp_le_exp.mpr ?_)
      have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      exact hm1.trans hM_le
    have hI_exp : essInvEps04 n ≤ Real.exp (essInvEps04 n) := by
      linarith [Real.add_one_le_exp (essInvEps04 n)]
    calc ((2 ^ (m - 1) : ℕ) : ℝ) * essInvEps04 n
        ≤ Real.exp (essMub n) * Real.exp (essInvEps04 n) :=
          mul_le_mul h2m hI_exp (essInvEps04_pos hn).le (Real.exp_pos _).le
      _ = Real.exp (essMub n + essInvEps04 n) := (Real.exp_add _ _).symm
  exact ⟨hKerr_le, hinvEps0, hM_le, hinvSigma⟩

end AuxBounds

/-! ### Main Exported Arithmetic Bounds -/

/-- Absorbs the inductive proper-subspace factor into `(1 / 4) * (6 * n) ^ (3 * n) * (r + 1)`. -/
theorem ess_inductive_factor_le {n r : ℕ} (hn : 2 ≤ n) :
    Real.log 3 + ((n - 1 : ℕ) : ℝ) * Real.log 2 +
      2 * ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) * ((r : ℝ) + 1) ≤
      (1 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hlog_bd : Real.log 3 + ((n - 1 : ℕ) : ℝ) * Real.log 2 ≤
      ((n : ℝ) + 1) * ((r : ℝ) + 1) := by
    have h1 : Real.log 3 + ((n - 1 : ℕ) : ℝ) * Real.log 2 ≤ (n : ℝ) + 1 := by
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h2 := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg (α := ℝ) (n - 1))
      linarith [log_three_le_two]
    exact h1.trans (le_mul_of_one_le_right (by positivity) hr1)
  have hbase_le : ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) ≤
      ((6 * n : ℕ) : ℝ) ^ (3 * (n - 1)) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 6 (Nat.sub_le n 1)) _
  have h12 : (12 : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 ≤ 6 * n)
  have h1_6n : (1 : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by linarith
  have hpow_ge : ((n : ℝ) + 1) ≤ ((6 * n : ℕ) : ℝ) ^ (3 * (n - 1)) := by
    have h1 : (n : ℝ) + 1 ≤ ((6 * n : ℕ) : ℝ) := by
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact h1.trans (by simpa using pow_le_pow_right₀ h1_6n (by omega : 1 ≤ 3 * (n - 1)))
  have hsplit : ((6 * n : ℕ) : ℝ) ^ (3 * n) =
      ((6 * n : ℕ) : ℝ) ^ (3 * (n - 1)) * ((6 * n : ℕ) : ℝ) ^ 3 := by
    rw [← pow_add, show 3 * (n - 1) + 3 = 3 * n by omega]
  have hcube : (12 : ℝ) ≤ (1 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ 3 := by
    have h1 : (1728 : ℝ) ≤ ((6 * n : ℕ) : ℝ) ^ 3 := by
      calc (1728 : ℝ) = 12 ^ 3 := by norm_num
        _ ≤ ((6 * n : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h12 3
    linarith
  have hcoeff : ((n : ℝ) + 1) + 2 * ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) ≤
      (1 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) := by
    rw [hsplit]
    have h3 : ((n : ℝ) + 1) + 2 * ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) ≤
        3 * ((6 * n : ℕ) : ℝ) ^ (3 * (n - 1)) := by linarith
    have h4 : 3 * ((6 * n : ℕ) : ℝ) ^ (3 * (n - 1)) ≤
        ((6 * n : ℕ) : ℝ) ^ (3 * (n - 1)) * ((1 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ 3) := by
      nlinarith [show 0 ≤ ((6 * n : ℕ) : ℝ) ^ (3 * (n - 1)) by positivity]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ (r : ℝ) + 1 by positivity)
  linarith

/-- Small-height subspace count bound: `≤ Real.exp ((3 / 4) * (6 * n) ^ (3 * n) * (r + 1))`. -/
theorem ess_small_height_card_le {n r : ℕ} (hn : 2 ≤ n) :
    (essSmallN n : ℝ) ^ 2 * (essSmallQ n : ℝ) *
      (1 + 2 * (2 * (n : ℝ) ^ 3) / essSmallDelta n) ^ (r + 1) ≤
      Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
  set N := essSmallN n
  set Q := essSmallQ n
  have hN_ge6 : 6 ≤ N := by
    rw [show N = (n + 1).factorial from essSmallN_def n]
    exact (show (3 : ℕ).factorial = 6 by decide) ▸ Nat.factorial_le (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast essSmallN_pos n
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast essSmallQ_pos n
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast essSmallQ_pos n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hball : 1 + 2 * (2 * (n : ℝ) ^ 3) / essSmallDelta n ≤
      33 * (n : ℝ) ^ 4 * (N : ℝ) ^ 3 * (Q : ℝ) := by
    rw [essSmallDelta_def]
    have hrew : 2 * (2 * (n : ℝ) ^ 3) /
          (1 / (2 * (n : ℝ) * (N : ℝ) * ((N : ℝ) + 1) * (1 + (N : ℝ) * (Q : ℝ)))) =
        8 * (n : ℝ) ^ 4 * (N : ℝ) * ((N : ℝ) + 1) * (1 + (N : ℝ) * (Q : ℝ)) := by
      field_simp; ring
    rw [hrew]
    have h1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have h2 : 1 + (N : ℝ) * (Q : ℝ) ≤ 2 * ((N : ℝ) * (Q : ℝ)) := by nlinarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 4 * (N : ℝ) ^ 3 * (Q : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) (one_le_pow₀ hN1)) hQ1
    have ha : 8 * (n : ℝ) ^ 4 * (N : ℝ) * ((N : ℝ) + 1) ≤
        8 * (n : ℝ) ^ 4 * (N : ℝ) * (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 := mul_le_mul ha h2 (by positivity) (by positivity)
    linarith [show 8 * (n : ℝ) ^ 4 * (N : ℝ) * (2 * (N : ℝ)) * (2 * ((N : ℝ) * (Q : ℝ))) =
      32 * (n : ℝ) ^ 4 * (N : ℝ) ^ 3 * (Q : ℝ) by ring]
  have hsingle : 33 * (n : ℝ) ^ 4 * (N : ℝ) ^ 5 * (Q : ℝ) ^ 2 ≤
      Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n)) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ N := by
      rw [show Q = N.factorial from essSmallQ_def n]; exact_mod_cast Nat.factorial_le_pow N
    have hlogQ : Real.log (Q : ℝ) ≤ (N : ℝ) ^ 2 := by
      calc Real.log (Q : ℝ) ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log hQ_pos hQ_le
        _ = (N : ℝ) * Real.log (N : ℝ) := Real.log_pow _ _
        _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left (real_log_le_self hN_pos) hN_pos.le
        _ = (N : ℝ) ^ 2 := (sq _).symm
    have hlog_lhs : Real.log (33 * (n : ℝ) ^ 4 * (N : ℝ) ^ 5 * (Q : ℝ) ^ 2) ≤
        33 * (n : ℝ) ^ 4 + 3 * (N : ℝ) ^ 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have h1 := real_log_le_self (show (0 : ℝ) < 33 * (n : ℝ) ^ 4 by positivity)
      have h2 := real_log_le_self hN_pos
      have hN6r : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge6
      push_cast; nlinarith
    have hN_pow : (N : ℝ) ≤ (2 * (n : ℝ)) ^ (n + 1) := by
      rw [show N = (n + 1).factorial from essSmallN_def n]
      have hnp1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
      calc ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
            exact_mod_cast Nat.factorial_le_pow (n + 1)
        _ ≤ (2 * (n : ℝ)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hnp1 (n + 1)
    have hNsq : (N : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ n * (n : ℝ) ^ (3 * n) := by
      have h2pow : (2 : ℝ) ^ (2 * n + 2) = 4 * (4 : ℝ) ^ n := by
        rw [pow_add, pow_mul]; norm_num; ring
      calc (N : ℝ) ^ 2 ≤ ((2 * (n : ℝ)) ^ (n + 1)) ^ 2 :=
            pow_le_pow_left₀ hN_pos.le hN_pow 2
        _ = (2 * (n : ℝ)) ^ (2 * n + 2) := by rw [← pow_mul]; congr 1; omega
        _ = (2 : ℝ) ^ (2 * n + 2) * (n : ℝ) ^ (2 * n + 2) := mul_pow _ _ _
        _ = 4 * (4 : ℝ) ^ n * (n : ℝ) ^ (2 * n + 2) := by rw [h2pow]
        _ ≤ 4 * (4 : ℝ) ^ n * (n : ℝ) ^ (3 * n) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) (by positivity)
    have hn4_le : (n : ℝ) ^ 4 ≤ (4 : ℝ) ^ n * (n : ℝ) ^ (3 * n) :=
      (pow_le_pow_right₀ hn1 (by omega : 4 ≤ 3 * n)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    have h54 : (45 : ℝ) ≤ (3 / 4 : ℝ) * (54 : ℝ) ^ n := by
      have h1 : (54 : ℝ) ^ 2 ≤ (54 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at h1; linarith
    have hrhs_eq : (3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) =
        ((3 / 4 : ℝ) * (54 : ℝ) ^ n) * ((4 : ℝ) ^ n * (n : ℝ) ^ (3 * n)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_mul, show (6 : ℝ) ^ 3 = 54 * 4 by norm_num,
        mul_pow]; ring
    rw [hrhs_eq]
    have h45 : 33 * (n : ℝ) ^ 4 + 3 * (N : ℝ) ^ 2 ≤
        45 * ((4 : ℝ) ^ n * (n : ℝ) ^ (3 * n)) := by linarith
    exact hlog_lhs.trans (h45.trans (mul_le_mul_of_nonneg_right h54 (by positivity)))
  have hN2Q1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (Q : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) hQ1
  calc (N : ℝ) ^ 2 * (Q : ℝ) * (1 + 2 * (2 * (n : ℝ) ^ 3) / essSmallDelta n) ^ (r + 1)
      ≤ ((N : ℝ) ^ 2 * (Q : ℝ)) ^ (r + 1) *
          (33 * (n : ℝ) ^ 4 * (N : ℝ) ^ 3 * (Q : ℝ)) ^ (r + 1) :=
        mul_le_mul (le_self_pow₀ hN2Q1 (Nat.succ_ne_zero r))
          (pow_le_pow_left₀ (by have := essSmallDelta_pos hn; positivity) hball _)
          (by have := essSmallDelta_pos hn; positivity) (by positivity)
    _ = (33 * (n : ℝ) ^ 4 * (N : ℝ) ^ 5 * (Q : ℝ) ^ 2) ^ (r + 1) := by
        rw [← mul_pow]; ring_nf
    _ ≤ (Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n))) ^ (r + 1) :=
        pow_le_pow_left₀ (by positivity) hsingle _
    _ = Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
        rw [← Real.exp_natCast_mul]; push_cast; ring_nf

/-- Medium-height subspace count bound: `≤ Real.exp ((3 / 4) * (6 * n) ^ (3 * n) * (r + 1))`. -/
theorem ess_medium_height_card_le {n r : ℕ} (hn : 2 ≤ n) :
    let R1 : ℝ := essExtThreshold n + 2 * (n : ℝ) ^ 3 +
      ∑ p ∈ Finset.Ico 1 n,
        essAuxPolyLogQ0 (n.choose p) (n + 1) 1 ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
          ((n : ℝ) + 1) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2))
          (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * n.choose p : ℕ) : ℝ)))
    ((Nat.ceil (Real.log (2 * (n : ℝ) * R1) / Real.log 2) + 1 : ℕ) : ℝ) *
      (1 + 8 * (n : ℝ) ^ 2) ^ (r + 1) ≤
      Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
  intro R1
  set M := essMub n
  set I := essInvEps04 n
  have hM_pos : 0 < M := essMub_pos hn
  have hI_pos : 0 < I := essInvEps04_pos hn
  have hX_nn : 0 ≤ M + I + 4 := by positivity
  have hterm_le : ∀ p ∈ Finset.Ico 1 n,
      essAuxPolyLogQ0 (n.choose p) (n + 1) 1 ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
        ((n : ℝ) + 1) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2))
        (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * n.choose p : ℕ) : ℝ))) ≤
      Real.exp (Real.exp (M + I + 3)) := fun p hp ↦ by
    have hp1 : 1 ≤ p := (Finset.mem_Ico.mp hp).1
    have hpn : p < n := (Finset.mem_Ico.mp hp).2
    set N := n.choose p
    set W_tot : ℝ := (N : ℝ) * (2 * (n : ℝ) + 1)
    set B_box : ℝ := (n : ℝ) + 1
    set ε_gap : ℝ := 1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2)
    set c_lo : ℝ := 1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * N : ℕ) : ℝ))
    have hN2 : 2 ≤ N := two_le_choose hp1 hpn
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_le : (N : ℝ) ≤ essNub n := by
      rw [essNub]; exact_mod_cast choose_le_two_pow_sub_one hp1 hpn
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hε_pos : 0 < ε_gap := by positivity
    have hpar := ess_auxPoly_params_bounds hn hp1 hpn
    rw [essAuxPolyLogQ0_def]
    refine max_le (Real.one_le_exp (Real.exp_pos _).le) (max_le ?_ ?_)
    · -- First branch: `(2 * N / (σ * c_lo)) * (2 * log (2^N * N * 1) + 4 * m)`.
      have hsig_pos : 0 < essAuxPolySigma N (n + 1) W_tot B_box ε_gap :=
        essAuxPolySigma_pos (by omega) (by positivity) (by positivity) hε_pos
      have hpref : 2 * (N : ℝ) / (essAuxPolySigma N (n + 1) W_tot B_box ε_gap * c_lo) ≤
          I * (1 / essAuxPolySigma N (n + 1) W_tot B_box ε_gap) := by
        have hrew : 2 * (N : ℝ) / (essAuxPolySigma N (n + 1) W_tot B_box ε_gap * c_lo) =
            (4 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (N : ℝ) ^ 2) *
              (1 / essAuxPolySigma N (n + 1) W_tot B_box ε_gap) := by
          dsimp only [c_lo]; push_cast; field_simp [hsig_pos.ne']; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsq := pow_le_pow_left₀ hN_pos.le hN_le 2
        calc 4 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (N : ℝ) ^ 2
            ≤ 4 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ ≤ 384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2 := by
              have hnn : 0 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2 := by
                positivity
              linarith
      have hbrack : 2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (1 : ℕ)) +
          4 * (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) ≤ 5 * M := by
        rw [Nat.cast_one, mul_one, Real.log_mul (by positivity) hN_pos.ne', Real.log_pow]
        have h1 := mul_le_mul_of_nonneg_left log_two_le_one hN_pos.le
        have h2 := real_log_le_self hN_pos
        have h3 : 4 * essNub n ≤ M := by
          have hc : 1 + 7 * essNub n + 10 * (essNub n) ^ 3 ≤ M := essMub_ge_cubic_Nub hn
          linarith [pow_nonneg (essNub_pos hn).le 3, two_le_essNub hn]
        have hM_bd : (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) ≤ M := hpar.2.2.1
        linarith
      have hfac_exp : 5 * M * I ≤ Real.exp (Real.exp (M + I + 2)) := by
        have h5 : (5 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : (2.71 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
          rw [← Real.exp_natCast_mul] at h2; norm_num at h2; linarith
        have hM_exp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
        have hI_exp : I ≤ Real.exp I := by linarith [Real.add_one_le_exp I]
        have h1 : 5 * M * I ≤ Real.exp (M + I + 2) := by
          calc 5 * M * I ≤ Real.exp 2 * Real.exp M * Real.exp I :=
                mul_le_mul (mul_le_mul h5 hM_exp hM_pos.le (by positivity)) hI_exp hI_pos.le
                  (by positivity)
            _ = Real.exp (M + I + 2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        exact h1.trans (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (M + I + 2)]))
      calc 2 * (N : ℝ) / (essAuxPolySigma N (n + 1) W_tot B_box ε_gap * c_lo) *
              (2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (1 : ℕ)) +
                4 * (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ))
          ≤ (I * (1 / essAuxPolySigma N (n + 1) W_tot B_box ε_gap)) * (5 * M) :=
            mul_le_mul hpref hbrack (by
              have : 1 ≤ (2 : ℝ) ^ N * (N : ℝ) * (1 : ℕ) := by
                rw [Nat.cast_one, mul_one]
                exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
                  (by exact_mod_cast (by omega : 1 ≤ N))
              have := Real.log_nonneg this; positivity) (by positivity)
        _ = (5 * M * I) * (1 / essAuxPolySigma N (n + 1) W_tot B_box ε_gap) := by ring
        _ ≤ Real.exp (Real.exp (M + I + 2)) * Real.exp (Real.exp (M + I)) :=
            mul_le_mul hfac_exp hpar.2.2.2 (by positivity) (Real.exp_pos _).le
        _ ≤ Real.exp (Real.exp (M + I + 2)) * Real.exp (Real.exp (M + I + 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith)))
              (Real.exp_pos _).le
        _ = Real.exp (2 * Real.exp (M + I + 2)) := by rw [← Real.exp_add, two_mul]
        _ ≤ Real.exp (Real.exp (M + I + 3)) := Real.exp_le_exp.mpr (by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc 2 * Real.exp (M + I + 2) ≤ Real.exp 1 * Real.exp (M + I + 2) :=
                  mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
              _ = Real.exp (M + I + 3) := by rw [← Real.exp_add]; ring_nf)
    · -- Second branch: `(16 * N / (m * ε_gap)) * log (essAuxPolyTailConst ...)`.
      have heps0_pos : 0 < essAuxPolyEps0 N W_tot B_box ε_gap :=
        essAuxPolyEps0_pos (by omega) (by positivity) (by positivity) hε_pos
      have hm1 : (1 : ℝ) ≤ (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) := by
        exact_mod_cast essAuxPolyM_pos N (n + 1) W_tot B_box ε_gap
      have hpref : 16 * (N : ℝ) /
          ((essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) * ε_gap) ≤ I := by
        have h1 : 16 * (N : ℝ) / ((essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) * ε_gap) ≤
            16 * (N : ℝ) / (1 * ε_gap) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hm1 hε_pos.le)
        refine h1.trans ?_
        have hrew : 16 * (N : ℝ) / (1 * ε_gap) = 32 * ((n - 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) := by
          dsimp only [ε_gap]; field_simp; ring
        rw [hrew]
        change 32 * ((n - 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ≤
          384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2
        have hN_sq : (N : ℝ) ≤ (essNub n) ^ 2 := by nlinarith [two_le_essNub hn]
        have hnp1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        nlinarith [show 0 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * (essNub n) ^ 2 by positivity]
      have hlog_tail : Real.log (essAuxPolyTailConst N 1 W_tot B_box ε_gap) ≤ M + I := by
        rw [essAuxPolyTailConst_def]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by norm_num),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div (by positivity) heps0_pos.ne',
          Real.log_pow, Real.log_pow, Nat.cast_one, Real.log_one]
        have hinv_pos : 0 < 1 / essAuxPolyEps0 N W_tot B_box ε_gap := by positivity
        have h7 : -Real.log (essAuxPolyEps0 N W_tot B_box ε_gap) ≤ I := by
          have h4_raw : 4 / essAuxPolyEps0 N W_tot B_box ε_gap ≤ I := hpar.2.1
          have h4 : 1 / essAuxPolyEps0 N W_tot B_box ε_gap ≤ I :=
            (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) heps0_pos.le).trans h4_raw
          have hlog := (real_log_le_self hinv_pos).trans h4
          rwa [one_div, Real.log_inv] at hlog
        have h2 : Real.log ((10 * N : ℕ) : ℝ) ≤ 10 * (N : ℝ) := by
          push_cast; exact real_log_le_self (by positivity)
        have h3 : ((N ^ 2 : ℕ) : ℝ) * Real.log ((10 * N : ℕ) : ℝ) ≤
            10 * (essNub n) ^ 3 := by
          rw [Nat.cast_pow]
          calc (N : ℝ) ^ 2 * Real.log ((10 * N : ℕ) : ℝ)
              ≤ (N : ℝ) ^ 2 * (10 * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 10 * (N : ℝ) ^ 3 := by ring
            _ ≤ 10 * (essNub n) ^ 3 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN_pos.le hN_le 3) (by norm_num)
        have h4 : Real.log (N : ℝ) ≤ essNub n := (real_log_le_self hN_pos).trans hN_le
        have h5 : (N : ℝ) * Real.log 8 ≤ 3 * essNub n := by
          calc (N : ℝ) * Real.log 8 ≤ (N : ℝ) * 3 :=
                mul_le_mul_of_nonneg_left log_eight_le_three hN_pos.le
            _ ≤ 3 * essNub n := by linarith
        have h6 : 1 + 7 * essNub n + 10 * (essNub n) ^ 3 ≤ M := essMub_ge_cubic_Nub hn
        push_cast at h3 ⊢
        linarith [log_two_le_one]
      have htail_nn : 0 ≤ Real.log (essAuxPolyTailConst N 1 W_tot B_box ε_gap) :=
        Real.log_nonneg
          (one_le_essAuxPolyTailConst hN2 le_rfl (by positivity) (by positivity) hε_pos)
      calc 16 * (N : ℝ) / ((essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) * ε_gap) *
              Real.log (essAuxPolyTailConst N 1 W_tot B_box ε_gap)
          ≤ I * (M + I) := mul_le_mul hpref hlog_tail htail_nn hI_pos.le
        _ ≤ Real.exp I * Real.exp (M + I) :=
            mul_le_mul (by linarith [Real.add_one_le_exp I])
              (by linarith [Real.add_one_le_exp (M + I)]) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (M + 2 * I) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (Real.exp (M + I + 3)) := Real.exp_le_exp.mpr (by
            have h1 : M + 2 * I ≤ 2 * (M + I) := by linarith
            have h2 : 2 * (M + I) ≤ Real.exp 1 * Real.exp (M + I) :=
              mul_le_mul (by linarith [Real.add_one_le_exp (1 : ℝ)])
                (by linarith [Real.add_one_le_exp (M + I)]) (by positivity) (Real.exp_pos _).le
            rw [← Real.exp_add] at h2
            exact h1.trans (h2.trans (Real.exp_le_exp.mpr (by linarith))))
  have hhead_le : essExtThreshold n + 2 * (n : ℝ) ^ 3 ≤ Real.exp (Real.exp (M + I + 3)) := by
    rw [essExtThreshold_def]
    have h1 : 1024 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n + 2 * (n : ℝ) ^ 3 ≤
        1026 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have ha : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by omega)
      have hb : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 * (4 : ℝ) ^ n :=
        ha.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
      linarith
    have h2 : 1026 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n ≤ Real.exp M := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [log_two_le_one]
      have ha := real_log_le_self (by norm_num : (0 : ℝ) < 1026)
      have hb := real_log_le_self (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n))
      have hc : 41472 * (n : ℝ) ≤ M := essMub_ge_mul_n hn
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    exact h1.trans (h2.trans (Real.exp_le_exp.mpr (by
      linarith [Real.add_one_le_exp (M + I + 3)])))
  have hR1_le : R1 ≤ (n : ℝ) * Real.exp (Real.exp (M + I + 3)) := by
    dsimp only [R1]
    have hsum := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hn_eq : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : 1 + (n - 1) = n)
    linarith [show (1 : ℝ) * Real.exp (Real.exp (M + I + 3)) +
      ((n - 1 : ℕ) : ℝ) * Real.exp (Real.exp (M + I + 3)) =
      (n : ℝ) * Real.exp (Real.exp (M + I + 3)) by rw [← add_mul, hn_eq]]
  have h2nR1_pos : 0 < 2 * (n : ℝ) * R1 := by
    have hR1_pos : 0 < R1 := by
      dsimp only [R1]; rw [essExtThreshold_def]
      have hsum_nn : 0 ≤ ∑ p ∈ Finset.Ico 1 n,
          essAuxPolyLogQ0 (n.choose p) (n + 1) 1 ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
            ((n : ℝ) + 1) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2))
            (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * n.choose p : ℕ) : ℝ))) :=
        Finset.sum_nonneg fun p _ ↦ le_trans zero_le_one (one_le_essAuxPolyLogQ0 ..)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have h2nR1_le : 2 * (n : ℝ) * R1 ≤ Real.exp (Real.exp (M + I + 4)) := by
    have h2nsq : 2 * (n : ℝ) ^ 2 ≤ Real.exp (Real.exp (M + I + 3)) :=
      (essMub_ge_two_sq hn).trans ((by linarith [Real.add_one_le_exp M] : M ≤ Real.exp M).trans
        (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (M + I + 3)])))
    calc 2 * (n : ℝ) * R1 ≤ 2 * (n : ℝ) * ((n : ℝ) * Real.exp (Real.exp (M + I + 3))) :=
          mul_le_mul_of_nonneg_left hR1_le (by positivity)
      _ = (2 * (n : ℝ) ^ 2) * Real.exp (Real.exp (M + I + 3)) := by ring
      _ ≤ Real.exp (Real.exp (M + I + 3)) * Real.exp (Real.exp (M + I + 3)) :=
          mul_le_mul_of_nonneg_right h2nsq (Real.exp_pos _).le
      _ = Real.exp (2 * Real.exp (M + I + 3)) := by rw [← Real.exp_add, two_mul]
      _ ≤ Real.exp (Real.exp (M + I + 4)) := Real.exp_le_exp.mpr (by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc 2 * Real.exp (M + I + 3) ≤ Real.exp 1 * Real.exp (M + I + 3) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = Real.exp (M + I + 4) := by rw [← Real.exp_add]; ring_nf)
  have hceil := ceil_log_div_log_two_add_one_le h2nR1_pos hX_nn h2nR1_le
  have hpow := one_add_pow_le_exp (show 0 ≤ 8 * (n : ℝ) ^ 2 by positivity) (r + 1)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hexp_le : M + I + 6 + 8 * (n : ℝ) ^ 2 ≤
      (3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) := by
    have hmaster := ess_master_exponent_le hn
    have hN2 := two_le_essNub hn
    have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc ((Nat.ceil (Real.log (2 * (n : ℝ) * R1) / Real.log 2) + 1 : ℕ) : ℝ) *
          (1 + 8 * (n : ℝ) ^ 2) ^ (r + 1)
      ≤ Real.exp (M + I + 4 + 2) * Real.exp (8 * (n : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ)) :=
        mul_le_mul hceil hpow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (M + I + 6 + 8 * (n : ℝ) ^ 2 * ((r : ℝ) + 1)) := by
        rw [← Real.exp_add]; push_cast; ring_nf
    _ ≤ Real.exp ((M + I + 6 + 8 * (n : ℝ) ^ 2) * ((r : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_le (by positivity))

/-- Large-height subspace count bound: `≤ Real.exp ((3 / 4) * (6 * n) ^ (3 * n) * (r + 1))`. -/
theorem ess_large_height_card_le {n r : ℕ} (hn : 2 ≤ n) :
    (1 + 32 * (n : ℝ) ^ 2) ^ (r + 1) *
      (∑ p ∈ Finset.Ico 1 n,
        ((2 : ℝ) ^ ((n + 1) * n.choose p) +
          ((Nat.floor (2 * ((n : ℝ) + 1) /
            essAuxPolyDeltaCube (n.choose p) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2))) + 1 : ℕ) : ℝ) ^
              (n.choose p - 1) *
          (essAuxPolyTotalM (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
            ((n : ℝ) + 1) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2)) : ℝ) *
          ((Nat.ceil (Real.log (8 * (n : ℝ) /
            essAuxPolySigma (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
              ((n : ℝ) + 1) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2))) /
              Real.log 2) + 1 : ℕ) : ℝ) *
          (1 + 8 * (n : ℝ) ^ 2) ^ (r + 1))) ≤
      Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
  set M := essMub n
  set I := essInvEps04 n
  have hM_pos : 0 < M := essMub_pos hn
  have hI_pos : 0 < I := essInvEps04_pos hn
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hp_bound : ∀ p ∈ Finset.Ico 1 n,
      (2 : ℝ) ^ ((n + 1) * n.choose p) +
        ((Nat.floor (2 * ((n : ℝ) + 1) /
          essAuxPolyDeltaCube (n.choose p) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2))) + 1 : ℕ) : ℝ) ^
            (n.choose p - 1) *
        (essAuxPolyTotalM (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
          ((n : ℝ) + 1) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2)) : ℝ) *
        ((Nat.ceil (Real.log (8 * (n : ℝ) /
          essAuxPolySigma (n.choose p) (n + 1) ((n.choose p : ℝ) * (2 * (n : ℝ) + 1))
            ((n : ℝ) + 1) (1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2))) / Real.log 2) + 1 : ℕ) : ℝ) *
        (1 + 8 * (n : ℝ) ^ 2) ^ (r + 1) ≤
      Real.exp ((3 * M + I + (essNub n) ^ 2 + 4 + 8 * (n : ℝ) ^ 2) * ((r : ℝ) + 1)) := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Ico.mp hp).1
    have hpn : p < n := (Finset.mem_Ico.mp hp).2
    set N := n.choose p
    set W_tot : ℝ := (N : ℝ) * (2 * (n : ℝ) + 1)
    set B_box : ℝ := (n : ℝ) + 1
    set ε_gap : ℝ := 1 / (2 * ((n - 1 : ℕ) : ℝ) ^ 2)
    have hN2 : 2 ≤ N := two_le_choose hp1 hpn
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_le : (N : ℝ) ≤ essNub n := by
      rw [essNub]; exact_mod_cast choose_le_two_pow_sub_one hp1 hpn
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hnm1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ n - 1)
    have hε_pos : 0 < ε_gap := by positivity
    have hpar := ess_auxPoly_params_bounds hn hp1 hpn
    -- Term 1: `2 ^ ((n + 1) * N) ≤ exp (I)`.
    have ht1 : (2 : ℝ) ^ ((n + 1) * N) ≤
        Real.exp (3 * M + I + (essNub n) ^ 2 + 3 + 8 * (n : ℝ) ^ 2 * ((r : ℝ) + 1)) := by
      refine (two_pow_le_exp ((n + 1) * N)).trans (Real.exp_le_exp.mpr ?_)
      have h1 : (((n + 1) * N : ℕ) : ℝ) ≤ I := by
        push_cast
        change ((n : ℝ) + 1) * (N : ℝ) ≤
          384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2
        have hN_sq : (N : ℝ) ≤ (essNub n) ^ 2 := by nlinarith [two_le_essNub hn]
        have h2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hnm1_ge1
        nlinarith [show 0 ≤ ((n : ℝ) + 1) * (essNub n) ^ 2 by positivity]
      have h2 : 0 ≤ 3 * M + (essNub n) ^ 2 + 3 + 8 * (n : ℝ) ^ 2 * ((r : ℝ) + 1) := by
        positivity
      linarith
    -- Factor A: grid count `≤ exp M`.
    have hgrid : ((Nat.floor (2 * ((n : ℝ) + 1) / essAuxPolyDeltaCube N ε_gap) + 1 : ℕ) : ℝ) ^
        (N - 1) ≤ Real.exp M := by
      have hbase : ((Nat.floor (2 * ((n : ℝ) + 1) /
          essAuxPolyDeltaCube N ε_gap) + 1 : ℕ) : ℝ) ≤ I := by
        have hrew : 2 * ((n : ℝ) + 1) / essAuxPolyDeltaCube N ε_gap =
            32 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (N : ℝ) := by
          rw [essAuxPolyDeltaCube_def]; dsimp only [ε_gap]; field_simp; ring
        have hfl := Nat.floor_le (show 0 ≤ 2 * ((n : ℝ) + 1) / essAuxPolyDeltaCube N ε_gap by
          have := essAuxPolyDeltaCube_pos (by omega : 0 < N) hε_pos; positivity)
        rw [Nat.cast_add, Nat.cast_one, hrew]
        rw [hrew] at hfl
        change (Nat.floor (32 * ((n - 1 : ℕ) : ℝ) ^ 2 *
            ((n : ℝ) + 1) * (N : ℝ)) : ℝ) + 1 ≤
          384 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2
        have hN_sq : (N : ℝ) ≤ (essNub n) ^ 2 := by nlinarith [two_le_essNub hn]
        have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) * (essNub n) ^ 2 :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnm1_ge1)
              (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            (one_le_pow₀ (by linarith [two_le_essNub hn]))
        nlinarith [show 0 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) by positivity]
      calc ((Nat.floor (2 * ((n : ℝ) + 1) / essAuxPolyDeltaCube N ε_gap) + 1 : ℕ) : ℝ) ^ (N - 1)
          ≤ I ^ (N - 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ (Real.exp I) ^ (N - 1) :=
            pow_le_pow_left₀ hI_pos.le (by linarith [Real.add_one_le_exp I]) _
        _ = Real.exp (((N - 1 : ℕ) : ℝ) * I) := (Real.exp_natCast_mul (N - 1) I).symm
        _ ≤ Real.exp (essNub n * I) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            ((by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_le)
            hI_pos.le)
        _ ≤ Real.exp M := Real.exp_le_exp.mpr (essMub_ge_Nub_mul_invEps04 hn)
    -- Factor B: `essAuxPolyTotalM ≤ exp (essNub n ^ 2 + M)`.
    have htotM : (essAuxPolyTotalM N (n + 1) W_tot B_box ε_gap : ℝ) ≤
        Real.exp ((essNub n) ^ 2 + M) := by
      rw [essAuxPolyTotalM_def]
      have hnat : N.factorial * (essAuxPolyM N (n + 1) W_tot B_box ε_gap - 1) + 1 ≤
          N.factorial * essAuxPolyM N (n + 1) W_tot B_box ε_gap := by
        have hm1 : 1 ≤ essAuxPolyM N (n + 1) W_tot B_box ε_gap := essAuxPolyM_pos ..
        have hfac1 : 1 ≤ N.factorial := Nat.factorial_pos N
        calc N.factorial * (essAuxPolyM N (n + 1) W_tot B_box ε_gap - 1) + 1
            ≤ N.factorial * (essAuxPolyM N (n + 1) W_tot B_box ε_gap - 1) + N.factorial := by omega
          _ = N.factorial * (essAuxPolyM N (n + 1) W_tot B_box ε_gap - 1 + 1) := by ring
          _ = N.factorial * essAuxPolyM N (n + 1) W_tot B_box ε_gap := by
              rw [Nat.sub_add_cancel hm1]
      have hcast : ((N.factorial * (essAuxPolyM N (n + 1) W_tot B_box ε_gap - 1) + 1 : ℕ) : ℝ) ≤
          (N.factorial : ℝ) * (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) := by
        exact_mod_cast hnat
      have hfac_exp : (N.factorial : ℝ) ≤ Real.exp ((essNub n) ^ 2) := by
        calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
          _ ≤ (Real.exp (N : ℝ)) ^ N :=
              pow_le_pow_left₀ hN_pos.le (by linarith [Real.add_one_le_exp (N : ℝ)]) N
          _ = Real.exp ((N : ℝ) ^ 2) := by rw [← Real.exp_natCast_mul, sq]
          _ ≤ Real.exp ((essNub n) ^ 2) :=
              Real.exp_le_exp.mpr (pow_le_pow_left₀ hN_pos.le hN_le 2)
      have hm_exp : (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) ≤ Real.exp M :=
        hpar.2.2.1.trans (by linarith [Real.add_one_le_exp M])
      calc ((N.factorial * (essAuxPolyM N (n + 1) W_tot B_box ε_gap - 1) + 1 : ℕ) : ℝ)
          ≤ (N.factorial : ℝ) * (essAuxPolyM N (n + 1) W_tot B_box ε_gap : ℝ) := hcast
        _ ≤ Real.exp ((essNub n) ^ 2) * Real.exp M :=
            mul_le_mul hfac_exp hm_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((essNub n) ^ 2 + M) := (Real.exp_add _ _).symm
    -- Factor C: lacunary step count `≤ exp (M + I + 3)`.
    have hceil_sig : ((Nat.ceil (Real.log (8 * (n : ℝ) /
          essAuxPolySigma N (n + 1) W_tot B_box ε_gap) / Real.log 2) + 1 : ℕ) : ℝ) ≤
        Real.exp (M + I + 3) := by
      have hsig_pos : 0 < essAuxPolySigma N (n + 1) W_tot B_box ε_gap :=
        essAuxPolySigma_pos (by omega) (by positivity) (by positivity) hε_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h8n_le : 8 * (n : ℝ) ≤ Real.exp (Real.exp (M + I)) :=
        (show 8 * (n : ℝ) ≤ M by linarith [essMub_ge_mul_n hn]).trans
          ((by linarith [Real.add_one_le_exp M] : M ≤ Real.exp M).trans
            (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (M + I)])))
      have harg : 8 * (n : ℝ) / essAuxPolySigma N (n + 1) W_tot B_box ε_gap ≤
          Real.exp (Real.exp (M + I + 1)) := by
        rw [div_eq_mul_one_div]
        calc 8 * (n : ℝ) * (1 / essAuxPolySigma N (n + 1) W_tot B_box ε_gap)
            ≤ Real.exp (Real.exp (M + I)) * Real.exp (Real.exp (M + I)) :=
              mul_le_mul h8n_le hpar.2.2.2 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (2 * Real.exp (M + I)) := by rw [← Real.exp_add, two_mul]
          _ ≤ Real.exp (Real.exp (M + I + 1)) := Real.exp_le_exp.mpr (by
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              calc 2 * Real.exp (M + I) ≤ Real.exp 1 * Real.exp (M + I) :=
                    mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
                _ = Real.exp (M + I + 1) := by rw [← Real.exp_add]; ring_nf)
      have hc := ceil_log_div_log_two_add_one_le (by positivity)
        (by positivity : 0 ≤ M + I + 1) harg
      rwa [show M + I + 1 + 2 = M + I + 3 by ring] at hc
    -- Factor D: `(1 + 8 * n ^ 2) ^ (r + 1) ≤ exp (8 * n ^ 2 * (r + 1))`.
    have hpow8 := one_add_pow_le_exp (show 0 ≤ 8 * (n : ℝ) ^ 2 by positivity) (r + 1)
    have ht2 : ((Nat.floor (2 * ((n : ℝ) + 1) / essAuxPolyDeltaCube N ε_gap) + 1 : ℕ) : ℝ) ^
          (N - 1) * (essAuxPolyTotalM N (n + 1) W_tot B_box ε_gap : ℝ) *
          ((Nat.ceil (Real.log (8 * (n : ℝ) / essAuxPolySigma N (n + 1) W_tot B_box ε_gap) /
            Real.log 2) + 1 : ℕ) : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ (r + 1) ≤
        Real.exp (3 * M + I + (essNub n) ^ 2 + 3 + 8 * (n : ℝ) ^ 2 * ((r : ℝ) + 1)) := by
      have h12 := mul_le_mul hgrid htotM (by positivity) (Real.exp_pos _).le
      have h123 := mul_le_mul h12 hceil_sig (by positivity) (by positivity)
      have h1234 := mul_le_mul h123 hpow8 (by positivity) (by positivity)
      refine h1234.trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; push_cast; ring_nf
    have hsum12 : (2 : ℝ) ^ ((n + 1) * N) +
        ((Nat.floor (2 * ((n : ℝ) + 1) / essAuxPolyDeltaCube N ε_gap) + 1 : ℕ) : ℝ) ^ (N - 1) *
        (essAuxPolyTotalM N (n + 1) W_tot B_box ε_gap : ℝ) *
        ((Nat.ceil (Real.log (8 * (n : ℝ) / essAuxPolySigma N (n + 1) W_tot B_box ε_gap) /
          Real.log 2) + 1 : ℕ) : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ (r + 1) ≤
        2 * Real.exp (3 * M + I + (essNub n) ^ 2 + 3 + 8 * (n : ℝ) ^ 2 * ((r : ℝ) + 1)) := by
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc _ ≤ 2 * Real.exp
              (3 * M + I + (essNub n) ^ 2 + 3 + 8 * (n : ℝ) ^ 2 * ((r : ℝ) + 1)) := hsum12
      _ ≤ Real.exp 1 *
            Real.exp (3 * M + I + (essNub n) ^ 2 + 3 + 8 * (n : ℝ) ^ 2 * ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (3 * M + I + (essNub n) ^ 2 + 4 + 8 * (n : ℝ) ^ 2 * ((r : ℝ) + 1)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((3 * M + I + (essNub n) ^ 2 + 4 + 8 * (n : ℝ) ^ 2) * ((r : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (by
            have hnn : 0 ≤ 3 * M + I + (essNub n) ^ 2 + 4 := by positivity
            nlinarith)
  have hsum := Finset.sum_le_sum hp_bound
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hnm1_exp : ((n - 1 : ℕ) : ℝ) ≤ Real.exp (n : ℝ) :=
    ((by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ)).trans
      (by linarith [Real.add_one_le_exp (n : ℝ)]))
  have hpow32 := one_add_pow_le_exp (show 0 ≤ 32 * (n : ℝ) ^ 2 by positivity) (r + 1)
  have hmaster := ess_master_exponent_le hn
  calc (1 + 32 * (n : ℝ) ^ 2) ^ (r + 1) * _
      ≤ Real.exp (32 * (n : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ)) *
          (Real.exp (n : ℝ) *
            Real.exp ((3 * M + I + (essNub n) ^ 2 + 4 + 8 * (n : ℝ) ^ 2) * ((r : ℝ) + 1))) :=
        mul_le_mul hpow32 (hsum.trans (mul_le_mul_of_nonneg_right hnm1_exp (Real.exp_pos _).le))
          (Finset.sum_nonneg fun p _ ↦ by positivity) (Real.exp_pos _).le
    _ = Real.exp (32 * (n : ℝ) ^ 2 * ((r : ℝ) + 1) + (n : ℝ) +
          (3 * M + I + (essNub n) ^ 2 + 4 + 8 * (n : ℝ) ^ 2) * ((r : ℝ) + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; push_cast; ring_nf
    _ ≤ Real.exp ((3 * M + I + (essNub n) ^ 2 + (n : ℝ) + 4 + 40 * (n : ℝ) ^ 2) *
          ((r : ℝ) + 1)) := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    _ ≤ Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmaster (by positivity))

/-- Combines small-, medium-, and large-height subspace counts with the inductive factor. -/
theorem ess_combine_regime_bounds {n r : ℕ} (hn : 2 ≤ n) {Vs Vm Vl : ℝ}
    (hVs : Vs ≤ Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)))
    (hVm : Vm ≤ Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)))
    (hVl : Vl ≤ Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1))) :
    (Vs + Vm + Vl) * (2 : ℝ) ^ (n - 1) *
      Real.exp (2 * ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) * ((r : ℝ) + 1)) ≤
      Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
  have hsum : Vs + Vm + Vl ≤
      Real.exp (Real.log 3) *
        Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)]; linarith
  have h2pow : (2 : ℝ) ^ (n - 1) = Real.exp (((n - 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  calc (Vs + Vm + Vl) * (2 : ℝ) ^ (n - 1) *
          Real.exp (2 * ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) * ((r : ℝ) + 1))
      ≤ (Real.exp (Real.log 3) *
            Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1))) *
          Real.exp (((n - 1 : ℕ) : ℝ) * Real.log 2) *
          Real.exp (2 * ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) * ((r : ℝ) + 1)) := by
        rw [← h2pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsum (by positivity)) (Real.exp_pos _).le
    _ = Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1) +
          (Real.log 3 + ((n - 1 : ℕ) : ℝ) * Real.log 2 +
            2 * ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) * ((r : ℝ) + 1))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith [ess_inductive_factor_le (r := r) hn])

end TauCeti
