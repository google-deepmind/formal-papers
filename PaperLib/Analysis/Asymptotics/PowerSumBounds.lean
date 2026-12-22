/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Power-Sum Bounds, Hyperbolic Crosses, and Discrete Hölder Inequalities

Quantitative upper bounds for univariate power sums and harmonic sums across all exponent regimes
($\alpha > -1$, $\alpha = -1$, $\alpha < -1$), two-dimensional hyperbolic cross lattice sets and
cardinality estimates, weighted shifted hyperbolic-cross and outer-complement double sums, and
finite and unconditional `tsum` discrete Hölder inequalities.

## Main declarations

* **Univariate bounds above $-1$ (`-1 < α`)**: `Real.sum_rpow_Icc_le_of_neg_one_lt`,
  `Real.sum_rpow_filter_le_of_neg_one_lt`, `Real.sum_add_half_rpow_le_of_neg_one_lt`,
  `Real.sum_add_half_rpow_floor_le_of_neg_one_lt`.
* **Critical exponent $-1$ (harmonic sums)**: `Real.sum_inv_Icc_le_one_add_log`,
  `Real.sum_rpow_neg_one_filter_le`, `Real.sum_add_half_inv_le_log`.
* **Univariate bounds below $-1$ (`α < -1`)**: `Real.summable_nat_add_rpow_of_lt_neg_one`,
  `Real.summable_add_half_rpow_of_lt_neg_one`, `Real.tsum_nat_add_rpow_le_of_lt_neg_one`,
  `Real.sum_rpow_filter_le_of_lt_neg_one`, `Real.tsum_ite_le_rpow_le_of_lt_neg_one`,
  `Real.tsum_ite_lt_rpow_le_of_lt_neg_one`, `Real.tsum_add_half_tail_le_of_lt_neg_one`,
  `Real.tsum_add_half_ite_lt_le_of_lt_neg_one`.
* **Hyperbolic cross lattice set and cardinality**: `Real.hyperbolicCross`,
  `Real.hyperbolicCross_def`, `Real.mem_hyperbolicCross_iff`,
  `Real.card_hyperbolicCross_le_of_one_lt`, `Real.card_hyperbolicCross_le_of_eq_one`.
* **Shifted hyperbolic-cross and outer-complement double sums**: `Real.hyperbolicCrossShift`,
  `Real.hyperbolicCrossShift_def`, `Real.mem_hyperbolicCrossShift_iff`,
  `Real.sum_hyperbolicCrossShift_le_of_lt_neg_one`,
  `Real.sum_hyperbolicCrossShift_mul_add_half_le_of_lt_neg_one`,
  `Real.sum_hyperbolicCrossShift_le_of_eq_neg_one`,
  `Real.sum_hyperbolicCrossShift_mul_add_half_le_of_eq_neg_one`,
  `Real.sum_hyperbolicCrossShift_le_of_neg_one_lt`,
  `Real.sum_hyperbolicCrossShift_le_log_of_neg_one_lt`,
  `Real.sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt`,
  `Real.sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt`,
  `Real.sum_Icc_mul_tsum_ite_hyperbolic_le`,
  `Real.sum_Icc_mul_tsum_ite_hyperbolic_le_log`.
* **Discrete Hölder inequalities**: `Real.sum_mul_le_rpow_mul_rpow`,
  `Real.tsum_mul_le_rpow_mul_rpow`, `Real.tsum_mul_le_tsum_mul_of_le`.

## Formalization notes

None.

## References

* Y. V. Semenova, S. G. Solodky, *About optimization of methods for mixed derivatives of
  bivariate functions*, arXiv:2309.09710 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Set
open scoped Interval

namespace Real

/-! ### 1. Univariate Power-Sum and Harmonic-Sum Bounds -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr two_pos)
  rw [Real.log_inv] at h
  linarith

private lemma one_le_natFloor {x : ℝ} (hx : 1 ≤ x) : 1 ≤ ⌊x⌋₊ :=
  Nat.le_floor (by simpa using hx)

private lemma summable_ite_rpow_of_lt_neg_one (p : ℕ → Prop) [DecidablePred p] {α : ℝ}
    (hα : α < -1) : Summable (fun k : ℕ ↦ if p k then (k : ℝ) ^ α else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> first | exact le_rfl | positivity) (Real.summable_nat_rpow.mpr hα)

private lemma log_floor_add_le_const_mul_log {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      1 + Real.log ((⌊n⌋₊ + r : ℕ) : ℝ) ≤ C * Real.log n := by
  have hr_pos : (0 : ℝ) < 1 + (r : ℝ) := by positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlog_nn : 0 ≤ Real.log (1 + (r : ℝ)) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr])
  refine ⟨2 + 2 * Real.log (1 + (r : ℝ)) + 1, by linarith, fun n hn ↦ ?_⟩
  have hlogn : 1 / 2 ≤ Real.log n :=
    hlog2.trans (Real.log_le_log two_pos hn)
  have hcast : ((⌊n⌋₊ + r : ℕ) : ℝ) ≤ (1 + (r : ℝ)) * n := by
    push_cast
    have hfl : (⌊n⌋₊ : ℝ) ≤ n := Nat.floor_le (by linarith)
    nlinarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
  have hpos : (0 : ℝ) < ((⌊n⌋₊ + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log ((⌊n⌋₊ + r : ℕ) : ℝ) ≤ Real.log (1 + (r : ℝ)) + Real.log n := by
    calc Real.log ((⌊n⌋₊ + r : ℕ) : ℝ)
        ≤ Real.log ((1 + (r : ℝ)) * n) := Real.log_le_log hpos hcast
      _ = Real.log (1 + (r : ℝ)) + Real.log n := Real.log_mul hr_pos.ne' (by linarith)
  nlinarith

/-- For $\alpha > -1$, $\sum_{k=a}^{b} k^{\alpha} \le C b^{\alpha + 1}$ uniformly over all
$1 \le a \le b$. -/
theorem sum_rpow_Icc_le_of_neg_one_lt {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ α ≤ C * (b : ℝ) ^ (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  refine ⟨1 + 1 / (α + 1), by positivity, fun a b ha hab ↦ ?_⟩
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
  rcases le_or_gt 0 α with hα0 | hα0
  · have hterm : ∀ k ∈ Finset.Icc a b, (k : ℝ) ^ α ≤ (b : ℝ) ^ α := fun k hk ↦
      Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast (Finset.mem_Icc.mp hk).2) hα0
    have hcard : ((Finset.Icc a b).card : ℝ) ≤ (b : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show b + 1 - a ≤ b by omega)
    calc ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ α
        ≤ ∑ _k ∈ Finset.Icc a b, (b : ℝ) ^ α := Finset.sum_le_sum hterm
      _ = ((Finset.Icc a b).card : ℝ) * (b : ℝ) ^ α := by simp
      _ ≤ (b : ℝ) * (b : ℝ) ^ α := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hb_pos.le α)
      _ = (b : ℝ) ^ (α + 1) := by rw [← Real.rpow_one_add' hb_pos.le (by linarith), add_comm]
      _ ≤ (1 + 1 / (α + 1)) * (b : ℝ) ^ (α + 1) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hb_pos.le _)
            (by linarith [show 0 < 1 / (α + 1) by positivity])
  · have hsub : ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ α ≤ ∑ k ∈ Finset.Icc 1 b, (k : ℝ) ^ α :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left ha)
        fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α
    have hsplit : ∑ k ∈ Finset.Icc 1 b, (k : ℝ) ^ α =
        1 + ∑ k ∈ Finset.Ico 1 b, ((k + 1 : ℕ) : ℝ) ^ α := by
      have h1 : 1 ∈ Finset.Icc 1 b := Finset.left_mem_Icc.mpr (ha.trans hab)
      rw [← Finset.add_sum_erase (Finset.Icc 1 b) (fun k : ℕ ↦ (k : ℝ) ^ α) h1,
        Nat.cast_one, Real.one_rpow, Finset.Icc_erase_left]
      congr 1
      rw [show Finset.Ioc 1 b = Finset.Ico (1 + 1) (b + 1) by ext; simp; omega,
        ← Finset.sum_Ico_add (fun k : ℕ ↦ (k : ℝ) ^ α) 1 b 1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [add_comm]
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc ((1 : ℕ) : ℝ) b) := fun x hx _ _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (by simpa using hx.1)) hxy hα0.le
    have hint : ∑ k ∈ Finset.Ico 1 b, ((k + 1 : ℕ) : ℝ) ^ α ≤ ∫ x in (1 : ℝ)..b, x ^ α := by
      simpa using hanti.sum_le_integral_Ico (ha.trans hab)
    have hval : ∫ x in (1 : ℝ)..b, x ^ α = ((b : ℝ) ^ (α + 1) - 1) / (α + 1) := by
      rw [integral_rpow (Or.inl hα), Real.one_rpow]
    have h1pow : (1 : ℝ) ≤ (b : ℝ) ^ (α + 1) := Real.one_le_rpow hb1 hα1.le
    have hint_le : ∫ x in (1 : ℝ)..b, x ^ α ≤ (1 / (α + 1)) * (b : ℝ) ^ (α + 1) := by
      rw [hval, div_eq_mul_inv, one_div, mul_comm (α + 1)⁻¹ _]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (inv_pos.mpr hα1).le
    calc ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ α
        ≤ ∑ k ∈ Finset.Icc 1 b, (k : ℝ) ^ α := hsub
      _ = 1 + ∑ k ∈ Finset.Ico 1 b, ((k + 1 : ℕ) : ℝ) ^ α := hsplit
      _ ≤ 1 + ∫ x in (1 : ℝ)..b, x ^ α := add_le_add le_rfl hint
      _ ≤ (b : ℝ) ^ (α + 1) + (1 / (α + 1)) * (b : ℝ) ^ (α + 1) := add_le_add h1pow hint_le
      _ = (1 + 1 / (α + 1)) * (b : ℝ) ^ (α + 1) := by ring

/-- Filtered real-cutoff power sum bound for $\alpha > -1$:
$\sum_{k \in [1, \lfloor B \rfloor],\, A \le k} k^{\alpha} \le C B^{\alpha + 1}$ for all
$A, B \ge 1$. -/
theorem sum_rpow_filter_le_of_neg_one_lt {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∑ k ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)), (k : ℝ) ^ α ≤
        C * B ^ (α + 1) := by
  obtain ⟨C, hC, hIcc⟩ := sum_rpow_Icc_le_of_neg_one_lt hα
  refine ⟨C, hC, fun A B hA hB ↦ ?_⟩
  have hα1 : 0 < α + 1 := by linarith
  have h1A : 1 ≤ ⌈A⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  by_cases hAB : ⌈A⌉₊ ≤ ⌊B⌋₊
  · have hsub : (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)) ⊆
        Finset.Icc ⌈A⌉₊ ⌊B⌋₊ := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hk.2, hk.1.2⟩
    calc ∑ k ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)), (k : ℝ) ^ α
        ≤ ∑ k ∈ Finset.Icc ⌈A⌉₊ ⌊B⌋₊, (k : ℝ) ^ α :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg _) α
      _ ≤ C * (⌊B⌋₊ : ℝ) ^ (α + 1) := hIcc ⌈A⌉₊ ⌊B⌋₊ h1A hAB
      _ ≤ C * B ^ (α + 1) := by
          gcongr
          exact Nat.floor_le (by linarith)
  · have hemp : (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk hAk
      exact hAB ((Nat.ceil_le.mpr hAk).trans (Finset.mem_Icc.mp hk).2)
    rw [hemp, Finset.sum_empty]
    positivity

/-- Half-integer shifted power sum bound for $\alpha > -1$:
$\sum_{l=0}^{M} (l + 1/2)^{\alpha} \le C M^{\alpha + 1}$ for all $M \ge 1$. -/
theorem sum_add_half_rpow_le_of_neg_one_lt {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      ∑ l ∈ Finset.Icc 0 M, ((l : ℝ) + 1 / 2) ^ α ≤ C * (M : ℝ) ^ (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  obtain ⟨C₁, hC₁, hIcc⟩ := sum_rpow_Icc_le_of_neg_one_lt hα
  rcases le_or_gt 0 α with hα0 | hα0
  · refine ⟨(2 : ℝ) ^ (α + 1), by positivity, fun M hM ↦ ?_⟩
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hterm : ∀ l ∈ Finset.Icc 0 M, ((l : ℝ) + 1 / 2) ^ α ≤ (2 * (M : ℝ)) ^ α := fun l hl ↦ by
      refine Real.rpow_le_rpow (by positivity) ?_ hα0
      have hlM : (l : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]
    have hcard : ((Finset.Icc 0 M).card : ℝ) ≤ 2 * (M : ℝ) := by
      rw [Nat.card_Icc, tsub_zero]
      push_cast
      linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]
    calc ∑ l ∈ Finset.Icc 0 M, ((l : ℝ) + 1 / 2) ^ α
        ≤ ∑ _l ∈ Finset.Icc 0 M, (2 * (M : ℝ)) ^ α := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 0 M).card : ℝ) * (2 * (M : ℝ)) ^ α := by simp
      _ ≤ (2 * (M : ℝ)) * (2 * (M : ℝ)) ^ α :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) α)
      _ = (2 * (M : ℝ)) ^ (α + 1) := by
          rw [← Real.rpow_one_add' (by positivity) (by linarith), add_comm]
      _ = (2 : ℝ) ^ (α + 1) * (M : ℝ) ^ (α + 1) := Real.mul_rpow (by positivity) hM_pos.le
  · refine ⟨(2 : ℝ) ^ (-α) + C₁, by positivity, fun M hM ↦ ?_⟩
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h0 : 0 ∈ Finset.Icc 0 M := Finset.left_mem_Icc.mpr (Nat.zero_le M)
    rw [← Finset.add_sum_erase (Finset.Icc 0 M) (fun l : ℕ ↦ ((l : ℝ) + 1 / 2) ^ α) h0,
      Finset.Icc_erase_left, show Finset.Ioc 0 M = Finset.Icc 1 M by ext; simp; omega]
    have hzero_term : ((0 : ℕ) + 1 / 2 : ℝ) ^ α ≤ (2 : ℝ) ^ (-α) * (M : ℝ) ^ (α + 1) := by
      rw [Nat.cast_zero, zero_add, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hM1 hα1.le)
    have htail : ∑ l ∈ Finset.Icc 1 M, ((l : ℝ) + 1 / 2) ^ α ≤
        ∑ l ∈ Finset.Icc 1 M, (l : ℝ) ^ α := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hl_pos : (0 : ℝ) < l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      exact Real.rpow_le_rpow_of_nonpos hl_pos (by linarith) hα0.le
    calc ((0 : ℕ) + 1 / 2 : ℝ) ^ α + ∑ l ∈ Finset.Icc 1 M, ((l : ℝ) + 1 / 2) ^ α
        ≤ (2 : ℝ) ^ (-α) * (M : ℝ) ^ (α + 1) + C₁ * (M : ℝ) ^ (α + 1) :=
          add_le_add hzero_term (htail.trans (hIcc 1 M le_rfl hM))
      _ = ((2 : ℝ) ^ (-α) + C₁) * (M : ℝ) ^ (α + 1) := by ring

/-- Real-cutoff half-integer shifted power sum bound for $\alpha > -1$:
$\sum_{l=0}^{\lfloor B \rfloor} (l + 1/2)^{\alpha} \le C B^{\alpha + 1}$ for all $B \ge 1$. -/
theorem sum_add_half_rpow_floor_le_of_neg_one_lt {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ B : ℝ, 1 ≤ B →
      ∑ l ∈ Finset.Icc 0 ⌊B⌋₊, ((l : ℝ) + 1 / 2) ^ α ≤ C * B ^ (α + 1) := by
  obtain ⟨C, hC, hM⟩ := sum_add_half_rpow_le_of_neg_one_lt hα
  have hα1 : 0 < α + 1 := by linarith
  refine ⟨C, hC, fun B hB ↦ ?_⟩
  refine (hM ⌊B⌋₊ (one_le_natFloor hB)).trans ?_
  gcongr
  exact Nat.floor_le (by linarith)

/-- Harmonic partial sum bound on integer intervals: for $1 \le a \le b$,
$\sum_{k=a}^{b} k^{-1} \le 1 + \log(b / a)$. -/
theorem sum_inv_Icc_le_one_add_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, ((k : ℝ))⁻¹ ≤ 1 + Real.log ((b : ℝ) / a) := by
  have hmem : a ∈ Finset.Icc a b := Finset.left_mem_Icc.mpr hab
  rw [← Finset.add_sum_erase (Finset.Icc a b) (fun k : ℕ ↦ ((k : ℝ))⁻¹) hmem,
    Finset.Icc_erase_left]
  have ha1 : ((a : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ha)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hshift : ∑ k ∈ Finset.Ioc a b, ((k : ℝ))⁻¹ =
      ∑ k ∈ Finset.Ico a b, (((k + 1 : ℕ) : ℝ))⁻¹ := by
    rw [show Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) by
        ext; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega,
      ← Finset.sum_Ico_add (fun k : ℕ ↦ ((k : ℝ))⁻¹) a b 1]
    simp_rw [Nat.add_comm 1 _]
  have hanti : AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Icc (a : ℝ) b) :=
    inv_antitoneOn_Icc_right ha_pos
  have hint : ∑ k ∈ Finset.Ico a b, (((k + 1 : ℕ) : ℝ))⁻¹ ≤
      ∫ x in (a : ℝ)..b, x⁻¹ := hanti.sum_le_integral_Ico hab
  have h0 : (0 : ℝ) ∉ [[(a : ℝ), (b : ℝ)]] := by
    rw [Set.uIcc_of_le (Nat.cast_le.mpr hab)]
    intro h
    linarith [h.1]
  rw [integral_inv h0] at hint
  exact add_le_add ha1 (hshift ▸ hint)

/-- Filtered harmonic sum bound: for $A \ge 1$ and $B \ge 2$,
$\sum_{k \in [1, \lfloor B \rfloor],\, A \le k} k^{-1} \le 3 \log B$. -/
theorem sum_rpow_neg_one_filter_le {A B : ℝ} (hA : 1 ≤ A) (hB : 2 ≤ B) :
    ∑ k ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)), (k : ℝ) ^ (-1 : ℝ) ≤
      3 * Real.log B := by
  have hlogB : 1 / 2 ≤ Real.log B := half_le_log_two.trans (Real.log_le_log two_pos hB)
  have h1A : 1 ≤ ⌈A⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  simp_rw [Real.rpow_neg_one]
  by_cases hAB : ⌈A⌉₊ ≤ ⌊B⌋₊
  · have hsub : (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)) ⊆
        Finset.Icc ⌈A⌉₊ ⌊B⌋₊ := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hk.2, hk.1.2⟩
    have h1 : ∑ k ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)), ((k : ℝ))⁻¹ ≤
        1 + Real.log ((⌊B⌋₊ : ℝ) / (⌈A⌉₊ : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_inv_Icc_le_one_add_log h1A hAB)
    have hfl_pos : (0 : ℝ) < ⌊B⌋₊ := by exact_mod_cast h1A.trans hAB
    have hceil_pos : (0 : ℝ) < ⌈A⌉₊ := by exact_mod_cast h1A
    have hratio : (⌊B⌋₊ : ℝ) / (⌈A⌉₊ : ℝ) ≤ B := by
      have hfl : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (by linarith)
      have hceil : (1 : ℝ) ≤ ⌈A⌉₊ := hA.trans (Nat.le_ceil A)
      exact (div_le_iff₀ hceil_pos).mpr (by nlinarith)
    have hlog_le : Real.log ((⌊B⌋₊ : ℝ) / (⌈A⌉₊ : ℝ)) ≤ Real.log B :=
      Real.log_le_log (div_pos hfl_pos hceil_pos) hratio
    linarith
  · have hemp : (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk hAk
      exact hAB ((Nat.ceil_le.mpr hAk).trans (Finset.mem_Icc.mp hk).2)
    rw [hemp, Finset.sum_empty]
    linarith

/-- Half-integer shifted harmonic sum bound: $\sum_{l=0}^{\lfloor B \rfloor} (l + 1/2)^{-1} \le
C \log B$ for all $B \ge 2$. -/
theorem sum_add_half_inv_le_log :
    ∃ C > 0, ∀ B : ℝ, 2 ≤ B →
      ∑ l ∈ Finset.Icc 0 ⌊B⌋₊, ((l : ℝ) + 1 / 2) ^ (-1 : ℝ) ≤ C * Real.log B := by
  refine ⟨7, by positivity, fun B hB ↦ ?_⟩
  have hlogB : 1 / 2 ≤ Real.log B := half_le_log_two.trans (Real.log_le_log two_pos hB)
  have h0 : 0 ∈ Finset.Icc 0 ⌊B⌋₊ := Finset.left_mem_Icc.mpr (Nat.zero_le _)
  rw [← Finset.add_sum_erase (Finset.Icc 0 ⌊B⌋₊) (fun l : ℕ ↦ ((l : ℝ) + 1 / 2) ^ (-1 : ℝ)) h0,
    Finset.Icc_erase_left, show Finset.Ioc 0 ⌊B⌋₊ = Finset.Icc 1 ⌊B⌋₊ by ext; simp; omega]
  have hzero : ((0 : ℕ) + 1 / 2 : ℝ) ^ (-1 : ℝ) = 2 := by norm_num
  have htail : ∑ l ∈ Finset.Icc 1 ⌊B⌋₊, ((l : ℝ) + 1 / 2) ^ (-1 : ℝ) ≤
      ∑ l ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ (1 : ℝ) ≤ (k : ℝ)), (l : ℝ) ^ (-1 : ℝ) := by
    have hfilt : (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ (1 : ℝ) ≤ (k : ℝ)) =
        Finset.Icc 1 ⌊B⌋₊ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
      intro hk
      exact_mod_cast hk.1
    rw [hfilt]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    exact Real.rpow_le_rpow_of_nonpos hl_pos (by linarith) (by norm_num)
  have hfilt_bound := sum_rpow_neg_one_filter_le (A := 1) le_rfl hB
  linarith

/-- Summability of shifted $p$-series $\sum_{k=0}^{\infty} (k + a)^{\alpha}$ for $\alpha < -1$
and $a \ge 1$. -/
theorem summable_nat_add_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) (a : ℕ) (ha : 1 ≤ a) :
    Summable (fun k : ℕ ↦ ((k + a : ℕ) : ℝ) ^ α) := by
  have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ α) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hα)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h1
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_left ha k) (by linarith)

/-- Summability of half-integer shifted $p$-series $\sum_{l=0}^{\infty} (l + 1/2)^{\alpha}$ for
$\alpha < -1$. -/
theorem summable_add_half_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun l : ℕ ↦ ((l : ℝ) + 1 / 2) ^ α) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
    (summable_nat_add_rpow_of_lt_neg_one hα 1 le_rfl)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)

/-- Tail bound for shifted $p$-series: for $\alpha < -1$, there exists $C > 0$ such that
$\sum_{k=0}^{\infty} (k + a)^{\alpha} \le C a^{\alpha + 1}$ for all $a \ge 1$. -/
theorem tsum_nat_add_rpow_le_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∃ C > 0, ∀ a : ℕ, 1 ≤ a →
      ∑' k : ℕ, ((k + a : ℕ) : ℝ) ^ α ≤ C * (a : ℝ) ^ (α + 1) := by
  have hneg : 0 < -(α + 1) := by linarith
  refine ⟨1 + 1 / -(α + 1), by positivity, fun a ha ↦ ?_⟩
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hsplit := (summable_nat_add_rpow_of_lt_neg_one hα a ha).tsum_eq_zero_add
  simp only [Nat.zero_add] at hsplit
  have hhead : (a : ℝ) ^ α ≤ (a : ℝ) ^ (α + 1) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ α) (Set.Ici (a : ℝ)) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (ha_pos.trans_le hx) hxy (by linarith)
  have hint := hanti.tsum_comp_add_le_integral a (integrableOn_Ioi_rpow_of_lt hα ha_pos)
    fun t ht ↦ Real.rpow_nonneg (ha_pos.le.trans ht.le) α
  rw [integral_Ioi_rpow_of_lt hα ha_pos] at hint
  have htail : ∑' k : ℕ, ((k + 1 + a : ℕ) : ℝ) ^ α ≤ (1 / -(α + 1)) * (a : ℝ) ^ (α + 1) := by
    have heq : (fun k : ℕ ↦ ((k + 1 + a : ℕ) : ℝ) ^ α) =
        fun k : ℕ ↦ ((k + a + 1 : ℕ) : ℝ) ^ α := by
      ext k; congr 2; omega
    rw [heq]
    calc ∑' k : ℕ, ((k + a + 1 : ℕ) : ℝ) ^ α
        ≤ -(a : ℝ) ^ (α + 1) / (α + 1) := hint
      _ = (1 / -(α + 1)) * (a : ℝ) ^ (α + 1) := by
          have hnz : α + 1 ≠ 0 := by linarith
          field_simp
  calc ∑' k : ℕ, ((k + a : ℕ) : ℝ) ^ α
      = (a : ℝ) ^ α + ∑' k : ℕ, ((k + 1 + a : ℕ) : ℝ) ^ α := hsplit
    _ ≤ (a : ℝ) ^ (α + 1) + (1 / -(α + 1)) * (a : ℝ) ^ (α + 1) := add_le_add hhead htail
    _ = (1 + 1 / -(α + 1)) * (a : ℝ) ^ (α + 1) := by ring

/-- Tail `tsum` bound for $\alpha < -1$ with closed threshold $A \le k$ ($A \ge 1$):
$\sum'_{k=0}^{\infty} \mathbf{1}_{A \le k} k^{\alpha} \le C A^{\alpha + 1}$. -/
theorem tsum_ite_le_rpow_le_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      ∑' k : ℕ, (if A ≤ (k : ℝ) then (k : ℝ) ^ α else 0) ≤ C * A ^ (α + 1) := by
  obtain ⟨C, hC, htsum⟩ := tsum_nat_add_rpow_le_of_lt_neg_one hα
  refine ⟨C, hC, fun A hA ↦ ?_⟩
  set a : ℕ := ⌈A⌉₊
  have ha1 : 1 ≤ a := Nat.one_le_ceil_iff.mpr (by linarith)
  let g : ℕ → ℝ := fun k ↦ if A ≤ (k : ℝ) then (k : ℝ) ^ α else 0
  have hg_sum : Summable g := summable_ite_rpow_of_lt_neg_one (fun k : ℕ ↦ A ≤ (k : ℝ)) hα
  have hprefix : ∑ k ∈ Finset.range a, g k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    dsimp [g]
    exact ite_eq_right_iff.mpr fun hAk ↦
      absurd (Nat.ceil_le.mpr hAk) (not_le_of_gt (Finset.mem_range.mp hk))
  have hshift : ∑' k : ℕ, g (k + a) = ∑' k : ℕ, ((k + a : ℕ) : ℝ) ^ α := by
    congr 1; ext k
    dsimp [g]
    exact ite_eq_left_iff.mpr fun hneg ↦
      absurd ((Nat.le_ceil A).trans (by exact_mod_cast Nat.le_add_left a k)) hneg
  have hsplit := hg_sum.sum_add_tsum_nat_add a
  rw [hprefix, zero_add, hshift] at hsplit
  have hpow_le : (a : ℝ) ^ (α + 1) ≤ A ^ (α + 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (Nat.le_ceil A) (by linarith)
  calc ∑' k : ℕ, g k = ∑' k : ℕ, ((k + a : ℕ) : ℝ) ^ α := hsplit.symm
    _ ≤ C * (a : ℝ) ^ (α + 1) := htsum a ha1
    _ ≤ C * A ^ (α + 1) := mul_le_mul_of_nonneg_left hpow_le hC.le

/-- Tail `tsum` bound for $\alpha < -1$ with strict threshold $A < k$ ($A \ge 1$):
$\sum'_{k=0}^{\infty} \mathbf{1}_{A < k} k^{\alpha} \le C A^{\alpha + 1}$. -/
theorem tsum_ite_lt_rpow_le_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      ∑' k : ℕ, (if A < (k : ℝ) then (k : ℝ) ^ α else 0) ≤ C * A ^ (α + 1) := by
  obtain ⟨C, hC, hle⟩ := tsum_ite_le_rpow_le_of_lt_neg_one hα
  refine ⟨C, hC, fun A hA ↦ ?_⟩
  have hs1 := summable_ite_rpow_of_lt_neg_one (fun k : ℕ ↦ A < (k : ℝ)) hα
  have hs2 := summable_ite_rpow_of_lt_neg_one (fun k : ℕ ↦ A ≤ (k : ℝ)) hα
  refine (hs1.tsum_le_tsum (fun k ↦ ?_) hs2).trans (hle A hA)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.le h2
  · positivity
  · exact le_rfl

/-- Filtered real-cutoff power sum bound for $\alpha < -1$:
$\sum_{k \in [1, \lfloor B \rfloor],\, A \le k} k^{\alpha} \le C A^{\alpha + 1}$ for all $A \ge 1$
and arbitrary $B \in \mathbb{R}$. -/
theorem sum_rpow_filter_le_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∃ C > 0, ∀ A B : ℝ, 1 ≤ A →
      ∑ k ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)), (k : ℝ) ^ α ≤
        C * A ^ (α + 1) := by
  obtain ⟨C, hC, htsum⟩ := tsum_ite_le_rpow_le_of_lt_neg_one hα
  refine ⟨C, hC, fun A B hA ↦ ?_⟩
  have hs := summable_ite_rpow_of_lt_neg_one (fun k : ℕ ↦ A ≤ (k : ℝ)) hα
  have hsub : ∑ k ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)), (k : ℝ) ^ α =
      ∑ k ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun k : ℕ ↦ A ≤ (k : ℝ)),
        (if A ≤ (k : ℝ) then (k : ℝ) ^ α else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (ite_eq_left_iff.mpr fun hneg ↦ absurd (Finset.mem_filter.mp hk).2 hneg).symm
  rw [hsub]
  exact (hs.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity).trans (htsum A hA)

/-- Tail bound for half-integer shifted $p$-series when $\alpha < -1$:
$\sum'_{l=0}^{\infty} (l + a + 1/2)^{\alpha} \le C a^{\alpha + 1}$ for all $a \ge 1$. -/
theorem tsum_add_half_tail_le_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∃ C > 0, ∀ a : ℕ, 1 ≤ a →
      ∑' l : ℕ, (((l + a : ℕ) : ℝ) + 1 / 2) ^ α ≤ C * (a : ℝ) ^ (α + 1) := by
  obtain ⟨C, hC, htsum⟩ := tsum_nat_add_rpow_le_of_lt_neg_one hα
  refine ⟨C, hC, fun a ha ↦ ?_⟩
  have hs_half : Summable (fun l : ℕ ↦ (((l + a : ℕ) : ℝ) + 1 / 2) ^ α) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
      (summable_nat_add_rpow_of_lt_neg_one hα a ha)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine (hs_half.tsum_le_tsum (fun l ↦ ?_)
    (summable_nat_add_rpow_of_lt_neg_one hα a ha)).trans (htsum a ha)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Weighted half-integer tail bound for $\alpha < -1$ and shift $r \ge 1$:
$\sum'_{m=0}^{\infty} \mathbf{1}_{A < m + r} (m + 1/2) (m + r)^{\alpha - 1} \le C A^{\alpha + 1}$
for all $A \ge 1$. -/
theorem tsum_add_half_ite_lt_le_of_lt_neg_one {α : ℝ} (hα : α < -1) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      ∑' m : ℕ, (if A < ((m + r : ℕ) : ℝ)
        then ((m : ℝ) + 1 / 2) * ((m + r : ℕ) : ℝ) ^ (α - 1) else 0) ≤
          C * A ^ (α + 1) := by
  obtain ⟨C, hC, hlt⟩ := tsum_ite_lt_rpow_le_of_lt_neg_one hα
  refine ⟨C, hC, fun A hA ↦ ?_⟩
  let f : ℕ → ℝ := fun k ↦ if A < (k : ℝ) then (k : ℝ) ^ α else 0
  have hf_sum : Summable f := summable_ite_rpow_of_lt_neg_one (fun k : ℕ ↦ A < (k : ℝ)) hα
  have hf_shift : Summable (fun m : ℕ ↦ f (m + r)) := (summable_nat_add_iff r).mpr hf_sum
  have hterm : ∀ m : ℕ,
      (if A < ((m + r : ℕ) : ℝ)
        then ((m : ℝ) + 1 / 2) * ((m + r : ℕ) : ℝ) ^ (α - 1) else 0) ≤ f (m + r) := by
    intro m
    dsimp [f]
    split_ifs
    · have hm_pos : (0 : ℝ) < ((m + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + r)
      have hm_le : (m : ℝ) + 1 / 2 ≤ ((m + r : ℕ) : ℝ) := by
        push_cast
        linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
      calc ((m : ℝ) + 1 / 2) * ((m + r : ℕ) : ℝ) ^ (α - 1)
          ≤ ((m + r : ℕ) : ℝ) * ((m + r : ℕ) : ℝ) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hm_pos.le _)
        _ = ((m + r : ℕ) : ℝ) ^ α := by
            conv_lhs => lhs; rw [← Real.rpow_one (((m + r : ℕ) : ℝ))]
            rw [← Real.rpow_add hm_pos, add_sub_cancel]
    · exact le_rfl
  have hg_sum : Summable (fun m : ℕ ↦ if A < ((m + r : ℕ) : ℝ)
      then ((m : ℝ) + 1 / 2) * ((m + r : ℕ) : ℝ) ^ (α - 1) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hterm hf_shift
  have hsplit := hf_sum.sum_add_tsum_nat_add r
  have htail : ∑' m : ℕ, f (m + r) ≤ ∑' k : ℕ, f k := by
    have hpre : 0 ≤ ∑ k ∈ Finset.range r, f k :=
      Finset.sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity
    linarith
  exact ((hg_sum.tsum_le_tsum hterm hf_shift).trans htail).trans (hlt A hA)

/-! ### 2. Hyperbolic Cross Lattice Set and Cardinality -/

/-- The two-dimensional hyperbolic cross lattice set
$\mathcal{H}(r_1, r_2, n, \gamma) = \{(k_1, k_2) \in [r_1, \lfloor n \rfloor] \times
[r_2, \lfloor n \rfloor] : k_1 k_2^{\gamma} \le n\}$. -/
noncomputable def hyperbolicCross (r₁ r₂ : ℕ) (n γ : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc r₁ ⌊n⌋₊) ×ˢ (Finset.Icc r₂ ⌊n⌋₊)).filter
    (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ γ ≤ n)

/-- Definitional unfolding of `hyperbolicCross`. -/
lemma hyperbolicCross_def (r₁ r₂ : ℕ) (n γ : ℝ) :
    hyperbolicCross r₁ r₂ n γ =
      ((Finset.Icc r₁ ⌊n⌋₊) ×ˢ (Finset.Icc r₂ ⌊n⌋₊)).filter
        (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ γ ≤ n) :=
  rfl

/-- Membership characterization of `hyperbolicCross` when $r_1, r_2 \ge 1$ and $\gamma \ge 1$. -/
@[simp, grind =]
theorem mem_hyperbolicCross_iff {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {n γ : ℝ} (hγ : 1 ≤ γ) {p : ℕ × ℕ} :
    p ∈ hyperbolicCross r₁ r₂ n γ ↔ r₁ ≤ p.1 ∧ r₂ ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ^ γ ≤ n := by
  rw [hyperbolicCross_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hprod⟩
    exact ⟨h1, h2, hprod⟩
  · rintro ⟨h1, h2, hprod⟩
    have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hr₁.trans h1
    have hp2 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hr₂.trans h2
    have hpow1 : (1 : ℝ) ≤ (p.2 : ℝ) ^ γ := Real.one_le_rpow hp2 (by linarith)
    have hpow_ge : (p.2 : ℝ) ≤ (p.2 : ℝ) ^ γ := Real.self_le_rpow_of_one_le hp2 hγ
    have hp1_le : (p.1 : ℝ) ≤ n :=
      (le_mul_of_one_le_right (by linarith) hpow1).trans hprod
    have hp2_le : (p.2 : ℝ) ≤ n :=
      (hpow_ge.trans (le_mul_of_one_le_left (by positivity) hp1)).trans hprod
    exact ⟨⟨⟨h1, Nat.le_floor hp1_le⟩, ⟨h2, Nat.le_floor hp2_le⟩⟩, hprod⟩

private lemma card_hyperbolicCross_le_sum_rpow {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {n γ : ℝ} (hn : 1 ≤ n) (hγ : 1 ≤ γ) :
    ((hyperbolicCross r₁ r₂ n γ).card : ℝ) ≤
      n * ∑ k₂ ∈ Finset.Icc r₂ ⌊n⌋₊, (k₂ : ℝ) ^ (-γ) := by
  have hfib : (hyperbolicCross r₁ r₂ n γ).card =
      ∑ k₂ ∈ Finset.Icc r₂ ⌊n⌋₊,
        ((hyperbolicCross r₁ r₂ n γ).filter (fun p ↦ p.2 = k₂)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun p hp ↦ ?_
    rw [Finset.mem_coe, mem_hyperbolicCross_iff hr₁ hr₂ hγ] at hp
    have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hr₁.trans hp.1
    have hp2 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hr₂.trans hp.2.1
    have hp2_le : (p.2 : ℝ) ≤ n :=
      ((Real.self_le_rpow_of_one_le hp2 hγ).trans
        (le_mul_of_one_le_left (by positivity) hp1)).trans hp.2.2
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hp.2.1, Nat.le_floor hp2_le⟩)
  rw [hfib, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k₂ hk₂ ↦ ?_
  have hk2_pos : (0 : ℝ) < k₂ := by exact_mod_cast hr₂.trans (Finset.mem_Icc.mp hk₂).1
  have hpow_pos : (0 : ℝ) < (k₂ : ℝ) ^ γ := Real.rpow_pos_of_pos hk2_pos γ
  have hsub : ((hyperbolicCross r₁ r₂ n γ).filter (fun p ↦ p.2 = k₂)).card ≤
      (Finset.Icc 1 ⌊n / (k₂ : ℝ) ^ γ⌋₊).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hfst ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, mem_hyperbolicCross_iff hr₁ hr₂ hγ] at hp
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨hr₁.trans hp.1.1, Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)⟩
      simpa [hp.2] using hp.1.2.2
    · rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext hfst (hp₁.2.trans hp₂.2.symm)
  calc (((hyperbolicCross r₁ r₂ n γ).filter (fun p ↦ p.2 = k₂)).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊n / (k₂ : ℝ) ^ γ⌋₊).card : ℝ) := by exact_mod_cast hsub
    _ = (⌊n / (k₂ : ℝ) ^ γ⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
    _ ≤ n / (k₂ : ℝ) ^ γ := Nat.floor_le (div_nonneg (by linarith) hpow_pos.le)
    _ = n * (k₂ : ℝ) ^ (-γ) := by rw [div_eq_mul_inv, Real.rpow_neg hk2_pos.le]

/-- Linear cardinality bound for `hyperbolicCross` when $\gamma > 1$:
there exists $C > 0$ such that $|\mathcal{H}(r_1, r_2, n, \gamma)| \le C n$ for all $n \ge 1$. -/
theorem card_hyperbolicCross_le_of_one_lt {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {γ : ℝ} (hγ : 1 < γ) :
    ∃ C > 0, ∀ n : ℝ, 1 ≤ n → ((hyperbolicCross r₁ r₂ n γ).card : ℝ) ≤ C * n := by
  have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-γ)) := Real.summable_nat_rpow.mpr (by linarith)
  have hC_pos : 0 < ∑' k : ℕ, (k : ℝ) ^ (-γ) := by
    have hle : (1 : ℝ) ^ (-γ) ≤ ∑' k : ℕ, (k : ℝ) ^ (-γ) := by
      simpa using hs.le_tsum 1 (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith [show (0 : ℝ) < (1 : ℝ) ^ (-γ) by positivity]
  refine ⟨∑' k : ℕ, (k : ℝ) ^ (-γ), hC_pos, fun n hn ↦ ?_⟩
  have h1 := card_hyperbolicCross_le_sum_rpow hr₁ hr₂ hn hγ.le
  have hsum : ∑ k₂ ∈ Finset.Icc r₂ ⌊n⌋₊, (k₂ : ℝ) ^ (-γ) ≤ ∑' k : ℕ, (k : ℝ) ^ (-γ) :=
    hs.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ n)]

/-- Logarithmic-linear cardinality bound for `hyperbolicCross` at $\gamma = 1$:
there exists $C > 0$ such that $|\mathcal{H}(r_1, r_2, n, 1)| \le C n \log n$ for all $n \ge 2$. -/
theorem card_hyperbolicCross_le_of_eq_one {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n → ((hyperbolicCross r₁ r₂ n 1).card : ℝ) ≤ C * n * Real.log n := by
  refine ⟨3, by positivity, fun n hn ↦ ?_⟩
  have h1 := card_hyperbolicCross_le_sum_rpow hr₁ hr₂ (by linarith) le_rfl
  have hsub : Finset.Icc r₂ ⌊n⌋₊ ⊆
      (Finset.Icc 1 ⌊n⌋₊).filter (fun k : ℕ ↦ (1 : ℝ) ≤ (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hr₂.trans hk.1, hk.2⟩, by exact_mod_cast hr₂.trans hk.1⟩
  have hsum : ∑ k₂ ∈ Finset.Icc r₂ ⌊n⌋₊, (k₂ : ℝ) ^ (-1 : ℝ) ≤ 3 * Real.log n :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_rpow_neg_one_filter_le le_rfl hn)
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ n)]

/-! ### 3. Weighted Hyperbolic-Cross and Outer-Complement Double Sums -/

/-- Shifted two-dimensional hyperbolic cross lattice set
$\mathcal{S}(r_1, r_2, n, \gamma) = \{(l, m) \in [0, \lfloor n \rfloor]^2 :
(l + r_1)(m + r_2)^{\gamma} \le n\}$. -/
noncomputable def hyperbolicCrossShift (r₁ r₂ : ℕ) (n γ : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 0 ⌊n⌋₊) ×ˢ (Finset.Icc 0 ⌊n⌋₊)).filter
    (fun p ↦ ((p.1 + r₁ : ℕ) : ℝ) * ((p.2 + r₂ : ℕ) : ℝ) ^ γ ≤ n)

/-- Definitional unfolding of `hyperbolicCrossShift`. -/
lemma hyperbolicCrossShift_def (r₁ r₂ : ℕ) (n γ : ℝ) :
    hyperbolicCrossShift r₁ r₂ n γ =
      ((Finset.Icc 0 ⌊n⌋₊) ×ˢ (Finset.Icc 0 ⌊n⌋₊)).filter
        (fun p ↦ ((p.1 + r₁ : ℕ) : ℝ) * ((p.2 + r₂ : ℕ) : ℝ) ^ γ ≤ n) :=
  rfl

/-- Membership characterization of `hyperbolicCrossShift` when $r_1, r_2 \ge 1$ and
$\gamma \ge 1$. -/
@[simp, grind =]
theorem mem_hyperbolicCrossShift_iff {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {n γ : ℝ} (hγ : 1 ≤ γ) {p : ℕ × ℕ} :
    p ∈ hyperbolicCrossShift r₁ r₂ n γ ↔
      ((p.1 + r₁ : ℕ) : ℝ) * ((p.2 + r₂ : ℕ) : ℝ) ^ γ ≤ n := by
  rw [hyperbolicCrossShift_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun hprod ↦ ⟨⟨⟨Nat.zero_le _, ?_⟩, ⟨Nat.zero_le _, ?_⟩⟩, hprod⟩⟩
  · have hp1 : (1 : ℝ) ≤ ((p.1 + r₁ : ℕ) : ℝ) :=
      by exact_mod_cast hr₁.trans (Nat.le_add_left r₁ p.1)
    have hp2 : (1 : ℝ) ≤ ((p.2 + r₂ : ℕ) : ℝ) :=
      by exact_mod_cast hr₂.trans (Nat.le_add_left r₂ p.2)
    have hpow1 : (1 : ℝ) ≤ ((p.2 + r₂ : ℕ) : ℝ) ^ γ := Real.one_le_rpow hp2 (by linarith)
    have hp1_le : (p.1 : ℝ) ≤ n := by
      calc (p.1 : ℝ) ≤ ((p.1 + r₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right p.1 r₁
        _ ≤ ((p.1 + r₁ : ℕ) : ℝ) * ((p.2 + r₂ : ℕ) : ℝ) ^ γ :=
            le_mul_of_one_le_right (by linarith) hpow1
        _ ≤ n := hprod
    exact Nat.le_floor hp1_le
  · have hp1 : (1 : ℝ) ≤ ((p.1 + r₁ : ℕ) : ℝ) :=
      by exact_mod_cast hr₁.trans (Nat.le_add_left r₁ p.1)
    have hp2 : (1 : ℝ) ≤ ((p.2 + r₂ : ℕ) : ℝ) :=
      by exact_mod_cast hr₂.trans (Nat.le_add_left r₂ p.2)
    have hpow_ge : ((p.2 + r₂ : ℕ) : ℝ) ≤ ((p.2 + r₂ : ℕ) : ℝ) ^ γ :=
      Real.self_le_rpow_of_one_le hp2 hγ
    have hp2_le : (p.2 : ℝ) ≤ n := by
      calc (p.2 : ℝ) ≤ ((p.2 + r₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right p.2 r₂
        _ ≤ ((p.2 + r₂ : ℕ) : ℝ) ^ γ := hpow_ge
        _ ≤ ((p.1 + r₁ : ℕ) : ℝ) * ((p.2 + r₂ : ℕ) : ℝ) ^ γ :=
            le_mul_of_one_le_left (by positivity) hp1
        _ ≤ n := hprod
    exact Nat.le_floor hp2_le

private lemma sum_Icc_shift_rpow_le_of_neg_one_lt {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (hθ : -1 < θ) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r : ℕ) : ℝ) ^ θ ≤ C * n ^ (θ + 1) := by
  obtain ⟨C, hC, hIcc⟩ := sum_rpow_Icc_le_of_neg_one_lt hθ
  have hθ1 : 0 < θ + 1 := by linarith
  refine ⟨C * (1 + (r : ℝ)) ^ (θ + 1), by positivity, fun n hn ↦ ?_⟩
  have himg : (Finset.Icc 0 ⌊n⌋₊).image (· + r) ⊆ Finset.Icc 1 (⌊n⌋₊ + r) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨l, hl, rfl⟩
    rw [Finset.mem_Icc] at hl ⊢
    omega
  have hsub : ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r : ℕ) : ℝ) ^ θ ≤
      ∑ k ∈ Finset.Icc 1 (⌊n⌋₊ + r), (k : ℝ) ^ θ := by
    rw [← Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ) ^ θ) (g := (· + r))
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
  have hbound := hIcc 1 (⌊n⌋₊ + r) le_rfl (by omega)
  have hcast : ((⌊n⌋₊ + r : ℕ) : ℝ) ≤ (1 + (r : ℝ)) * n := by
    push_cast
    have hfl : (⌊n⌋₊ : ℝ) ≤ n := Nat.floor_le (by linarith)
    nlinarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
  have hpow : ((⌊n⌋₊ + r : ℕ) : ℝ) ^ (θ + 1) ≤ (1 + (r : ℝ)) ^ (θ + 1) * n ^ (θ + 1) := by
    have hnn : (0 : ℝ) ≤ ((⌊n⌋₊ + r : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((⌊n⌋₊ + r : ℕ) : ℝ) ^ (θ + 1)
        ≤ ((1 + (r : ℝ)) * n) ^ (θ + 1) := Real.rpow_le_rpow hnn hcast hθ1.le
      _ = (1 + (r : ℝ)) ^ (θ + 1) * n ^ (θ + 1) := Real.mul_rpow (by positivity) (by linarith)
  calc ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r : ℕ) : ℝ) ^ θ
      ≤ C * ((⌊n⌋₊ + r : ℕ) : ℝ) ^ (θ + 1) := hsub.trans hbound
    _ ≤ C * ((1 + (r : ℝ)) ^ (θ + 1) * n ^ (θ + 1)) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = C * (1 + (r : ℝ)) ^ (θ + 1) * n ^ (θ + 1) := by ring

private lemma sum_Icc_shift_inv_le_log {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r : ℕ) : ℝ) ^ (-1 : ℝ) ≤ C * Real.log n := by
  obtain ⟨C, hC, hlog⟩ := log_floor_add_le_const_mul_log hr
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  simp_rw [Real.rpow_neg_one]
  have himg : (Finset.Icc 0 ⌊n⌋₊).image (· + r) ⊆ Finset.Icc 1 (⌊n⌋₊ + r) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨l, hl, rfl⟩
    rw [Finset.mem_Icc] at hl ⊢
    omega
  have hsub : ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, (((l + r : ℕ) : ℝ))⁻¹ ≤
      ∑ k ∈ Finset.Icc 1 (⌊n⌋₊ + r), ((k : ℝ))⁻¹ := by
    rw [← Finset.sum_image (f := fun k : ℕ ↦ ((k : ℝ))⁻¹) (g := (· + r))
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
  have hbound := sum_inv_Icc_le_one_add_log (a := 1) (b := ⌊n⌋₊ + r) le_rfl (by omega)
  simp only [Nat.cast_one, div_one] at hbound
  exact (hsub.trans hbound).trans (hlog n hn)

private lemma sum_hyperbolicCrossShift_le_product (r₁ r₂ : ℕ) (n γ b : ℝ) :
    ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ, ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ b ≤
      (∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2)) *
        (∑ m ∈ Finset.Icc 0 ⌊n⌋₊, ((m + r₂ : ℕ) : ℝ) ^ b) := by
  have hsub : hyperbolicCrossShift r₁ r₂ n γ ⊆ (Finset.Icc 0 ⌊n⌋₊) ×ˢ (Finset.Icc 0 ⌊n⌋₊) :=
    Finset.filter_subset _ _
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ, ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ b
      ≤ ∑ p ∈ (Finset.Icc 0 ⌊n⌋₊) ×ˢ (Finset.Icc 0 ⌊n⌋₊),
          ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ b :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2)) *
          (∑ m ∈ Finset.Icc 0 ⌊n⌋₊, ((m + r₂ : ℕ) : ℝ) ^ b) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only
        exact (Finset.mul_sum _ _ _).symm

private lemma add_half_mul_add_rpow_le {r : ℕ} (hr : 1 ≤ r) (m : ℕ) (d : ℝ) :
    ((m : ℝ) + 1 / 2) * ((m + r : ℕ) : ℝ) ^ d ≤ ((m + r : ℕ) : ℝ) ^ (d + 1) := by
  have hm_pos : (0 : ℝ) < ((m + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + r)
  have hm_le : (m : ℝ) + 1 / 2 ≤ ((m + r : ℕ) : ℝ) := by
    push_cast
    linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
  calc ((m : ℝ) + 1 / 2) * ((m + r : ℕ) : ℝ) ^ d
      ≤ ((m + r : ℕ) : ℝ) * ((m + r : ℕ) : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hm_pos.le d)
    _ = ((m + r : ℕ) : ℝ) ^ (d + 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one (((m + r : ℕ) : ℝ))]
        rw [← Real.rpow_add hm_pos, add_comm 1 d]

/-- Weighted double sum over `hyperbolicCrossShift` when $b < -1$: bounded by $C n^2$. -/
theorem sum_hyperbolicCrossShift_le_of_lt_neg_one (r₁ : ℕ) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (γ : ℝ)
    {b : ℝ} (hb : b < -1) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ, ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ b ≤
        C * n ^ 2 := by
  obtain ⟨C₁, hC₁, hL⟩ := sum_add_half_rpow_floor_le_of_neg_one_lt (α := 1) (by norm_num)
  have hs := summable_nat_add_rpow_of_lt_neg_one hb r₂ hr₂
  have hC₂ : 0 < ∑' m : ℕ, ((m + r₂ : ℕ) : ℝ) ^ b := by
    have h0 : 0 < ((0 + r₂ : ℕ) : ℝ) ^ b := by
      exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < 0 + r₂)) b
    exact h0.trans_le (hs.le_tsum 0 fun _ _ ↦ by positivity)
  refine ⟨C₁ * ∑' m : ℕ, ((m + r₂ : ℕ) : ℝ) ^ b, by positivity, fun n hn ↦ ?_⟩
  have h1 : ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) ≤ C₁ * n ^ 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_one, Real.rpow_two] using
      hL n (by linarith)
  have h2 : ∑ m ∈ Finset.Icc 0 ⌊n⌋₊, ((m + r₂ : ℕ) : ℝ) ^ b ≤
      ∑' m : ℕ, ((m + r₂ : ℕ) : ℝ) ^ b :=
    hs.sum_le_tsum _ fun _ _ ↦ by positivity
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ, ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ b
      ≤ (∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2)) *
          (∑ m ∈ Finset.Icc 0 ⌊n⌋₊, ((m + r₂ : ℕ) : ℝ) ^ b) :=
        sum_hyperbolicCrossShift_le_product r₁ r₂ n γ b
    _ ≤ (C₁ * n ^ 2) * (∑' m : ℕ, ((m + r₂ : ℕ) : ℝ) ^ b) :=
        mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = C₁ * (∑' m : ℕ, ((m + r₂ : ℕ) : ℝ) ^ b) * n ^ 2 := by ring

/-- Weighted double sum over `hyperbolicCrossShift` with factor $(p_2 + 1/2)(p_2 + r_2)^{b - 1}$
when $b < -1$: bounded by $C n^2$. -/
theorem sum_hyperbolicCrossShift_mul_add_half_le_of_lt_neg_one (r₁ : ℕ) {r₂ : ℕ} (hr₂ : 1 ≤ r₂)
    (γ : ℝ) {b : ℝ} (hb : b < -1) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * (((p.2 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) ≤
          C * n ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := sum_hyperbolicCrossShift_le_of_lt_neg_one r₁ hr₂ γ hb
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * (((p.2 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (b - 1))
      ≤ ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
          ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ b := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [sub_add_cancel] using add_half_mul_add_rpow_le hr₂ p.2 (b - 1)
    _ ≤ C * n ^ 2 := hbd n hn

/-- Weighted double sum over `hyperbolicCrossShift` at the critical exponent $b = -1$:
bounded by $C n^2 \log n$. -/
theorem sum_hyperbolicCrossShift_le_of_eq_neg_one (r₁ : ℕ) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (γ : ℝ) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ, ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (-1 : ℝ) ≤
        C * n ^ 2 * Real.log n := by
  obtain ⟨C₁, hC₁, hL⟩ := sum_add_half_rpow_floor_le_of_neg_one_lt (α := 1) (by norm_num)
  obtain ⟨C₂, hC₂, hR⟩ := sum_Icc_shift_inv_le_log hr₂
  refine ⟨C₁ * C₂, by positivity, fun n hn ↦ ?_⟩
  have h1 : ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) ≤ C₁ * n ^ 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_one, Real.rpow_two] using
      hL n (by linarith)
  have h2 : ∑ m ∈ Finset.Icc 0 ⌊n⌋₊, ((m + r₂ : ℕ) : ℝ) ^ (-1 : ℝ) ≤ C₂ * Real.log n :=
    hR n hn
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (-1 : ℝ)
      ≤ (∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2)) *
          (∑ m ∈ Finset.Icc 0 ⌊n⌋₊, ((m + r₂ : ℕ) : ℝ) ^ (-1 : ℝ)) :=
        sum_hyperbolicCrossShift_le_product r₁ r₂ n γ (-1)
    _ ≤ (C₁ * n ^ 2) * (C₂ * Real.log n) :=
        mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = C₁ * C₂ * n ^ 2 * Real.log n := by ring

/-- Weighted double sum over `hyperbolicCrossShift` with factor $(p_2 + 1/2)(p_2 + r_2)^{-2}$:
bounded by $C n^2 \log n$. -/
theorem sum_hyperbolicCrossShift_mul_add_half_le_of_eq_neg_one (r₁ : ℕ) {r₂ : ℕ} (hr₂ : 1 ≤ r₂)
    (γ : ℝ) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * (((p.2 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (-2 : ℝ)) ≤
          C * n ^ 2 * Real.log n := by
  obtain ⟨C, hC, hbd⟩ := sum_hyperbolicCrossShift_le_of_eq_neg_one r₁ hr₂ γ
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * (((p.2 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (-2 : ℝ))
      ≤ ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
          ((p.1 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (-1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [show (-2 : ℝ) + 1 = -1 by norm_num] using add_half_mul_add_rpow_le hr₂ p.2 (-2)
    _ ≤ C * n ^ 2 * Real.log n := hbd n hn

private lemma sum_hyperbolicCrossShift_outer_reduction {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) {γ b c : ℝ} (hγ : 0 < γ) (hb : -1 < b) :
    ∃ C₁ > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c * ((p.2 + r₂ : ℕ) : ℝ) ^ b ≤
          C₁ * n ^ ((b + 1) / γ) *
            ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (1 + c - (b + 1) / γ) := by
  obtain ⟨C₁, hC₁, hIcc⟩ := sum_rpow_Icc_le_of_neg_one_lt hb
  refine ⟨C₁, hC₁, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  rw [hyperbolicCrossShift_def, Finset.sum_filter, Finset.sum_product]
  have hinner : ∀ l ∈ Finset.Icc 0 ⌊n⌋₊,
      (∑ m ∈ Finset.Icc 0 ⌊n⌋₊,
        if ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ ≤ n then
          ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ c * ((m + r₂ : ℕ) : ℝ) ^ b else 0) ≤
        C₁ * n ^ ((b + 1) / γ) * ((l + r₁ : ℕ) : ℝ) ^ (1 + c - (b + 1) / γ) := by
    intro l _
    set L : ℝ := ((l + r₁ : ℕ) : ℝ)
    have hL_pos : 0 < L := by dsimp [L]; exact Nat.cast_pos.mpr (by omega)
    have hrewrite :
        (∑ m ∈ Finset.Icc 0 ⌊n⌋₊,
          if L * ((m + r₂ : ℕ) : ℝ) ^ γ ≤ n then
            ((l : ℝ) + 1 / 2) * L ^ c * ((m + r₂ : ℕ) : ℝ) ^ b else 0) =
          ((l : ℝ) + 1 / 2) * L ^ c *
            ∑ m ∈ (Finset.Icc 0 ⌊n⌋₊).filter (fun m : ℕ ↦ L * ((m + r₂ : ℕ) : ℝ) ^ γ ≤ n),
              ((m + r₂ : ℕ) : ℝ) ^ b := by
      rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hrewrite]
    by_cases hnL : n < L
    · have hemp : (Finset.Icc 0 ⌊n⌋₊).filter
          (fun m : ℕ ↦ L * ((m + r₂ : ℕ) : ℝ) ^ γ ≤ n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _ hm
        have hm1 : (1 : ℝ) ≤ ((m + r₂ : ℕ) : ℝ) := by
          exact_mod_cast hr₂.trans (Nat.le_add_left r₂ m)
        have hpow1 : (1 : ℝ) ≤ ((m + r₂ : ℕ) : ℝ) ^ γ := Real.one_le_rpow hm1 hγ.le
        linarith [le_mul_of_one_le_right hL_pos.le hpow1]
      rw [hemp, Finset.sum_empty, mul_zero]
      positivity
    · push Not at hnL
      set B : ℝ := (n / L) ^ (1 / γ)
      have h1nL : 1 ≤ n / L := (one_le_div hL_pos).mpr hnL
      have h1B : 1 ≤ B := Real.one_le_rpow h1nL (one_div_nonneg.mpr hγ.le)
      have hB_fl : 1 ≤ ⌊B⌋₊ := one_le_natFloor h1B
      let S := (Finset.Icc 0 ⌊n⌋₊).filter (fun m : ℕ ↦ L * ((m + r₂ : ℕ) : ℝ) ^ γ ≤ n)
      have himg : S.image (· + r₂) ⊆ Finset.Icc 1 ⌊B⌋₊ := by
        intro k hk
        rw [Finset.mem_image] at hk
        rcases hk with ⟨m, hm, rfl⟩
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_Icc]
        refine ⟨hr₂.trans (Nat.le_add_left r₂ m), Nat.le_floor ?_⟩
        have hdiv : ((m + r₂ : ℕ) : ℝ) ^ γ ≤ n / L := (le_div_iff₀' hL_pos).mpr hm.2
        have hpow := Real.rpow_le_rpow (by positivity) hdiv (one_div_nonneg.mpr hγ.le)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ.ne', Real.rpow_one] at hpow
      have hinj : ∑ m ∈ S, ((m + r₂ : ℕ) : ℝ) ^ b ≤ ∑ k ∈ Finset.Icc 1 ⌊B⌋₊, (k : ℝ) ^ b := by
        rw [← Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ) ^ b) (g := (· + r₂))
          (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
      have hB_pow_le : (⌊B⌋₊ : ℝ) ^ (b + 1) ≤ B ^ (b + 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) (by linarith)
      have hsum_m : ∑ m ∈ S, ((m + r₂ : ℕ) : ℝ) ^ b ≤ C₁ * B ^ (b + 1) :=
        hinj.trans ((hIcc 1 ⌊B⌋₊ le_rfl hB_fl).trans (mul_le_mul_of_nonneg_left hB_pow_le hC₁.le))
      have hB_pow : B ^ (b + 1) = n ^ ((b + 1) / γ) * L ^ (-((b + 1) / γ)) := by
        dsimp [B]
        rw [← Real.rpow_mul (div_nonneg hn_pos.le hL_pos.le), one_div_mul_eq_div,
          Real.div_rpow hn_pos.le hL_pos.le, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
      have hL_comb := add_half_mul_add_rpow_le hr₁ l (c - (b + 1) / γ)
      rw [show c - (b + 1) / γ + 1 = 1 + c - (b + 1) / γ by ring] at hL_comb
      calc ((l : ℝ) + 1 / 2) * L ^ c * ∑ m ∈ S, ((m + r₂ : ℕ) : ℝ) ^ b
          ≤ ((l : ℝ) + 1 / 2) * L ^ c * (C₁ * B ^ (b + 1)) :=
            mul_le_mul_of_nonneg_left hsum_m (by positivity)
        _ = C₁ * n ^ ((b + 1) / γ) * (((l : ℝ) + 1 / 2) * (L ^ c * L ^ (-((b + 1) / γ)))) := by
            rw [hB_pow]; ring
        _ = C₁ * n ^ ((b + 1) / γ) * (((l : ℝ) + 1 / 2) * L ^ (c - (b + 1) / γ)) := by
            rw [← Real.rpow_add hL_pos, ← sub_eq_add_neg]
        _ ≤ C₁ * n ^ ((b + 1) / γ) * L ^ (1 + c - (b + 1) / γ) :=
            mul_le_mul_of_nonneg_left hL_comb (by positivity)
  calc ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ∑ m ∈ Finset.Icc 0 ⌊n⌋₊,
        (if ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ ≤ n then
          ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ c * ((m + r₂ : ℕ) : ℝ) ^ b else 0)
      ≤ ∑ l ∈ Finset.Icc 0 ⌊n⌋₊,
          C₁ * n ^ ((b + 1) / γ) * ((l + r₁ : ℕ) : ℝ) ^ (1 + c - (b + 1) / γ) :=
        Finset.sum_le_sum hinner
    _ = C₁ * n ^ ((b + 1) / γ) *
          ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (1 + c - (b + 1) / γ) :=
        (Finset.mul_sum _ _ _).symm

/-- Weighted double sum over `hyperbolicCrossShift` when $b > -1$ and the outer exponent
$\theta = 1 + c - (b + 1)/\gamma$ satisfies $\theta > -1$: bounded by $C n^{2 + c}$. -/
theorem sum_hyperbolicCrossShift_le_of_neg_one_lt {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {γ b c : ℝ} (hγ : 0 < γ) (hb : -1 < b) (hθ : -1 < 1 + c - (b + 1) / γ) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c * ((p.2 + r₂ : ℕ) : ℝ) ^ b ≤
          C * n ^ (2 + c) := by
  obtain ⟨C₁, hC₁, hred⟩ := sum_hyperbolicCrossShift_outer_reduction (c := c) hr₁ hr₂ hγ hb
  obtain ⟨C₂, hC₂, hout⟩ := sum_Icc_shift_rpow_le_of_neg_one_lt hr₁ hθ
  refine ⟨C₁ * C₂, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c * ((p.2 + r₂ : ℕ) : ℝ) ^ b
      ≤ C₁ * n ^ ((b + 1) / γ) *
          ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (1 + c - (b + 1) / γ) := hred n hn
    _ ≤ C₁ * n ^ ((b + 1) / γ) * (C₂ * n ^ (1 + c - (b + 1) / γ + 1)) :=
        mul_le_mul_of_nonneg_left (hout n hn) (by positivity)
    _ = C₁ * C₂ * (n ^ ((b + 1) / γ) * n ^ (1 + c - (b + 1) / γ + 1)) := by ring
    _ = C₁ * C₂ * n ^ (2 + c) := by
        rw [← Real.rpow_add hn_pos, show (b + 1) / γ + (1 + c - (b + 1) / γ + 1) = 2 + c by ring]

/-- Weighted double sum over `hyperbolicCrossShift` when $b > -1$ and the outer exponent
$\theta = 1 + c - (b + 1)/\gamma$ equals $-1$: bounded by $C n^{2 + c} \log n$. -/
theorem sum_hyperbolicCrossShift_le_log_of_neg_one_lt {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {γ b c : ℝ} (hγ : 0 < γ) (hb : -1 < b) (hθ : 1 + c - (b + 1) / γ = -1) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c * ((p.2 + r₂ : ℕ) : ℝ) ^ b ≤
          C * n ^ (2 + c) * Real.log n := by
  obtain ⟨C₁, hC₁, hred⟩ := sum_hyperbolicCrossShift_outer_reduction (c := c) hr₁ hr₂ hγ hb
  obtain ⟨C₂, hC₂, hout⟩ := sum_Icc_shift_inv_le_log hr₁
  refine ⟨C₁ * C₂, by positivity, fun n hn ↦ ?_⟩
  have hexp : (b + 1) / γ = 2 + c := by linarith
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c * ((p.2 + r₂ : ℕ) : ℝ) ^ b
      ≤ C₁ * n ^ ((b + 1) / γ) *
          ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (1 + c - (b + 1) / γ) := hred n hn
    _ = C₁ * n ^ (2 + c) * ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (-1 : ℝ) := by
        rw [hθ, hexp]
    _ ≤ C₁ * n ^ (2 + c) * (C₂ * Real.log n) :=
        mul_le_mul_of_nonneg_left (hout n hn) (by positivity)
    _ = C₁ * C₂ * n ^ (2 + c) * Real.log n := by ring

/-- Weighted double sum over `hyperbolicCrossShift` with factor $(p_2 + 1/2)(p_2 + r_2)^{b - 1}$
when $b > -1$ and $1 + c - (b + 1)/\gamma > -1$: bounded by $C n^{2 + c}$. -/
theorem sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) {γ b c : ℝ} (hγ : 0 < γ) (hb : -1 < b)
    (hθ : -1 < 1 + c - (b + 1) / γ) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c *
          (((p.2 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) ≤ C * n ^ (2 + c) := by
  obtain ⟨C, hC, hbd⟩ := sum_hyperbolicCrossShift_le_of_neg_one_lt hr₁ hr₂ hγ hb hθ
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c *
          (((p.2 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (b - 1))
      ≤ ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
          ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c * ((p.2 + r₂ : ℕ) : ℝ) ^ b := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [sub_add_cancel] using add_half_mul_add_rpow_le hr₂ p.2 (b - 1)
    _ ≤ C * n ^ (2 + c) := hbd n hn

/-- Weighted double sum over `hyperbolicCrossShift` with factor $(p_2 + 1/2)(p_2 + r_2)^{b - 1}$
when $b > -1$ and $1 + c - (b + 1)/\gamma = -1$: bounded by $C n^{2 + c} \log n$. -/
theorem sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) {γ b c : ℝ} (hγ : 0 < γ) (hb : -1 < b)
    (hθ : 1 + c - (b + 1) / γ = -1) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c *
          (((p.2 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) ≤
            C * n ^ (2 + c) * Real.log n := by
  obtain ⟨C, hC, hbd⟩ := sum_hyperbolicCrossShift_le_log_of_neg_one_lt hr₁ hr₂ hγ hb hθ
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  calc ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
        ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c *
          (((p.2 : ℝ) + 1 / 2) * ((p.2 + r₂ : ℕ) : ℝ) ^ (b - 1))
      ≤ ∑ p ∈ hyperbolicCrossShift r₁ r₂ n γ,
          ((p.1 : ℝ) + 1 / 2) * ((p.1 + r₁ : ℕ) : ℝ) ^ c * ((p.2 + r₂ : ℕ) : ℝ) ^ b := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [sub_add_cancel] using add_half_mul_add_rpow_le hr₂ p.2 (b - 1)
    _ ≤ C * n ^ (2 + c) * Real.log n := hbd n hn

private lemma sum_Icc_mul_tsum_ite_hyperbolic_outer_reduction {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) {γ a₁ a₂ : ℝ} (hγ : 0 < γ) (ha₂ : 2 < a₂) :
    ∃ C₀ > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ≤
        C₀ * n ^ ((2 - a₂) / γ) *
          ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (1 - a₁ + (a₂ - 2) / γ) := by
  have hα : 1 - a₂ < -1 := by linarith
  obtain ⟨C₁, hC₁, hite⟩ := tsum_add_half_ite_lt_le_of_lt_neg_one hα r₂ hr₂
  obtain ⟨C₂, hC₂, htail⟩ := tsum_nat_add_rpow_le_of_lt_neg_one hα
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  have hinner : ∀ l ∈ Finset.Icc 0 ⌊n⌋₊,
      ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ≤
        max C₁ C₂ * n ^ ((2 - a₂) / γ) *
          ((l + r₁ : ℕ) : ℝ) ^ (1 - a₁ + (a₂ - 2) / γ) := by
    intro l _
    set L : ℝ := ((l + r₁ : ℕ) : ℝ)
    set x : ℝ := (n / L) ^ (1 / γ)
    have hL_pos : 0 < L := by dsimp [L]; exact Nat.cast_pos.mpr (by omega)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos (div_pos hn_pos hL_pos) _
    have hiff : ∀ m : ℕ, n < L * ((m + r₂ : ℕ) : ℝ) ^ γ ↔ x < ((m + r₂ : ℕ) : ℝ) := by
      intro m
      rw [← div_lt_iff₀' hL_pos]
      constructor
      · intro hm
        have hpow := Real.rpow_lt_rpow (div_pos hn_pos hL_pos).le hm (one_div_pos.mpr hγ)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ.ne', Real.rpow_one] at hpow
      · intro hm
        have hpow := Real.rpow_lt_rpow hx_pos.le hm hγ
        dsimp [x] at hpow
        rwa [← Real.rpow_mul (div_pos hn_pos hL_pos).le, one_div_mul_cancel hγ.ne',
          Real.rpow_one] at hpow
    have htsum_eq :
        (∑' m : ℕ, if n < L * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) =
          ∑' m : ℕ, if x < ((m + r₂ : ℕ) : ℝ)
            then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0 := by
      congr 1; ext m; simp only [hiff m]
    have htsum_bd :
        (∑' m : ℕ, if x < ((m + r₂ : ℕ) : ℝ)
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ≤
          max C₁ C₂ * x ^ (2 - a₂) := by
      rcases le_or_gt 1 x with hx1 | hx1
      · have hbd1 := hite x hx1
        rw [show (1 - a₂) - 1 = -a₂ by ring, show (1 - a₂) + 1 = 2 - a₂ by ring] at hbd1
        exact hbd1.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _))
      · have hs_full := summable_nat_add_rpow_of_lt_neg_one hα r₂ hr₂
        have hterm : ∀ m : ℕ,
            (if x < ((m + r₂ : ℕ) : ℝ)
              then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ≤
              ((m + r₂ : ℕ) : ℝ) ^ (1 - a₂) := by
          intro m
          split_ifs
          · simpa [show -a₂ + 1 = 1 - a₂ by ring] using add_half_mul_add_rpow_le hr₂ m (-a₂)
          · positivity
        have hs_ite : Summable (fun m : ℕ ↦ if x < ((m + r₂ : ℕ) : ℝ)
            then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) :=
          Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hterm hs_full
        have hsum_full := (hs_ite.tsum_le_tsum hterm hs_full).trans (htail r₂ hr₂)
        have hr2_le : (r₂ : ℝ) ^ (1 - a₂ + 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hr₂) (by linarith)
        have h1_x : (1 : ℝ) ≤ x ^ (2 - a₂) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_pos hx1.le (by linarith)
        calc ∑' m : ℕ, (if x < ((m + r₂ : ℕ) : ℝ)
              then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0)
            ≤ C₂ * (r₂ : ℝ) ^ (1 - a₂ + 1) := hsum_full
          _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hr2_le hC₂.le
          _ ≤ C₂ * x ^ (2 - a₂) := mul_le_mul_of_nonneg_left h1_x hC₂.le
          _ ≤ max C₁ C₂ * x ^ (2 - a₂) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)
    have hx_pow : x ^ (2 - a₂) = n ^ ((2 - a₂) / γ) * L ^ ((a₂ - 2) / γ) := by
      dsimp [x]
      rw [← Real.rpow_mul (div_nonneg hn_pos.le hL_pos.le), one_div_mul_eq_div,
        Real.div_rpow hn_pos.le hL_pos.le, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le,
        show -((2 - a₂) / γ) = (a₂ - 2) / γ by ring]
    have hL_comb := add_half_mul_add_rpow_le hr₁ l (-a₁ + (a₂ - 2) / γ)
    rw [show -a₁ + (a₂ - 2) / γ + 1 = 1 - a₁ + (a₂ - 2) / γ by ring] at hL_comb
    calc ((l : ℝ) + 1 / 2) * L ^ (-a₁) *
          (∑' m : ℕ, if n < L * ((m + r₂ : ℕ) : ℝ) ^ γ
            then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0)
        ≤ ((l : ℝ) + 1 / 2) * L ^ (-a₁) * (max C₁ C₂ * x ^ (2 - a₂)) := by
          rw [htsum_eq]
          exact mul_le_mul_of_nonneg_left htsum_bd (by positivity)
      _ = max C₁ C₂ * n ^ ((2 - a₂) / γ) *
            (((l : ℝ) + 1 / 2) * (L ^ (-a₁) * L ^ ((a₂ - 2) / γ))) := by
          rw [hx_pow]; ring
      _ = max C₁ C₂ * n ^ ((2 - a₂) / γ) *
            (((l : ℝ) + 1 / 2) * L ^ (-a₁ + (a₂ - 2) / γ)) := by
          rw [← Real.rpow_add hL_pos]
      _ ≤ max C₁ C₂ * n ^ ((2 - a₂) / γ) * L ^ (1 - a₁ + (a₂ - 2) / γ) :=
          mul_le_mul_of_nonneg_left hL_comb (by positivity)
  calc ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0)
      ≤ ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, max C₁ C₂ * n ^ ((2 - a₂) / γ) *
          ((l + r₁ : ℕ) : ℝ) ^ (1 - a₁ + (a₂ - 2) / γ) :=
        Finset.sum_le_sum hinner
    _ = max C₁ C₂ * n ^ ((2 - a₂) / γ) *
          ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (1 - a₁ + (a₂ - 2) / γ) :=
        (Finset.mul_sum _ _ _).symm

/-- Outer-complement hyperbolic double sum bound when $a_2 > 2$ and
$1 - a_1 + (a_2 - 2)/\gamma > -1$: bounded by $C n^{2 - a_1}$. -/
theorem sum_Icc_mul_tsum_ite_hyperbolic_le {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {γ a₁ a₂ : ℝ} (hγ : 0 < γ) (ha₂ : 2 < a₂) (hθ : -1 < 1 - a₁ + (a₂ - 2) / γ) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ≤
        C * n ^ (2 - a₁) := by
  obtain ⟨C₀, hC₀, hred⟩ :=
    sum_Icc_mul_tsum_ite_hyperbolic_outer_reduction (a₁ := a₁) hr₁ hr₂ hγ ha₂
  obtain ⟨C₂, hC₂, hout⟩ := sum_Icc_shift_rpow_le_of_neg_one_lt hr₁ hθ
  refine ⟨C₀ * C₂, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  calc ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0)
      ≤ C₀ * n ^ ((2 - a₂) / γ) *
          ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (1 - a₁ + (a₂ - 2) / γ) := hred n hn
    _ ≤ C₀ * n ^ ((2 - a₂) / γ) * (C₂ * n ^ (1 - a₁ + (a₂ - 2) / γ + 1)) :=
        mul_le_mul_of_nonneg_left (hout n hn) (by positivity)
    _ = C₀ * C₂ * (n ^ ((2 - a₂) / γ) * n ^ (1 - a₁ + (a₂ - 2) / γ + 1)) := by ring
    _ = C₀ * C₂ * n ^ (2 - a₁) := by
        rw [← Real.rpow_add hn_pos]
        congr 2
        ring

/-- Outer-complement hyperbolic double sum bound when $a_2 > 2$ and
$1 - a_1 + (a_2 - 2)/\gamma = -1$: bounded by $C n^{2 - a_1} \log n$. -/
theorem sum_Icc_mul_tsum_ite_hyperbolic_le_log {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {γ a₁ a₂ : ℝ} (hγ : 0 < γ) (ha₂ : 2 < a₂) (hθ : 1 - a₁ + (a₂ - 2) / γ = -1) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ≤
        C * n ^ (2 - a₁) * Real.log n := by
  obtain ⟨C₀, hC₀, hred⟩ :=
    sum_Icc_mul_tsum_ite_hyperbolic_outer_reduction (a₁ := a₁) hr₁ hr₂ hγ ha₂
  obtain ⟨C₂, hC₂, hout⟩ := sum_Icc_shift_inv_le_log hr₁
  refine ⟨C₀ * C₂, by positivity, fun n hn ↦ ?_⟩
  have hexp : (2 - a₂) / γ = 2 - a₁ := by
    have hneg : (2 - a₂) / γ = -((a₂ - 2) / γ) := by ring
    linarith
  calc ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0)
      ≤ C₀ * n ^ ((2 - a₂) / γ) *
          ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (1 - a₁ + (a₂ - 2) / γ) := hred n hn
    _ = C₀ * n ^ (2 - a₁) * ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l + r₁ : ℕ) : ℝ) ^ (-1 : ℝ) := by
        rw [hθ, hexp]
    _ ≤ C₀ * n ^ (2 - a₁) * (C₂ * Real.log n) :=
        mul_le_mul_of_nonneg_left (hout n hn) (by positivity)
    _ = C₀ * C₂ * n ^ (2 - a₁) * Real.log n := by ring

/-! ### 4. Discrete Hölder Inequalities -/

/-- Finite discrete Hölder inequality for $s > 1$ with conjugate exponent $s / (s - 1)$:
$\sum_{i \in S} |a_i b_i| \le (\sum_{i \in S} |a_i|^s)^{1/s}
(\sum_{i \in S} |b_i|^{s/(s-1)})^{(s-1)/s}$. -/
theorem sum_mul_le_rpow_mul_rpow {ι : Type*} (S : Finset ι) (a b : ι → ℝ) {s : ℝ} (hs : 1 < s) :
    ∑ i ∈ S, |a i * b i| ≤
      (∑ i ∈ S, |a i| ^ s) ^ (1 / s) *
        (∑ i ∈ S, |b i| ^ (s / (s - 1))) ^ ((s - 1) / s) := by
  simpa [Real.conjExponent, abs_mul, one_div_div] using
    Real.inner_le_Lp_mul_Lq S (fun i ↦ |a i|) (fun i ↦ |b i|)
      (Real.HolderConjugate.conjExponent hs)

/-- Unconditional infinite-sum discrete Hölder inequality for $s > 1$ with conjugate exponent
$s / (s - 1)$. -/
theorem tsum_mul_le_rpow_mul_rpow {ι : Type*} (a b : ι → ℝ) {s : ℝ} (hs : 1 < s)
    (ha : Summable (fun i ↦ |a i| ^ s))
    (hb : Summable (fun i ↦ |b i| ^ (s / (s - 1)))) :
    Summable (fun i ↦ |a i * b i|) ∧
      ∑' i : ι, |a i * b i| ≤
        (∑' i : ι, |a i| ^ s) ^ (1 / s) *
          (∑' i : ι, |b i| ^ (s / (s - 1))) ^ ((s - 1) / s) := by
  simpa [Real.conjExponent, abs_mul, one_div_div] using
    Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
      (Real.HolderConjugate.conjExponent hs) (fun i ↦ abs_nonneg (a i))
      (fun i ↦ abs_nonneg (b i)) ha hb

/-- Endpoint $s = 1$ ($\ell^1$--$\ell^{\infty}$) discrete Hölder inequality: if $|a|$ is summable
and $|b_i| \le M$ everywhere ($0 \le M$), then $|a \cdot b|$ is summable and
$\sum'_i |a_i b_i| \le (\sum'_i |a_i|) M$. -/
theorem tsum_mul_le_tsum_mul_of_le {ι : Type*} (a b : ι → ℝ) (ha : Summable (fun i ↦ |a i|))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i, |b i| ≤ M) :
    Summable (fun i ↦ |a i * b i|) ∧
      ∑' i : ι, |a i * b i| ≤ (∑' i : ι, |a i|) * M := by
  have hterm : ∀ i, |a i * b i| ≤ M * |a i| := fun i ↦ by
    rw [abs_mul, mul_comm |a i|]
    exact mul_le_mul (hb i) le_rfl (abs_nonneg (a i)) hM
  have hsum : Summable (fun i ↦ |a i * b i|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm (ha.mul_left M)
  refine ⟨hsum, ?_⟩
  calc ∑' i : ι, |a i * b i| ≤ ∑' i : ι, M * |a i| :=
        hsum.tsum_le_tsum hterm (ha.mul_left M)
    _ = M * ∑' i : ι, |a i| := tsum_mul_left
    _ = (∑' i : ι, |a i|) * M := mul_comm _ _

end Real
