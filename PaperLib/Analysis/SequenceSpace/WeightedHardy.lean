/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.DiscreteHardy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Weighted Discrete Hardy Identities, Lower Bounds, and Optimality

This module develops the generalized weighted discrete Hardy inequality in one dimension over
`[RCLike 𝕜]` for arbitrary positive weights `(λ_n, g_n)`:

* **Remainder identity and Hardy inequality**: exact finite-horizon identity expressing
  `∑_{n=1}^N ‖A n - A (n - 1)‖^2 / λ_n - ∑_{n=1}^N w_n(λ, g) ‖A n‖^2` as a sum of squares plus a
  boundary term, yielding the weighted discrete Hardy inequality for `A ∈ C_c(ℕ₀)` with `A 0 = 0`.
* **Pointwise cutoff optimality criterion**: if `wtilde ≥ w(λ, g)` satisfies the weighted Hardy
  inequality and `(γ^N)` is a finitely supported cutoff sequence tending pointwise to `1` with
  vanishing weighted gradient energy, then `wtilde = w(λ, g)`.
* **Power weights (`g_n = n^β`)**: when `0 < β < 1` and `0 < λ_n ≤ λ_{n+1}`, we obtain the strict
  quadratic lower bound `(β (1 - β) / (2 n^2)) (1/λ_n + 1/λ_{n+1}) < w_n(λ, n^β)`, and for
  `0 < β ≤ 1 / 2` and `1 ≤ λ_n`, optimality of `w_n(λ, n^β)` via an unweighted logarithmic
  cutoff.

## Main declarations

* `SequenceSpace.hardyPotentialWeight`, `SequenceSpace.discrete_weighted_hardy_eq`,
  `SequenceSpace.discrete_weighted_hardy_le_finset`,
  `SequenceSpace.discrete_weighted_hardy_le_finsupp`,
  `SequenceSpace.discrete_weighted_hardy_optimal`.
* `SequenceSpace.hardyPotentialWeight_power_gt`, `SequenceSpace.discrete_weighted_hardy_power_lt`,
  `SequenceSpace.hardyPotentialWeight_power_optimal`.

## References

* Bikram Das, Atanu Manna, *On the improvements of Hardy and Copson inequalities*,
  arXiv:2209.02612 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped BigOperators Topology ComplexConjugate

namespace SequenceSpace

section WeightedDiscreteHardy

private lemma sum_Icc_one_eq_sum_range_wh {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) :=
  (Finset.sum_bij (fun n _ ↦ n + 1)
    (fun _ hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 1, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma finsupp_eq_zero_of_sup_lt_wh {𝕜 : Type*} [Zero 𝕜] (φ : ℕ →₀ 𝕜) {n : ℕ}
    (hn : φ.support.sup id < n) : φ n = 0 := by
  by_contra hne
  have hle : n ≤ φ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  omega

/-- Generalized weighted discrete Hardy potential `w_n(λ, g) = 1/λ_n + 1/λ_{n+1} -
g_{n-1}/(λ_n g_n) - g_{n+1}/(λ_{n+1} g_n)` for `n ≥ 1` (with `g_0 = 0` convention and `0` at
`n = 0`). -/
noncomputable def hardyPotentialWeight (lam g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else 1 / lam n + 1 / lam (n + 1) -
    (if n = 1 then 0 else g (n - 1) / (lam n * g n)) - g (n + 1) / (lam (n + 1) * g n)

theorem hardyPotentialWeight_def (lam g : ℕ → ℝ) (n : ℕ) :
    hardyPotentialWeight lam g n =
      if n = 0 then 0
      else 1 / lam n + 1 / lam (n + 1) -
        (if n = 1 then 0 else g (n - 1) / (lam n * g n)) - g (n + 1) / (lam (n + 1) * g n) :=
  (rfl)

@[simp]
theorem hardyPotentialWeight_zero (lam g : ℕ → ℝ) : hardyPotentialWeight lam g 0 = 0 := (rfl)

@[simp]
theorem hardyPotentialWeight_one (lam g : ℕ → ℝ) :
    hardyPotentialWeight lam g 1 =
      1 / lam 1 + 1 / lam 2 - g 2 / (lam 2 * g 1) := by
  simp [hardyPotentialWeight]

theorem hardyPotentialWeight_apply_of_two_le (lam g : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    hardyPotentialWeight lam g n =
      1 / lam n + 1 / lam (n + 1) - g (n - 1) / (lam n * g n) -
        g (n + 1) / (lam (n + 1) * g n) := by
  simp [hardyPotentialWeight, show n ≠ 0 by omega, show n ≠ 1 by omega]

theorem hardyPotentialWeight_eq_of_zero {lam g : ℕ → ℝ} (hg0 : g 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    hardyPotentialWeight lam g n =
      1 / lam n + 1 / lam (n + 1) - g (n - 1) / (lam n * g n) -
        g (n + 1) / (lam (n + 1) * g n) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [hardyPotentialWeight_one, hg0]
  · exact hardyPotentialWeight_apply_of_two_le lam g hgt

private lemma norm_sub_smul_sq {𝕜 : Type*} [RCLike 𝕜] (r s : ℝ) (u v : 𝕜) :
    ‖(r : 𝕜) * u - (s : 𝕜) * v‖ ^ 2 =
      r ^ 2 * ‖u‖ ^ 2 + s ^ 2 * ‖v‖ ^ 2 - 2 * r * s * RCLike.re (conj u * v) := by
  rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def]
  simp only [map_sub, RCLike.mul_re, RCLike.mul_im, RCLike.ofReal_re, RCLike.ofReal_im,
    RCLike.conj_re, RCLike.conj_im]
  ring

private lemma sub_norm_sq_eq {𝕜 : Type*} [RCLike 𝕜] (u v : 𝕜) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * RCLike.re (conj u * v) := by
  simpa only [RCLike.ofReal_one, one_mul, one_pow, mul_one] using norm_sub_smul_sq 1 1 u v

/-- **Generalized weighted discrete Hardy remainder identity** on a finite horizon `N`:
for `A : ℕ → 𝕜` with `A 0 = 0`, `lam n > 0`, `g n > 0` (`n ≥ 1`), the difference between
`∑_{n=1}^N ‖A n - A (n - 1)‖^2 / lam n` and `∑_{n=1}^N w_n(λ, g) ‖A n‖^2` equals the exact
positive square sum plus the boundary term `((g (N + 1) - g N) / (lam (N + 1) * g N)) * ‖A N‖^2`.
-/
theorem discrete_weighted_hardy_eq {𝕜 : Type*} [RCLike 𝕜] {lam g : ℕ → ℝ}
    (hlam : ∀ n ≥ 1, 0 < lam n) (hg : ∀ n ≥ 1, 0 < g n) {A : ℕ → 𝕜} (hA0 : A 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖A n - A (n - 1)‖ ^ 2 / lam n -
        ∑ n ∈ Finset.Icc 1 N, hardyPotentialWeight lam g n * ‖A n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 2 N,
          ‖(Real.sqrt (g (n - 1) / g n) : 𝕜) * A n -
              (Real.sqrt (g n / g (n - 1)) : 𝕜) * A (n - 1)‖ ^ 2 / lam n +
        (if N = 0 then 0 else (g (N + 1) - g N) / (lam (N + 1) * g N) * ‖A N‖ ^ 2) := by
  let h : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then g 1 else g n - g (n - 1)
  have hw_eq : ∀ n ≥ 1, hardyPotentialWeight lam g n =
      h n / (lam n * g n) - h (n + 1) / (lam (n + 1) * g n) := fun n hn ↦ by
    have hln : lam n ≠ 0 := (hlam n hn).ne'
    have hln1 : lam (n + 1) ≠ 0 := (hlam (n + 1) (by omega)).ne'
    have hgn : g n ≠ 0 := (hg n hn).ne'
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp only [hardyPotentialWeight_one, h, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.reduceEqDiff, Nat.add_sub_cancel]
      field_simp [hln, hln1, hgn]; ring
    · rw [hardyPotentialWeight_apply_of_two_le lam g hgt]
      simp only [h, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte,
        show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega, Nat.add_sub_cancel]
      field_simp [hln, hln1, hgn]; ring
  have hsum_w : ∑ n ∈ Finset.Icc 1 N, hardyPotentialWeight lam g n * ‖A n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N,
        (h n / (lam n * g n) * ‖A n‖ ^ 2 -
          (if n = 1 then 0 else h n / (lam n * g (n - 1)) * ‖A (n - 1)‖ ^ 2)) -
        (if N = 0 then 0 else h (N + 1) / (lam (N + 1) * g N) * ‖A N‖ ^ 2) := by
    cases N with
    | zero => simp
    | succ M =>
      have hsub1 : ∑ n ∈ Finset.Icc 1 (M + 1), hardyPotentialWeight lam g n * ‖A n‖ ^ 2 =
          ∑ n ∈ Finset.Icc 1 (M + 1), (h n / (lam n * g n) * ‖A n‖ ^ 2) -
            ∑ n ∈ Finset.Icc 1 (M + 1), (h (n + 1) / (lam (n + 1) * g n) * ‖A n‖ ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n hn ↦ by
          rw [hw_eq n (Finset.mem_Icc.1 hn).1, sub_mul]
      have hshift : ∑ n ∈ Finset.Icc 1 (M + 1), h (n + 1) / (lam (n + 1) * g n) * ‖A n‖ ^ 2 =
          ∑ n ∈ Finset.Icc 1 (M + 1),
              (if n = 1 then 0 else h n / (lam n * g (n - 1)) * ‖A (n - 1)‖ ^ 2) +
            h (M + 2) / (lam (M + 2) * g (M + 1)) * ‖A (M + 1)‖ ^ 2 := by
        rw [sum_Icc_one_eq_sum_range_wh (fun k ↦ h (k + 1) / (lam (k + 1) * g k) * ‖A k‖ ^ 2),
          sum_Icc_one_eq_sum_range_wh
            (fun k ↦ if k = 1 then 0 else h k / (lam k * g (k - 1)) * ‖A (k - 1)‖ ^ 2),
          Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [↓reduceIte, zero_add]
        have hcongr : ∑ x ∈ Finset.range M,
            h (x + 1 + 1) / (lam (x + 1 + 1) * g (x + 1)) * ‖A (x + 1)‖ ^ 2 =
            ∑ x ∈ Finset.range M,
              if x + 1 + 1 = 1 then 0
              else h (x + 1 + 1) / (lam (x + 1 + 1) * g (x + 1 + 1 - 1)) *
                ‖A (x + 1 + 1 - 1)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [show x + 1 + 1 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [hcongr]
        ring
      rw [hsub1, hshift, Finset.sum_sub_distrib]
      simp only [show M + 1 ≠ 0 by omega, ↓reduceIte]
      ring
  have hterm_1 : ‖A 1 - A 0‖ ^ 2 / lam 1 - (h 1 / (lam 1 * g 1) * ‖A 1‖ ^ 2 - 0) = 0 := by
    have hg1 : g 1 ≠ 0 := (hg 1 le_rfl).ne'
    have hl1 : lam 1 ≠ 0 := (hlam 1 le_rfl).ne'
    have hh1 : h 1 = g 1 := by simp [h]
    rw [hh1, hA0, sub_zero, sub_zero]
    field_simp [hl1, hg1]; ring
  have hterm_ge2 : ∀ n ≥ 2, ‖A n - A (n - 1)‖ ^ 2 / lam n -
      (h n / (lam n * g n) * ‖A n‖ ^ 2 - h n / (lam n * g (n - 1)) * ‖A (n - 1)‖ ^ 2) =
      ‖(Real.sqrt (g (n - 1) / g n) : 𝕜) * A n -
          (Real.sqrt (g n / g (n - 1)) : 𝕜) * A (n - 1)‖ ^ 2 / lam n := fun n hn ↦ by
    have hgn : 0 < g n := hg n (by omega)
    have hgn1 : 0 < g (n - 1) := hg (n - 1) (by omega)
    have hln : lam n ≠ 0 := (hlam n (by omega)).ne'
    have hratio1 : (Real.sqrt (g (n - 1) / g n)) ^ 2 = g (n - 1) / g n :=
      Real.sq_sqrt (div_nonneg hgn1.le hgn.le)
    have hratio2 : (Real.sqrt (g n / g (n - 1))) ^ 2 = g n / g (n - 1) :=
      Real.sq_sqrt (div_nonneg hgn.le hgn1.le)
    have hcross : Real.sqrt (g (n - 1) / g n) * Real.sqrt (g n / g (n - 1)) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hgn1.le hgn.le), div_mul_div_cancel₀ hgn.ne',
        div_self hgn1.ne', Real.sqrt_one]
    rw [sub_norm_sq_eq, norm_sub_smul_sq, hratio1, hratio2, mul_assoc 2, hcross, mul_one]
    have hh : h n = g n - g (n - 1) := by simp [h, show n ≠ 0 by omega, show n ≠ 1 by omega]
    rw [hh]
    field_simp [hln, hgn.ne', hgn1.ne']; ring
  cases N with
  | zero => simp
  | succ M =>
    rw [hsum_w]
    have hsplit : ∑ n ∈ Finset.Icc 1 (M + 1), (‖A n - A (n - 1)‖ ^ 2 / lam n -
          (h n / (lam n * g n) * ‖A n‖ ^ 2 -
            (if n = 1 then 0 else h n / (lam n * g (n - 1)) * ‖A (n - 1)‖ ^ 2))) =
        ∑ n ∈ Finset.Icc 2 (M + 1),
          ‖(Real.sqrt (g (n - 1) / g n) : 𝕜) * A n -
              (Real.sqrt (g n / g (n - 1)) : 𝕜) * A (n - 1)‖ ^ 2 / lam n := by
      have hcon : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hcon, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, hterm_1, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
      simp only [show n ≠ 1 by omega, ↓reduceIte]
      exact hterm_ge2 n hn2
    rw [Finset.sum_sub_distrib] at hsplit
    have hlast :
        (if M + 1 = 0 then 0 else h (M + 2) / (lam (M + 2) * g (M + 1)) * ‖A (M + 1)‖ ^ 2) =
        if M + 1 = 0 then 0
        else (g (M + 2) - g (M + 1)) / (lam (M + 2) * g (M + 1)) * ‖A (M + 1)‖ ^ 2 := by
      simp [h]
    linarith [hsplit, hlast]

/-- Finite-horizon weighted discrete Hardy inequality when `A N = 0` or `g` is non-decreasing. -/
theorem discrete_weighted_hardy_le_finset {𝕜 : Type*} [RCLike 𝕜] {lam g : ℕ → ℝ}
    (hlam : ∀ n ≥ 1, 0 < lam n) (hg : ∀ n ≥ 1, 0 < g n) {A : ℕ → 𝕜} (hA0 : A 0 = 0)
    (N : ℕ) (hbd : A N = 0 ∨ g N ≤ g (N + 1)) :
    ∑ n ∈ Finset.Icc 1 N, hardyPotentialWeight lam g n * ‖A n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ‖A n - A (n - 1)‖ ^ 2 / lam n := by
  have heq := discrete_weighted_hardy_eq hlam hg hA0 N
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 2 N,
      ‖(Real.sqrt (g (n - 1) / g n) : 𝕜) * A n -
          (Real.sqrt (g n / g (n - 1)) : 𝕜) * A (n - 1)‖ ^ 2 / lam n :=
    Finset.sum_nonneg fun n hn ↦ div_nonneg (sq_nonneg _)
      (hlam n (by have := (Finset.mem_Icc.1 hn).1; omega)).le
  have hbd_nonneg : 0 ≤
      (if N = 0 then 0 else (g (N + 1) - g N) / (lam (N + 1) * g N) * ‖A N‖ ^ 2) := by
    split_ifs with hN0
    · exact le_rfl
    · rcases hbd with hAN | hgN
      · simp [hAN]
      · exact mul_nonneg (div_nonneg (sub_nonneg.2 hgN)
          (mul_nonneg (hlam (N + 1) (by omega)).le (hg N (Nat.pos_of_ne_zero hN0)).le))
          (sq_nonneg _)
  linarith

/-- **Generalized weighted discrete Hardy inequality** (`A ∈ C_c(ℕ₀)` with `A 0 = 0`):
`∑' n, w_{n+1}(λ, g) * ‖A (n+1)‖^2 ≤ ∑' n, ‖A (n+1) - A n‖^2 / λ_{n+1}`. -/
theorem discrete_weighted_hardy_le_finsupp {𝕜 : Type*} [RCLike 𝕜] {lam g : ℕ → ℝ}
    (hlam : ∀ n ≥ 1, 0 < lam n) (hg : ∀ n ≥ 1, 0 < g n) {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) :
    ∑' n : ℕ, hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) := by
  let N : ℕ := A.support.sup id + 1
  have hzero_lhs : ∀ n ∉ Finset.range N,
      hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [finsupp_eq_zero_of_sup_lt_wh A (by omega : A.support.sup id < n + 1)]
  have hzero_rhs : ∀ n ∉ Finset.range N, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_wh A (by omega : A.support.sup id < n + 1),
        finsupp_eq_zero_of_sup_lt_wh A (by omega : A.support.sup id < n)]
  have hlhs_icc : ∑ n ∈ Finset.range N, hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, hardyPotentialWeight lam g k * ‖A k‖ ^ 2 := by
    rw [sum_Icc_one_eq_sum_range_wh (fun k ↦ hardyPotentialWeight lam g k * ‖A k‖ ^ 2) N]
  have hrhs_icc : ∑ n ∈ Finset.range N, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) =
      ∑ k ∈ Finset.Icc 1 N, ‖A k - A (k - 1)‖ ^ 2 / lam k := by
    rw [sum_Icc_one_eq_sum_range_wh (fun k ↦ ‖A k - A (k - 1)‖ ^ 2 / lam k) N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Nat.add_sub_cancel]
  rw [tsum_eq_sum hzero_lhs, tsum_eq_sum hzero_rhs, hlhs_icc, hrhs_icc]
  refine discrete_weighted_hardy_le_finset hlam hg hA0 N (Or.inl ?_)
  exact finsupp_eq_zero_of_sup_lt_wh A (by omega : A.support.sup id < N)

/-- **Optimality criterion** for `hardyPotentialWeight lam g`: if `wtilde ≥ w(λ, g)` satisfies the
weighted Hardy inequality on all `C_c(ℕ₀)` functions vanishing at `0`, and there exists a cutoff
family `γ N ∈ C_c(ℕ₀)` tending pointwise to `1` on `ℕ ≥ 1` with vanishing weighted gradient energy,
then `wtilde n = w_n(λ, g)` for all `n ≥ 1`. -/
theorem discrete_weighted_hardy_optimal {𝕜 : Type*} [RCLike 𝕜] {lam g wtilde : ℕ → ℝ}
    (hlam : ∀ n ≥ 1, 0 < lam n) (hg : ∀ n ≥ 1, 0 < g n)
    (hw_le : ∀ n ≥ 1, hardyPotentialWeight lam g n ≤ wtilde n)
    (hineq : ∀ A : ℕ →₀ 𝕜, A 0 = 0 →
      ∑' n : ℕ, wtilde (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1))
    (γ : ℕ → ℕ →₀ ℝ) (hγ_tendsto : ∀ n ≥ 1, Tendsto (fun N ↦ γ N n) atTop (𝓝 1))
    (hγ_energy : Tendsto (fun N ↦ ∑' n : ℕ,
      (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2) atTop (𝓝 0)) :
    ∀ n ≥ 1, wtilde n = hardyPotentialWeight lam g n := by
  intro m hm
  let AN : ℕ → ℕ →₀ 𝕜 := fun N ↦
    Finsupp.onFinset ((γ N).support.erase 0)
      (fun n ↦ if n = 0 then 0 else ((g n * γ N n : ℝ) : 𝕜)) fun n hn ↦ by
      simp only [Finset.mem_erase, Finsupp.mem_support_iff, ne_eq]
      by_contra hcon
      push Not at hcon
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at hn
      · simp [hn0, hcon hn0] at hn
  have hAN0 (N : ℕ) : AN N 0 = 0 := by simp [AN]
  have hAN_succ (N k : ℕ) : AN N (k + 1) = ((g (k + 1) * γ N (k + 1) : ℝ) : 𝕜) := by
    simp [AN]
  have hbound (N : ℕ) : (wtilde m - hardyPotentialWeight lam g m) * (g m * γ N m) ^ 2 ≤
      ∑' n : ℕ,
        (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 := by
    let M : ℕ := (γ N).support.sup id + 1
    have hγ_zero : ∀ k, M ≤ k → γ N k = 0 := fun k hk ↦
      finsupp_eq_zero_of_sup_lt_wh (γ N) (by omega)
    have hAN_zero : ∀ k, M ≤ k → AN N k = 0 := fun k hk ↦ by
      cases k with
      | zero => exact hAN0 N
      | succ j => simp [hAN_succ N j, hγ_zero (j + 1) hk]
    have hM0 : M ≠ 0 := by omega
    have hrem := discrete_weighted_hardy_eq hlam hg (hAN0 N) M
    simp only [hM0, ↓reduceIte, hAN_zero M le_rfl, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero] at hrem
    have hsum_w : Summable fun n : ℕ ↦
        hardyPotentialWeight lam g (n + 1) * ‖AN N (n + 1)‖ ^ 2 := by
      refine summable_of_ne_finset_zero (s := Finset.range M) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      simp [hAN_zero (n + 1) (by omega)]
    have hsum_wt : Summable fun n : ℕ ↦ wtilde (n + 1) * ‖AN N (n + 1)‖ ^ 2 := by
      refine summable_of_ne_finset_zero (s := Finset.range M) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      simp [hAN_zero (n + 1) (by omega)]
    have htsum_sub : ∑' n : ℕ, ‖AN N (n + 1) - AN N n‖ ^ 2 / lam (n + 1) -
        ∑' n : ℕ, hardyPotentialWeight lam g (n + 1) * ‖AN N (n + 1)‖ ^ 2 =
        ∑' n : ℕ, (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 := by
      have hrhs_icc : ∑ n ∈ Finset.range M, ‖AN N (n + 1) - AN N n‖ ^ 2 / lam (n + 1) =
          ∑ k ∈ Finset.Icc 1 M, ‖AN N k - AN N (k - 1)‖ ^ 2 / lam k := by
        rw [sum_Icc_one_eq_sum_range_wh (fun k ↦ ‖AN N k - AN N (k - 1)‖ ^ 2 / lam k) M]
        exact Finset.sum_congr rfl fun n _ ↦ by simp only [Nat.add_sub_cancel]
      have hlhs_icc : ∑ n ∈ Finset.range M,
          hardyPotentialWeight lam g (n + 1) * ‖AN N (n + 1)‖ ^ 2 =
          ∑ k ∈ Finset.Icc 1 M, hardyPotentialWeight lam g k * ‖AN N k‖ ^ 2 := by
        rw [sum_Icc_one_eq_sum_range_wh (fun k ↦ hardyPotentialWeight lam g k * ‖AN N k‖ ^ 2) M]
      rw [tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
            rw [Finset.mem_range, not_lt] at hn
            simp [hAN_zero (n + 1) (by omega), hAN_zero n hn],
          tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
            rw [Finset.mem_range, not_lt] at hn
            simp [hAN_zero (n + 1) (by omega)],
          hrhs_icc, hlhs_icc, hrem,
          tsum_eq_sum (s := Finset.range (M - 1)) fun n hn ↦ by
            rw [Finset.mem_range, not_lt] at hn
            simp [hγ_zero (n + 2) (by omega), hγ_zero (n + 1) (by omega)]]
      refine Finset.sum_bij (fun k _ ↦ k - 2)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun n hn ↦ ⟨n + 2, by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega,
          by omega⟩)
        fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      have hgn : 0 < g (n + 2) := hg (n + 2) (by omega)
      have hgn1 : 0 < g (n + 1) := hg (n + 1) (by omega)
      have hsub : n + 2 - 1 = n + 1 := by omega
      have hsub2 : n + 2 - 2 = n := by omega
      rw [hsub, hsub2, hAN_succ N (n + 1), hAN_succ N n,
        ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
        sq_abs]
      have hr1 : Real.sqrt (g (n + 1) / g (n + 2)) * (g (n + 2) * γ N (n + 2)) =
          Real.sqrt (g (n + 2) * g (n + 1)) * γ N (n + 2) := by
        calc Real.sqrt (g (n + 1) / g (n + 2)) * (g (n + 2) * γ N (n + 2))
            = (Real.sqrt (g (n + 1) / g (n + 2)) * Real.sqrt (g (n + 2) ^ 2)) * γ N (n + 2) := by
                rw [Real.sqrt_sq hgn.le]; ring
          _ = Real.sqrt (g (n + 1) / g (n + 2) * g (n + 2) ^ 2) * γ N (n + 2) := by
                rw [Real.sqrt_mul (div_nonneg hgn1.le hgn.le)]
          _ = Real.sqrt (g (n + 2) * g (n + 1)) * γ N (n + 2) := by
                congr 2; field_simp [hgn.ne']
      have hr2 : Real.sqrt (g (n + 2) / g (n + 1)) * (g (n + 1) * γ N (n + 1)) =
          Real.sqrt (g (n + 2) * g (n + 1)) * γ N (n + 1) := by
        calc Real.sqrt (g (n + 2) / g (n + 1)) * (g (n + 1) * γ N (n + 1))
            = (Real.sqrt (g (n + 2) / g (n + 1)) * Real.sqrt (g (n + 1) ^ 2)) * γ N (n + 1) := by
                rw [Real.sqrt_sq hgn1.le]; ring
          _ = Real.sqrt (g (n + 2) / g (n + 1) * g (n + 1) ^ 2) * γ N (n + 1) := by
                rw [Real.sqrt_mul (div_nonneg hgn.le hgn1.le)]
          _ = Real.sqrt (g (n + 2) * g (n + 1)) * γ N (n + 1) := by
                congr 2; field_simp [hgn1.ne']
      rw [hr1, hr2, ← mul_sub, mul_pow, Real.sq_sqrt (mul_nonneg hgn.le hgn1.le)]
      ring
    have hdiff_le : ∑' n : ℕ, (wtilde (n + 1) - hardyPotentialWeight lam g (n + 1)) *
        ‖AN N (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 := by
      have h1 := hineq (AN N) (hAN0 N)
      have hdiff : ∑' n : ℕ, (wtilde (n + 1) - hardyPotentialWeight lam g (n + 1)) *
          ‖AN N (n + 1)‖ ^ 2 =
          ∑' n : ℕ, wtilde (n + 1) * ‖AN N (n + 1)‖ ^ 2 -
            ∑' n : ℕ, hardyPotentialWeight lam g (n + 1) * ‖AN N (n + 1)‖ ^ 2 := by
        simp_rw [sub_mul]
        exact hsum_wt.tsum_sub hsum_w
      rw [hdiff, ← htsum_sub]
      linarith
    have hsingle : (wtilde m - hardyPotentialWeight lam g m) * (g m * γ N m) ^ 2 ≤
        ∑' n : ℕ, (wtilde (n + 1) - hardyPotentialWeight lam g (n + 1)) * ‖AN N (n + 1)‖ ^ 2 := by
      have hm_an : ‖AN N m‖ ^ 2 = (g m * γ N m) ^ 2 := by
        have hsucc := hAN_succ N (m - 1)
        rw [Nat.sub_add_cancel hm] at hsucc
        rw [hsucc, RCLike.norm_ofReal, sq_abs]
      have hm_eq : (wtilde m - hardyPotentialWeight lam g m) * (g m * γ N m) ^ 2 =
          (wtilde ((m - 1) + 1) - hardyPotentialWeight lam g ((m - 1) + 1)) *
            ‖AN N ((m - 1) + 1)‖ ^ 2 := by
        rw [Nat.sub_add_cancel hm, hm_an]
      rw [hm_eq]
      exact (hsum_wt.sub hsum_w |>.congr fun n ↦ (sub_mul _ _ _).symm).le_tsum (m - 1)
        fun k _ ↦ mul_nonneg (sub_nonneg.2 (hw_le (k + 1) (by omega))) (sq_nonneg _)
    exact hsingle.trans hdiff_le
  have htend_lhs : Tendsto (fun N ↦ (wtilde m - hardyPotentialWeight lam g m) * (g m * γ N m) ^ 2)
      atTop (𝓝 ((wtilde m - hardyPotentialWeight lam g m) * (g m) ^ 2)) := by
    have hmul : Tendsto (fun N ↦ g m * γ N m) atTop (𝓝 (g m * 1)) :=
      tendsto_const_nhds.mul (hγ_tendsto m hm)
    simpa only [mul_one] using tendsto_const_nhds.mul (hmul.pow 2)
  have hle0 : (wtilde m - hardyPotentialWeight lam g m) * (g m) ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto htend_lhs hγ_energy (Eventually.of_forall hbound)
  by_contra hne
  have hdiff_pos : 0 < wtilde m - hardyPotentialWeight lam g m :=
    lt_of_le_of_ne (sub_nonneg.2 (hw_le m hm)) (fun h ↦ hne (by linarith))
  nlinarith [sq_pos_of_pos (hg m hm)]

private lemma one_sub_rpow_le_one_sub_mul_wh {t r : ℝ} (ht1 : t ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (1 - t) ^ r ≤ 1 - r * t := by
  rcases hr1.eq_or_lt with rfl | _
  · simp
  · have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := r) (w₂ := 1 - r) (p₁ := 1 - t)
      (p₂ := 1) hr0.le (by linarith) (by linarith) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at h
    exact h.trans_eq (by ring)

private lemma rpow_one_sub_gt_for_power {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    0 < 1 - (1 - t) ^ β - β * (1 - β) * t ^ 2 / 2 := by
  have h1 := one_sub_rpow_le_one_sub_mul_wh (by linarith) hβ0 hβ1.le
  have hprod : (1 - β) * t < 2 := by nlinarith
  have h2 : β * (1 - β) * t ^ 2 / 2 < β * t := by
    nlinarith [mul_pos hβ0 ht0]
  linarith

private lemma power_second_diff_pos {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    0 < 2 - (1 - t) ^ β - (1 + t) ^ β - β * (1 - β) * t ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ 2 - (1 - s) ^ β - (1 + s) ^ β - β * (1 - β) * s ^ 2
  let f₁ : ℝ → ℝ := fun s ↦ (1 - s) ^ (β - 1) - (1 + s) ^ (β - 1) - 2 * (1 - β) * s
  let f₂ : ℝ → ℝ := fun s ↦ (1 - β) * ((1 - s) ^ (β - 2) + (1 + s) ^ (β - 2) - 2)
  have hf₁_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt f₁ (f₂ s) s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs2 : 0 < 1 + s := by linarith [hs.1]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (β - 1))
        ((β - 1) * (1 - s) ^ (β - 2) * (-1)) s :=
      (hsub.rpow_const (p := β - 1) (Or.inl hs1.ne')).congr_deriv
        (by rw [show β - 1 - 1 = β - 2 by ring]; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (β - 1))
        ((β - 1) * (1 + s) ^ (β - 2) * 1) s :=
      (hadd.rpow_const (p := β - 1) (Or.inl hs2.ne')).congr_deriv
        (by rw [show β - 1 - 1 = β - 2 by ring]; ring)
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * (1 - β) * x) (2 * (1 - β)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * (1 - β))
    exact ((hd1.sub hd2).sub hd3).congr_deriv (by dsimp [f₂]; ring)
  have hf₂_pos : ∀ s ∈ Set.Ioo (0 : ℝ) t, 0 < f₂ s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs2 : 0 < 1 + s := by linarith [hs.1]
    have hprod_lt : 1 - s ^ 2 < 1 := by nlinarith [hs.1]
    have hprod_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hexp : 1 < (1 - s ^ 2) ^ (β - 2) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hprod_pos hprod_lt (by linarith : β - 2 < 0)
    have hmul : (1 - s) ^ (β - 2) * (1 + s) ^ (β - 2) = (1 - s ^ 2) ^ (β - 2) := by
      rw [← Real.mul_rpow hs1.le hs2.le, show (1 - s) * (1 + s) = 1 - s ^ 2 by ring]
    have hamgm : 2 * Real.sqrt ((1 - s) ^ (β - 2) * (1 + s) ^ (β - 2)) ≤
        (1 - s) ^ (β - 2) + (1 + s) ^ (β - 2) := by
      have hsq : 0 ≤ (Real.sqrt ((1 - s) ^ (β - 2)) - Real.sqrt ((1 + s) ^ (β - 2))) ^ 2 :=
        sq_nonneg _
      have h1 := Real.sq_sqrt (Real.rpow_nonneg hs1.le (β - 2))
      have h2 := Real.sq_sqrt (Real.rpow_nonneg hs2.le (β - 2))
      rw [Real.sqrt_mul (Real.rpow_nonneg hs1.le (β - 2))]
      nlinarith
    have hsqrt : 1 < Real.sqrt ((1 - s ^ 2) ^ (β - 2)) := by
      rw [Real.lt_sqrt zero_le_one]; simpa using hexp
    rw [hmul] at hamgm
    exact mul_pos (by linarith) (by linarith)
  have hf₁_pos : ∀ s ∈ Set.Ioo (0 : ℝ) t, 0 < f₁ s := fun s hs ↦ by
    have hcont : ContinuousOn f₁ (Set.Icc 0 s) := fun x hx ↦
      (hf₁_deriv x ⟨hx.1, hx.2.trans hs.2.le⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo 0 s, HasDerivAt f₁ (f₂ x) x := fun x hx ↦
      hf₁_deriv x ⟨hx.1.le, hx.2.le.trans hs.2.le⟩
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f₁ f₂ hs.1 hcont hdiff
    have hf10 : f₁ 0 = 0 := by simp [f₁]
    rw [hf10, sub_zero, sub_zero, eq_div_iff hs.1.ne'] at heq
    rw [← heq]
    exact mul_pos (hf₂_pos c ⟨hc.1, hc.2.trans hs.2⟩) hs.1
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (β * f₁ s) s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs2 : 0 < 1 + s := by linarith [hs.1]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ β) (β * (1 - s) ^ (β - 1) * (-1)) s :=
      (hsub.rpow_const (p := β) (Or.inl hs1.ne')).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ β) (β * (1 + s) ^ (β - 1) * 1) s :=
      (hadd.rpow_const (p := β) (Or.inl hs2.ne')).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun x : ℝ ↦ β * (1 - β) * x ^ 2) (β * (1 - β) * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (β * (1 - β))
    exact (((hasDerivAt_const s (2 : ℝ)).sub hd1).sub hd2 |>.sub hd3).congr_deriv
      (by dsimp [f₁]; ring)
  have hcont : ContinuousOn f (Set.Icc 0 t) := fun x hx ↦
    (hf_deriv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo 0 t, HasDerivAt f (β * f₁ x) x := fun x hx ↦
    hf_deriv x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f (fun s ↦ β * f₁ s) ht0 hcont hdiff
  have hf0 : f 0 = 0 := by simp [f]; norm_num
  rw [hf0, sub_zero, sub_zero, eq_div_iff ht0.ne'] at heq
  change 0 < f t
  rw [← heq]
  exact mul_pos (mul_pos hβ0 (hf₁_pos c hc)) ht0

/-- **Power-weight lower bound** for `hardyPotentialWeight lam (fun k ↦ k ^ β)`: when `0 < β < 1`
and `0 < lam n ≤ lam (n + 1)` (`n ≥ 1`), every `n ≥ 1` satisfies
`(β * (1 - β) / (2 * n^2)) * (1 / lam n + 1 / lam (n + 1)) < w_n(λ, n^β)`. -/
theorem hardyPotentialWeight_power_gt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {lam : ℕ → ℝ}
    (hlam_pos : ∀ n ≥ 1, 0 < lam n) (hlam_mono : ∀ n ≥ 1, lam n ≤ lam (n + 1))
    {n : ℕ} (hn : 1 ≤ n) :
    (β * (1 - β) / (2 * (n : ℝ) ^ 2)) * (1 / lam n + 1 / lam (n + 1)) <
      hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) n := by
  have hl1 : 0 < lam n := hlam_pos n hn
  have hl2 : 0 < lam (n + 1) := hlam_pos (n + 1) (by omega)
  have hinv_le : 1 / lam (n + 1) ≤ 1 / lam n := one_div_le_one_div_of_le hl1 (hlam_mono n hn)
  have hinv_diff : 0 ≤ 1 / lam n - 1 / lam (n + 1) := sub_nonneg.2 hinv_le
  have hinv2_pos : 0 < 1 / lam (n + 1) := one_div_pos.2 hl2
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hardyPotentialWeight_one]
    simp only [Nat.cast_one, Real.one_rpow, mul_one, one_pow, Nat.cast_ofNat]
    have hamgm : (2 : ℝ) ^ β < 1 + β := by
      have h := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (w₁ := β) (w₂ := 1 - β)
        (p₁ := (2 : ℝ)) (p₂ := (1 : ℝ)) hβ0 (by linarith) (by positivity) zero_le_one
        (by ring)).2 (by norm_num)
      rw [Real.one_rpow, mul_one] at h
      linarith
    have hc1 : β * (1 - β) / 2 ≤ 1 := by nlinarith
    have hc2 : 0 < 2 - (2 : ℝ) ^ β - β * (1 - β) := by nlinarith
    have hdiff_eq :
        (1 / lam 1 + 1 / lam 2 - (2 : ℝ) ^ β / lam 2) -
          (β * (1 - β) / 2) * (1 / lam 1 + 1 / lam 2) =
          (1 / lam 1 - 1 / lam 2) * (1 - β * (1 - β) / 2) +
            (1 / lam 2) * (2 - (2 : ℝ) ^ β - β * (1 - β)) := by ring
    have hterm1 : 0 ≤ (1 / lam 1 - 1 / lam 2) * (1 - β * (1 - β) / 2) :=
      mul_nonneg hinv_diff (sub_nonneg.2 hc1)
    have hterm2 : 0 < (1 / lam 2) * (2 - (2 : ℝ) ^ β - β * (1 - β)) :=
      mul_pos hinv2_pos hc2
    linarith [hdiff_eq, hterm1, hterm2]
  · rw [hardyPotentialWeight_apply_of_two_le lam (fun k ↦ (k : ℝ) ^ β) hn2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    let t : ℝ := 1 / (n : ℝ)
    have ht0 : 0 < t := one_div_pos.2 hn_pos
    have ht1 : t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ))
    have hratio1 : ((n - 1 : ℕ) : ℝ) ^ β / (n : ℝ) ^ β = (1 - t) ^ β := by
      rw [← Real.div_rpow (Nat.cast_nonneg _) hn_pos.le]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      dsimp [t]; field_simp [hn_pos.ne']
    have hratio2 : ((n + 1 : ℕ) : ℝ) ^ β / (n : ℝ) ^ β = (1 + t) ^ β := by
      rw [← Real.div_rpow (Nat.cast_nonneg _) hn_pos.le]
      congr 1
      push_cast
      dsimp [t]; field_simp [hn_pos.ne']
    have hlhs_rew : 1 / lam n + 1 / lam (n + 1) -
        ((n - 1 : ℕ) : ℝ) ^ β / (lam n * (n : ℝ) ^ β) -
        ((n + 1 : ℕ) : ℝ) ^ β / (lam (n + 1) * (n : ℝ) ^ β) =
        (1 / lam n) * (1 - (1 - t) ^ β) + (1 / lam (n + 1)) * (1 - (1 + t) ^ β) := by
      have hd1 : ((n - 1 : ℕ) : ℝ) ^ β / (lam n * (n : ℝ) ^ β) =
          (1 / lam n) * (1 - t) ^ β := by
        rw [← hratio1]; ring
      have hd2 : ((n + 1 : ℕ) : ℝ) ^ β / (lam (n + 1) * (n : ℝ) ^ β) =
          (1 / lam (n + 1)) * (1 + t) ^ β := by
        rw [← hratio2]; ring
      rw [hd1, hd2]; ring
    have hbound_eq : (β * (1 - β) / (2 * (n : ℝ) ^ 2)) * (1 / lam n + 1 / lam (n + 1)) =
        (β * (1 - β) * t ^ 2 / 2) * (1 / lam n + 1 / lam (n + 1)) := by
      dsimp [t]; ring
    have hsub : (1 / lam n) * (1 - (1 - t) ^ β) + (1 / lam (n + 1)) * (1 - (1 + t) ^ β) -
        (β * (1 - β) * t ^ 2 / 2) * (1 / lam n + 1 / lam (n + 1)) =
        (1 / lam n - 1 / lam (n + 1)) * (1 - (1 - t) ^ β - β * (1 - β) * t ^ 2 / 2) +
          (1 / lam (n + 1)) * (2 - (1 - t) ^ β - (1 + t) ^ β - β * (1 - β) * t ^ 2) := by
      ring
    have hterm1 : 0 ≤ (1 / lam n - 1 / lam (n + 1)) *
        (1 - (1 - t) ^ β - β * (1 - β) * t ^ 2 / 2) :=
      mul_nonneg hinv_diff (rpow_one_sub_gt_for_power hβ0 hβ1 ht0 ht1).le
    have hterm2 : 0 < (1 / lam (n + 1)) *
        (2 - (1 - t) ^ β - (1 + t) ^ β - β * (1 - β) * t ^ 2) :=
      mul_pos hinv2_pos (power_second_diff_pos hβ0 hβ1 ht0 ht1)
    linarith [hlhs_rew, hbound_eq, hsub, hterm1, hterm2]

/-- Strict quadratic lower-bound form of the generalized weighted discrete Hardy inequality for
non-null finitely supported `A : ℕ →₀ 𝕜` vanishing at `0` (`0 < β < 1`, `0 < λ_n ≤ λ_{n+1}`). -/
theorem discrete_weighted_hardy_power_lt {𝕜 : Type*} [RCLike 𝕜] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) {lam : ℕ → ℝ} (hlam_pos : ∀ n ≥ 1, 0 < lam n)
    (hlam_mono : ∀ n ≥ 1, lam n ≤ lam (n + 1)) {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) (hA_ne : A ≠ 0) :
    ∑' n : ℕ, (1 / lam (n + 1) + 1 / lam (n + 2)) * (β * (1 - β) /
          (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2 <
        ∑' n : ℕ, hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
      ∑' n : ℕ, hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) := by
  have hg_pos : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ β := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) β
  refine ⟨?_, discrete_weighted_hardy_le_finsupp hlam_pos hg_pos hA0⟩
  let N : ℕ := A.support.sup id + 1
  have hzero1 : ∀ n ∉ Finset.range N, (1 / lam (n + 1) + 1 / lam (n + 2)) *
      (β * (1 - β) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2 = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [finsupp_eq_zero_of_sup_lt_wh A (by omega : A.support.sup id < n + 1)]
  have hzero2 : ∀ n ∉ Finset.range N,
      hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) (n + 1) * ‖A (n + 1)‖ ^ 2 = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_wh A (by omega : A.support.sup id < n + 1)]
  rw [tsum_eq_sum hzero1, tsum_eq_sum hzero2]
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
  · have hlt := hardyPotentialWeight_power_gt hβ0 hβ1 hlam_pos hlam_mono (n := n + 1) (by omega)
    rw [mul_comm] at hlt
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
  · have hlt := hardyPotentialWeight_power_gt hβ0 hβ1 hlam_pos hlam_mono hk₀_pos
    rw [mul_comm] at hlt
    have hnorm : 0 < ‖A k₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (Finsupp.mem_support_iff.1 hk₀))
    rw [Nat.sub_add_cancel hk₀_pos, show k₀ - 1 + 2 = k₀ + 1 by omega]
    exact mul_lt_mul_of_pos_right hlt hnorm

private lemma sum_Icc_one_div_le (M : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ Finset.Icc (M + 1) (M ^ 2), (1 : ℝ) / ((k : ℝ) - 1) ≤ 1 + Real.log M := by
  have hshift : ∑ k ∈ Finset.Icc (M + 1) (M ^ 2), (1 : ℝ) / ((k : ℝ) - 1) =
      ∑ j ∈ Finset.Icc M (M ^ 2 - 1), (1 : ℝ) / (j : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
      fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hshift]
  have hMsq : M < M ^ 2 := by nlinarith
  have hsplit : Finset.Icc M (M ^ 2 - 1) = insert M (Finset.Icc (M + 1) (M ^ 2 - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hfirst : (1 : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < M))]
    exact_mod_cast (by omega : 1 ≤ M)
  have hstep : ∀ j ∈ Finset.Icc (M + 1) (M ^ 2 - 1),
      (1 : ℝ) / (j : ℝ) ≤ Real.log j - Real.log ((j - 1 : ℕ) : ℝ) := fun j hj ↦ by
    have hj_mem := Finset.mem_Icc.1 hj
    have hj1 : 1 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj1
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne'] at hlog
    rw [Nat.cast_sub hj1, Nat.cast_one] at hlog ⊢
    have hrhs : ((j : ℝ) - 1) / (j : ℝ) - 1 = -(1 / (j : ℝ)) := by
      field_simp [hj_pos.ne']; ring
    linarith
  have hsum_le := Finset.sum_le_sum hstep
  have hteles : ∑ j ∈ Finset.Icc (M + 1) (M ^ 2 - 1),
      (Real.log j - Real.log ((j - 1 : ℕ) : ℝ)) = Real.log (M ^ 2 - 1 : ℕ) - Real.log M := by
    have hrange : ∀ a b : ℕ, a ≤ b →
        ∑ j ∈ Finset.Icc a b, (Real.log j - Real.log ((j - 1 : ℕ) : ℝ)) =
          Real.log b - Real.log ((a - 1 : ℕ) : ℝ) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hcon : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hcon, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
        ring
    rcases le_or_gt (M + 1) (M ^ 2 - 1) with hle | hgt
    · rw [hrange (M + 1) (M ^ 2 - 1) hle, Nat.add_sub_cancel]
    · have heq_empty : Finset.Icc (M + 1) (M ^ 2 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have heq_m : M ^ 2 - 1 = M := by omega
      rw [heq_empty, Finset.sum_empty, heq_m, sub_self]
  have hlog_le : Real.log (M ^ 2 - 1 : ℕ) ≤ Real.log ((M : ℝ) ^ 2) := by
    have hMsq1 : 1 ≤ M ^ 2 := by nlinarith
    refine Real.log_le_log (Nat.cast_pos.2 (by omega)) ?_
    exact_mod_cast (Nat.sub_le (M ^ 2) 1)
  have hlog_sq : Real.log ((M : ℝ) ^ 2) = 2 * Real.log M := by
    rw [Real.log_pow, Nat.cast_ofNat]
  linarith [hfirst, hsum_le, hteles, hlog_le, hlog_sq]

private noncomputable def logCutoff (M : ℕ) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.Icc 1 (M ^ 2))
    (fun n ↦ if n = 0 ∨ M ^ 2 < n then 0 else if n < M then 1 else
      (2 * Real.log M - Real.log n) / Real.log M)
    fun n hn ↦ by
      rw [Finset.mem_Icc]
      by_contra hcon
      have hor : n = 0 ∨ M ^ 2 < n := by omega
      simp [hor] at hn

private lemma logCutoff_lt {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k < M) : logCutoff M k = 1 := by
  have hk_sq : ¬(M ^ 2 < k) := by
    have hM1 : 1 ≤ M := by omega
    have hle : M ≤ M * M := Nat.le_mul_self M
    rw [← pow_two] at hle
    omega
  simp [logCutoff, show k ≠ 0 by omega, hk_sq, hkM]

private lemma logCutoff_ge {M k : ℕ} (hM : 2 ≤ M) (hkM : M ≤ k) (hksq : k ≤ M ^ 2) :
    logCutoff M k = (2 * Real.log M - Real.log k) / Real.log M := by
  have hk0 : k ≠ 0 := by omega
  simp [logCutoff, hk0, not_lt.2 hksq, not_lt.2 hkM]

private lemma logCutoff_eq {M : ℕ} (hM : 2 ≤ M) : logCutoff M M = 1 := by
  have hMlog : (Real.log (M : ℝ)) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < M))).ne'
  have hle : M ≤ M ^ 2 := by nlinarith
  rw [logCutoff_ge hM le_rfl hle]
  field_simp [hMlog]; ring

private lemma logCutoff_eq_sq {M : ℕ} (hM : 2 ≤ M) : logCutoff M (M ^ 2) = 0 := by
  have hle : M ≤ M ^ 2 := by nlinarith
  rw [logCutoff_ge hM hle le_rfl]
  have hsq : Real.log ((M ^ 2 : ℕ) : ℝ) = 2 * Real.log (M : ℝ) := by
    push_cast; rw [Real.log_pow, Nat.cast_ofNat]
  rw [hsq, sub_self, zero_div]

private lemma logCutoff_gt {M k : ℕ} (hk : M ^ 2 < k) : logCutoff M k = 0 := by
  simp [logCutoff, hk]

/-- **Optimality of the generalized power-weight Hardy potential** (`0 < β ≤ 1 / 2`, `1 ≤ λ_n`):
any weight `wtilde n ≥ w_n(λ, n^β)` satisfying the weighted discrete Hardy inequality on all
finitely supported `A : ℕ →₀ 𝕜` vanishing at `0` coincides with `w_n(λ, n^β)`. -/
theorem hardyPotentialWeight_power_optimal {𝕜 : Type*} [RCLike 𝕜] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) {lam wtilde : ℕ → ℝ} (hlam1 : ∀ n ≥ 1, 1 ≤ lam n)
    (hw_le : ∀ n ≥ 1, hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) n ≤ wtilde n)
    (hineq : ∀ A : ℕ →₀ 𝕜, A 0 = 0 →
      ∑' n : ℕ, wtilde (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1)) :
    ∀ n ≥ 1, wtilde n = hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) n := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ β
  let γ : ℕ → ℕ →₀ ℝ := fun N ↦ logCutoff (N + 2)
  have hg_pos : ∀ n ≥ 1, 0 < g n := fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) β
  have hlam_pos : ∀ n ≥ 1, 0 < lam n := fun n hn ↦ lt_of_lt_of_le zero_lt_one (hlam1 n hn)
  have hγ_tendsto : ∀ n ≥ 1, Tendsto (fun N ↦ γ N n) atTop (𝓝 1) := fun n hn ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    change 1 = logCutoff (N + 2) n
    exact (logCutoff_lt hn (by omega)).symm
  have hγ_energy : Tendsto (fun N ↦ ∑' n : ℕ,
      (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2) atTop (𝓝 0) := by
    have hbound (N : ℕ) : ∑' n : ℕ,
        (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 ≤
        2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) / (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
      let M : ℕ := N + 2
      have hM2 : 2 ≤ M := by omega
      have hMsq : M < M ^ 2 := by nlinarith
      have hsupp_zero : ∀ n ∉ Finset.range (M ^ 2 + 1),
          (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 = 0 := by
        intro n hn
        rw [Finset.mem_range, not_lt] at hn
        change (g (n + 2) * g (n + 1) / lam (n + 2)) *
          (logCutoff M (n + 2) - logCutoff M (n + 1)) ^ 2 = 0
        rw [logCutoff_gt (by omega), logCutoff_gt (by omega), sub_self]
        ring
      rw [tsum_eq_sum hsupp_zero]
      have hreindex : ∑ n ∈ Finset.range (M ^ 2 + 1),
          (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 =
          ∑ k ∈ Finset.Icc 2 (M ^ 2 + 2),
            (g k * g (k - 1) / lam k) * (γ N k - γ N (k - 1)) ^ 2 :=
        Finset.sum_bij (fun n _ ↦ n + 2)
          (fun n hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 2, by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega,
            by rw [Finset.mem_Icc] at hk; omega⟩)
          fun n _ ↦ by rw [show n + 2 - 1 = n + 1 by omega]
      have hIcc_eq : ∑ k ∈ Finset.Icc 2 (M ^ 2 + 2),
          (g k * g (k - 1) / lam k) * (γ N k - γ N (k - 1)) ^ 2 =
          ∑ k ∈ Finset.Icc (M + 1) (M ^ 2),
            (g k * g (k - 1) / lam k) * (γ N k - γ N (k - 1)) ^ 2 := by
        refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_).symm
        intro k hk hknot
        rw [Finset.mem_Icc] at hk hknot
        have hdiff : γ N k = γ N (k - 1) := by
          change logCutoff M k = logCutoff M (k - 1)
          rcases lt_trichotomy k M with hkM | rfl | hkM
          · rw [logCutoff_lt (by omega) hkM, logCutoff_lt (by omega) (by omega)]
          · rw [logCutoff_eq hM2, logCutoff_lt (by omega) (by omega)]
          · have hkgt : M ^ 2 < k := by omega
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkgt) with hkeq | hkgt2
            · rw [logCutoff_gt hkgt, show k - 1 = M ^ 2 by omega, logCutoff_eq_sq hM2]
            · rw [logCutoff_gt hkgt, logCutoff_gt (by omega)]
        rw [hdiff, sub_self]; ring
      rw [hreindex, hIcc_eq]
      have hterm_le : ∀ k ∈ Finset.Icc (M + 1) (M ^ 2),
          (g k * g (k - 1) / lam k) * (γ N k - γ N (k - 1)) ^ 2 ≤
            (2 / ((k : ℝ) - 1)) / (Real.log (M : ℝ)) ^ 2 := fun k hk ↦ by
        have hk_mem := Finset.mem_Icc.1 hk
        have hk2 : 2 ≤ k := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.2 (by exact_mod_cast (by omega : 1 < k))
        have hγk : γ N k = (2 * Real.log (M : ℝ) - Real.log (k : ℝ)) / Real.log (M : ℝ) :=
          logCutoff_ge hM2 (by omega) hk_mem.2
        have hγk1 : γ N (k - 1) =
            (2 * Real.log (M : ℝ) - Real.log ((k : ℝ) - 1)) / Real.log (M : ℝ) := by
          have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          change logCutoff M (k - 1) = _
          rw [logCutoff_ge hM2 (by omega) (by omega), hksub]
        have hdiff_eq : γ N k - γ N (k - 1) =
            -(Real.log ((k : ℝ) / ((k : ℝ) - 1)) / Real.log (M : ℝ)) := by
          rw [hγk, hγk1, Real.log_div hk_pos.ne' hk1_pos.ne']
          ring
        have hlog_nonneg : 0 ≤ Real.log ((k : ℝ) / ((k : ℝ) - 1)) :=
          Real.log_nonneg ((one_le_div hk1_pos).2 (by linarith))
        have hlog_le : Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 / ((k : ℝ) - 1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
          exact h.trans_eq (by field_simp [hk1_pos.ne']; ring)
        have hsq_le : (γ N k - γ N (k - 1)) ^ 2 ≤
            (1 / ((k : ℝ) - 1)) ^ 2 / (Real.log (M : ℝ)) ^ 2 := by
          rw [hdiff_eq, neg_sq, div_pow]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hlog_nonneg hlog_le 2) (sq_nonneg _)
        have hprod_ge1 : 1 ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k - 1)
        have hg_le : g k * g (k - 1) ≤ 2 * ((k : ℝ) - 1) := by
          have h1 : g k * g (k - 1) = ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ^ β := by
            dsimp [g]
            rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          have h2 : ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ^ β ≤
              ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hprod_ge1 hβ1
          have h3 : ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) =
              Real.sqrt ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
            rw [← Real.sqrt_eq_rpow]
          have h4 : Real.sqrt ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) := by
            refine Real.sqrt_le_iff.2 ⟨hk_pos.le, ?_⟩
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            nlinarith
          have h5 : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
            have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          linarith
        have hdiv_lam : g k * g (k - 1) / lam k ≤ 2 * ((k : ℝ) - 1) :=
          (div_le_self (mul_nonneg (hg_pos k (by omega)).le (hg_pos (k - 1) (by omega)).le)
            (hlam1 k (by omega))).trans hg_le
        calc (g k * g (k - 1) / lam k) * (γ N k - γ N (k - 1)) ^ 2
            ≤ (2 * ((k : ℝ) - 1)) * ((1 / ((k : ℝ) - 1)) ^ 2 / (Real.log (M : ℝ)) ^ 2) :=
                mul_le_mul hdiv_lam hsq_le (sq_nonneg _) (by linarith)
          _ = (2 / ((k : ℝ) - 1)) / (Real.log (M : ℝ)) ^ 2 := by
                field_simp [hk1_pos.ne']
      calc ∑ k ∈ Finset.Icc (M + 1) (M ^ 2),
            (g k * g (k - 1) / lam k) * (γ N k - γ N (k - 1)) ^ 2
          ≤ ∑ k ∈ Finset.Icc (M + 1) (M ^ 2), (2 / ((k : ℝ) - 1)) / (Real.log (M : ℝ)) ^ 2 :=
            Finset.sum_le_sum hterm_le
        _ = (2 * ∑ k ∈ Finset.Icc (M + 1) (M ^ 2), (1 : ℝ) / ((k : ℝ) - 1)) /
              (Real.log (M : ℝ)) ^ 2 := by
            rw [← Finset.sum_div, Finset.mul_sum]
            refine congrArg (· / (Real.log (M : ℝ)) ^ 2) (Finset.sum_congr rfl fun k _ ↦ ?_)
            ring
        _ ≤ 2 * (1 + Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sum_Icc_one_div_le M hM2) (by norm_num)) (sq_nonneg _)
    have hnonneg (N : ℕ) : 0 ≤ ∑' n : ℕ,
        (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 :=
      tsum_nonneg fun n ↦ mul_nonneg (div_nonneg (mul_nonneg (hg_pos (n + 2) (by omega)).le
        (hg_pos (n + 1) (by omega)).le) (hlam_pos (n + 2) (by omega)).le) (sq_nonneg _)
    have hlog_top : Tendsto (fun N : ℕ ↦ Real.log ((N + 2 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hlim : Tendsto (fun N : ℕ ↦
        2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) / (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
      have hrw : (fun N : ℕ ↦
          2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) / (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2) =
          fun N ↦ 2 * ((Real.log ((N + 2 : ℕ) : ℝ))⁻¹ ^ 2 + (Real.log ((N + 2 : ℕ) : ℝ))⁻¹) := by
        ext N
        have hl : Real.log ((N + 2 : ℕ) : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (by omega : 1 < N + 2))).ne'
        field_simp [hl]
      rw [hrw]
      have hinv : Tendsto (fun N : ℕ ↦ (Real.log ((N + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog_top
      simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero] using
        tendsto_const_nhds.mul ((hinv.pow 2).add hinv)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnonneg hbound
  exact discrete_weighted_hardy_optimal hlam_pos hg_pos hw_le hineq γ hγ_tendsto hγ_energy

end WeightedDiscreteHardy

end SequenceSpace
