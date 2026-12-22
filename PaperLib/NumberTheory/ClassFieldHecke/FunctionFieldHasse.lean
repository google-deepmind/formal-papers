/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldWeil

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pringsheim Bound and Bombieri's Upper Bound for Function Fields

This file provides the two analytic and Riemann–Roch ingredients for the Stepanov–Bombieri proof
of the Hasse–Weil theorem over finite fields:
1. **Elementary Pringsheim Lemma** (`pringsheim_root_bound`): power-sum bounds
   `∑_{μ ∈ T} μ^r ≤ 1 + C B^r` force `‖μ‖ ≤ B` for all `μ ∈ T`, proved purely
   with geometric series and Cauchy products.
2. **Bombieri's Derivative-Free Upper Bound** (`ncard_degree_one_le_bombieri`): over a square
   finite field `Fq` of cardinality `q²` (with `q` a power of `char Fq`) and `q > (g + 1)²`,
   linear algebra on Riemann–Roch spaces `L(m P_∞)` yields `N_1(F / Fq) ≤ q² + (2 g + 1) q`.
-/

public section

open TauCeti.AlgebraicGeometry

namespace TauCeti.FunctionField

/-! ### 1. Elementary Pringsheim Lemma -/

section Pringsheim

private lemma sum_range_choose_add (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Nat.choose (j + k) k = Nat.choose (n + k + 1) (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (n + k + 1) k
    have h1 : n + 1 + k = n + k + 1 := by omega
    rw [h1, h, add_comm]

private lemma hasSum_choose_mul_pow_and_norm {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) :
    Summable (fun m : ℕ ↦ ‖(Nat.choose (m + k) k : ℂ) * w ^ m‖) ∧
      HasSum (fun m : ℕ ↦ (Nat.choose (m + k) k : ℂ) * w ^ m) ((1 - w)⁻¹ ^ (k + 1)) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa using summable_geometric_of_lt_one (norm_nonneg w) hw
    · simpa using hasSum_geometric_of_norm_lt_one hw
  | succ k ih =>
    rcases ih with ⟨hnorm, hsum⟩
    have hwnorm : Summable (fun m : ℕ ↦ ‖w ^ m‖) := by
      simpa using summable_geometric_of_lt_one (norm_nonneg w) hw
    have hwsum : HasSum (fun m : ℕ ↦ w ^ m) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw
    have hconv (n : ℕ) :
        ∑ j ∈ Finset.range (n + 1),
            ((Nat.choose (j + k) k : ℂ) * w ^ j) * w ^ (n - j) =
          (Nat.choose (n + (k + 1)) (k + 1) : ℂ) * w ^ n := by
      have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
          ((Nat.choose (j + k) k : ℂ) * w ^ j) * w ^ (n - j) =
            (Nat.choose (j + k) k : ℂ) * w ^ n := by
        have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hhs : ∑ j ∈ Finset.range (n + 1), (Nat.choose (j + k) k : ℂ) =
          (Nat.choose (n + (k + 1)) (k + 1) : ℂ) := by
        exact_mod_cast sum_range_choose_add n k
      rw [hhs]
    have hnorm' :
        Summable (fun n : ℕ ↦ ‖(Nat.choose (n + (k + 1)) (k + 1) : ℂ) * w ^ n‖) := by
      simpa [hconv] using summable_norm_sum_mul_range_of_summable_norm hnorm hwnorm
    have htsum : (∑' n : ℕ, (Nat.choose (n + (k + 1)) (k + 1) : ℂ) * w ^ n) =
        (1 - w)⁻¹ ^ (k + 1 + 1) := by
      have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hwnorm
      rw [hsum.tsum_eq, hwsum.tsum_eq, ← pow_succ] at hprod
      simpa [hconv] using hprod.symm
    exact ⟨hnorm', htsum ▸ hnorm'.of_norm.hasSum⟩

private lemma hasSum_choose_mul_alpha_pow {α : ℂ} {r : ℝ}
    (hr : ‖α * (r : ℂ)‖ < 1) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (Nat.choose (m + k) k : ℂ) * α ^ (m + k) * (r : ℂ) ^ m)
      (α ^ k / (1 - α * (r : ℂ)) ^ (k + 1)) := by
  have h := (hasSum_choose_mul_pow_and_norm hr k).2.mul_left (α ^ k)
  rw [inv_pow, ← div_eq_mul_inv] at h
  refine h.congr_fun fun m ↦ ?_
  rw [pow_add, mul_pow]
  ring

private lemma exists_pos_le_norm_one_sub_mul_real {ζ : ℂ}
    (hnorm : ‖ζ‖ ≤ 1) (hne : ζ ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → δ ≤ ‖1 - ζ * (t : ℂ)‖ := by
  by_cases hlt : ‖ζ‖ < 1
  · refine ⟨1 - ‖ζ‖, by linarith, fun t ht0 ht1 ↦ ?_⟩
    have h1 : ‖(1 : ℂ)‖ - ‖ζ * (t : ℂ)‖ ≤ ‖(1 : ℂ) - ζ * (t : ℂ)‖ :=
      norm_sub_norm_le _ _
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0] at h1
    nlinarith [norm_nonneg ζ]
  · have heq : ‖ζ‖ = 1 := le_antisymm hnorm (le_of_not_gt hlt)
    by_cases him : ζ.im = 0
    · have hre_sq : ζ.re ^ 2 = 1 := by
        have hsq := Complex.sq_norm ζ
        rw [heq, one_pow, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hsq
        exact hsq.symm
      have hre_neg : ζ.re = -1 := by
        rcases sq_eq_one_iff.mp hre_sq with h1 | hneg
        · exfalso
          exact hne (Complex.ext h1 him)
        · exact hneg
      refine ⟨1, one_pos, fun t ht0 _ ↦ ?_⟩
      have hre : (1 - ζ * (t : ℂ)).re = 1 + t := by
        simp [hre_neg, him]
      calc (1 : ℝ) ≤ 1 + t := by linarith
        _ ≤ |(1 - ζ * (t : ℂ)).re| := by rw [hre, abs_of_nonneg (by linarith)]
        _ ≤ ‖1 - ζ * (t : ℂ)‖ := Complex.abs_re_le_norm _
    · refine ⟨min (1 / 2) (|ζ.im| / 2), lt_min (by norm_num) (by positivity),
        fun t ht0 _ ↦ ?_⟩
      by_cases ht : t ≤ 1 / 2
      · have h1 : ‖(1 : ℂ)‖ - ‖ζ * (t : ℂ)‖ ≤ ‖(1 : ℂ) - ζ * (t : ℂ)‖ :=
          norm_sub_norm_le _ _
        rw [norm_one, norm_mul, heq, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0] at h1
        exact (min_le_left _ _).trans (by linarith)
      · push Not at ht
        have him' : (1 - ζ * (t : ℂ)).im = -(ζ.im * t) := by simp
        calc min (1 / 2) (|ζ.im| / 2) ≤ |ζ.im| / 2 := min_le_right _ _
          _ ≤ |ζ.im| * t := by nlinarith [abs_pos.mpr him]
          _ = |(1 - ζ * (t : ℂ)).im| := by
            rw [him', abs_neg, abs_mul, abs_of_nonneg ht0]
          _ ≤ ‖1 - ζ * (t : ℂ)‖ := Complex.abs_im_le_norm _

private lemma norm_lt_norm_two_mul_sub {M : ℝ} (hM : 0 < M) {α : ℂ} (hre : α.re < M) :
    ‖α‖ < ‖(2 * M : ℂ) - α‖ := by
  have hsq : ‖α‖ ^ 2 < ‖(2 * M : ℂ) - α‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im,
      zero_mul, add_zero, zero_sub, neg_mul, mul_neg, neg_neg]
    nlinarith
  nlinarith [norm_nonneg α, norm_nonneg ((2 * M : ℂ) - α)]

/-- **Elementary Pringsheim Lemma for power sums.** If the power sums of a multiset `T` of
complex numbers are real for `r ≥ 1` and eventually satisfy `∑_{μ ∈ T} μ^r ≤ 1 + C B^r`
with `1 ≤ B` and `0 ≤ C`, then every `μ ∈ T` has `‖μ‖ ≤ B`. -/
theorem pringsheim_root_bound (T : Multiset ℂ) {B C : ℝ} (hB1 : 1 ≤ B) (hC : 0 ≤ C)
    (hreal : ∀ r : ℕ, 1 ≤ r → ((T.map (· ^ r)).sum).im = 0)
    (hr₀ : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ((T.map (· ^ r)).sum).re ≤ 1 + C * B ^ r) :
    ∀ μ ∈ T, ‖μ‖ ≤ B := by
  classical
  by_contra hcontra
  push Not at hcontra
  obtain ⟨μ_bad, hμ_bad_mem, hμ_bad_gt⟩ := hcontra
  have hne : T.toFinset.Nonempty := ⟨μ_bad, Multiset.mem_toFinset.mpr hμ_bad_mem⟩
  obtain ⟨μ₀, hμ₀_fin, hμ₀_max⟩ :=
    T.toFinset.exists_max_image (fun μ : ℂ ↦ ‖μ‖) hne
  have hμ₀_mem : μ₀ ∈ T := Multiset.mem_toFinset.mp hμ₀_fin
  set M : ℝ := ‖μ₀‖
  have hM_gt_B : B < M :=
    lt_of_lt_of_le hμ_bad_gt (hμ₀_max μ_bad (Multiset.mem_toFinset.mpr hμ_bad_mem))
  have hM_pos : 0 < M := by linarith
  have hM_gt_one : 1 < M := by linarith
  have hT_le (μ : ℂ) (hμ : μ ∈ T) : ‖μ‖ ≤ M :=
    hμ₀_max μ (Multiset.mem_toFinset.mpr hμ)
  obtain ⟨r₀, hr₀_spec⟩ := hr₀
  set N₀ : ℕ := max r₀ 1
  have hN₀_pos : 1 ≤ N₀ := le_max_right _ _
  let a : ℕ → ℝ := fun n ↦ 1 + C * B ^ n - ((T.map (· ^ n)).sum).re
  let b : ℕ → ℝ := fun n ↦ if N₀ ≤ n then a n else 0
  have hb_nonneg (n : ℕ) : 0 ≤ b n := by
    simp only [b]
    split_ifs with h
    · have hle := hr₀_spec n (le_trans (le_max_left _ _) h)
      simp only [a]; linarith
    · exact le_rfl
  have ha_coe (n : ℕ) (hn : 1 ≤ n) :
      (a n : ℂ) = 1 + (C : ℂ) * (B : ℂ) ^ n - (T.map (· ^ n)).sum := by
    have hre1 : (1 + (C : ℂ) * (B : ℂ) ^ n).re = 1 + C * B ^ n := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.ofReal_re]
    have him1 : (1 + (C : ℂ) * (B : ℂ) ^ n).im = 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.ofReal_im]
    apply Complex.ext
    · rw [Complex.ofReal_re, Complex.sub_re, hre1]
    · rw [Complex.ofReal_im, Complex.sub_im, him1, hreal n hn, sub_self]
  have ha0_coe : (a 0 : ℂ) = 1 + (C : ℂ) * (B : ℂ) ^ 0 - (T.map (· ^ 0)).sum := by
    apply Complex.ext
    · simp [a]
    · simp [a]
  have ha_coe_all (n : ℕ) :
      (a n : ℂ) = 1 + (C : ℂ) * (B : ℂ) ^ n - (T.map (· ^ n)).sum := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ha0_coe
    · exact ha_coe n hn
  let g : ℂ → ℂ := fun z ↦
    (1 - z)⁻¹ + (C : ℂ) * (1 - (B : ℂ) * z)⁻¹ - (T.map fun μ ↦ (1 - μ * z)⁻¹).sum
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N₀, (a n : ℂ) * z ^ n
  let h : ℂ → ℂ := fun z ↦ g z - P z
  -- For `‖z‖ < 1 / M`, `∑_{n ≥ 0} b_n z^n = h(z)`.
  have hsum_a (z : ℂ) (hz : ‖z‖ < 1 / M) :
      HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (g z) := by
    have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz (by rw [div_le_one hM_pos]; linarith)
    have hzB : ‖(B : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h1 : B * ‖z‖ < B * (1 / M) := mul_lt_mul_of_pos_left hz (by linarith)
      have h2 : B * (1 / M) < 1 := by rw [mul_one_div, div_lt_one hM_pos]; exact hM_gt_B
      linarith
    have h1 : HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz1
    have h2 : HasSum (fun n : ℕ ↦ (C : ℂ) * ((B : ℂ) * z) ^ n)
        ((C : ℂ) * (1 - (B : ℂ) * z)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hzB).mul_left (C : ℂ)
    have h3 : HasSum (fun n : ℕ ↦ (T.map (· ^ n)).sum * z ^ n)
        ((T.map fun μ ↦ (1 - μ * z)⁻¹).sum) := by
      have hgen (U : Multiset ℂ) (hU : ∀ μ ∈ U, ‖μ‖ ≤ M) :
          HasSum (fun n : ℕ ↦ (U.map (· ^ n)).sum * z ^ n)
            ((U.map fun μ ↦ (1 - μ * z)⁻¹).sum) := by
        induction U using Multiset.induction_on with
        | empty => simp
        | cons μ U ih =>
          have hμz : ‖μ * z‖ < 1 := by
            rw [norm_mul]
            have hle : ‖μ‖ * ‖z‖ ≤ M * ‖z‖ :=
              mul_le_mul_of_nonneg_right (hU μ (Multiset.mem_cons_self _ _)) (norm_nonneg z)
            have hlt : M * ‖z‖ < 1 := by
              have := mul_lt_mul_of_pos_left hz hM_pos
              rwa [mul_one_div_cancel hM_pos.ne'] at this
            linarith
          have hhead := hasSum_geometric_of_norm_lt_one hμz
          have htail := ih fun x hx ↦ hU x (Multiset.mem_cons_of_mem hx)
          simpa [Multiset.map_cons, Multiset.sum_cons, add_mul, mul_pow] using hhead.add htail
      exact hgen T hT_le
    refine ((h1.add h2).sub h3).congr_fun fun n ↦ ?_
    rw [ha_coe_all n, mul_pow]
    ring
  have hsum_b (z : ℂ) (hz : ‖z‖ < 1 / M) :
      HasSum (fun n : ℕ ↦ (b n : ℂ) * z ^ n) (h z) := by
    have hfin : HasSum (fun n : ℕ ↦ if n < N₀ then (a n : ℂ) * z ^ n else 0) (P z) := by
      have hs : HasSum (fun n : ℕ ↦ if n < N₀ then (a n : ℂ) * z ^ n else 0)
          (∑ n ∈ Finset.range N₀, if n < N₀ then (a n : ℂ) * z ^ n else 0) :=
        hasSum_sum_of_ne_finset_zero (s := Finset.range N₀) fun n hn ↦ by
          simp [Finset.mem_range.not.mp hn]
      convert hs using 1
      refine (Finset.sum_congr rfl fun n hn ↦ ?_).symm
      simp [Finset.mem_range.mp hn]
    refine ((hsum_a z hz).sub hfin).congr_fun fun n ↦ ?_
    simp only [b]
    by_cases hn : N₀ ≤ n
    · have hnot : ¬ n < N₀ := not_lt.mpr hn
      simp [hn, hnot]
    · have hlt : n < N₀ := lt_of_not_ge hn
      simp [hn, hlt]
  -- Helper: uniform upper bound on `‖h(z)‖` away from one pole `α₀` with `‖α₀‖ = M`.
  have hbound_away (α₀ : ℂ) (hα₀_mem : α₀ ∈ T) (hα₀_norm : ‖α₀‖ = M) :
      ∃ K : ℝ, ∀ k : ℕ,
        let t : ℝ := 1 - 1 / ((k : ℝ) + 2)
        let z : ℂ := (t : ℂ) / α₀
        let m₀ : ℕ := T.count α₀
        ‖h z + (m₀ : ℂ) * ((k : ℂ) + 2)‖ ≤ K := by
    have hα₀_ne : α₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hα₀_norm; linarith
    have ht_bounds (k : ℕ) :
        0 ≤ 1 - 1 / ((k : ℝ) + 2) ∧ 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hinv_pos : 0 ≤ 1 / ((k : ℝ) + 2) := by positivity
      have hinv_le : 1 / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      exact ⟨by linarith, by linarith⟩
    have h1_bound : ∃ K₁ : ℝ, ∀ k : ℕ,
        ‖(1 - ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) / α₀)⁻¹‖ ≤ K₁ := by
      refine ⟨(1 - 1 / M)⁻¹, fun k ↦ ?_⟩
      set t : ℝ := 1 - 1 / ((k : ℝ) + 2)
      obtain ⟨ht0, ht1⟩ := ht_bounds k
      have hsub : 1 - 1 / M ≤ ‖1 - (t : ℂ) / α₀‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) / α₀)
        rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0, hα₀_norm] at htri
        have htle : t / M ≤ 1 / M := div_le_div_of_nonneg_right ht1 hM_pos.le
        linarith
      rw [norm_inv]
      exact inv_anti₀ (by rw [sub_pos, div_lt_one hM_pos]; exact hM_gt_one) hsub
    have hB_bound : ∃ K₂ : ℝ, ∀ k : ℕ,
        ‖(C : ℂ) *
          (1 - (B : ℂ) * (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) / α₀))⁻¹‖ ≤ K₂ := by
      refine ⟨C * (1 - B / M)⁻¹, fun k ↦ ?_⟩
      set t : ℝ := 1 - 1 / ((k : ℝ) + 2)
      obtain ⟨ht0, ht1⟩ := ht_bounds k
      have hsub : 1 - B / M ≤ ‖1 - (B : ℂ) * ((t : ℂ) / α₀)‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((B : ℂ) * ((t : ℂ) / α₀))
        rw [norm_one, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_real, Real.norm_of_nonneg ht0, hα₀_norm] at htri
        have htle : B * (t / M) ≤ B / M := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith) hM_pos.le
        linarith
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by rw [sub_pos, div_lt_one hM_pos]; exact hM_gt_B) hsub) hC
    have hP_bound : ∃ K₃ : ℝ, ∀ k : ℕ,
        ‖P (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) / α₀)‖ ≤ K₃ := by
      refine ⟨∑ n ∈ Finset.range N₀, |a n| * (1 / M) ^ n, fun k ↦ ?_⟩
      set t : ℝ := 1 - 1 / ((k : ℝ) + 2)
      obtain ⟨ht0, ht1⟩ := ht_bounds k
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg ht0, hα₀_norm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht1 hM_pos.le) n)
        (abs_nonneg _)
    have hT_bound : ∀ U : Multiset ℂ, (∀ μ ∈ U, ‖μ‖ ≤ M ∧ μ ≠ α₀) →
        ∃ KU : ℝ, ∀ k : ℕ,
          ‖(U.map fun μ ↦
            (1 - μ * (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) / α₀))⁻¹).sum‖ ≤ KU := by
      intro U
      induction U using Multiset.induction_on with
      | empty => intro _; exact ⟨0, fun _ ↦ by simp⟩
      | cons μ U ih =>
        intro hU
        obtain ⟨hμle, hμne⟩ := hU μ (Multiset.mem_cons_self _ _)
        obtain ⟨KU, hKU⟩ := ih fun x hx ↦ hU x (Multiset.mem_cons_of_mem hx)
        have hζnorm : ‖μ / α₀‖ ≤ 1 := by
          rw [norm_div, hα₀_norm, div_le_one hM_pos]; exact hμle
        have hζne : μ / α₀ ≠ 1 := fun h1 ↦ hμne ((div_eq_one_iff_eq hα₀_ne).mp h1)
        obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_one_sub_mul_real hζnorm hζne
        refine ⟨δ⁻¹ + KU, fun k ↦ ?_⟩
        simp only [Multiset.map_cons, Multiset.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hKU k))
        set t : ℝ := 1 - 1 / ((k : ℝ) + 2)
        obtain ⟨ht0, ht1⟩ := ht_bounds k
        have heq : μ * ((t : ℂ) / α₀) = (μ / α₀) * (t : ℂ) := by ring
        rw [heq, norm_inv]
        exact inv_anti₀ hδ_pos (hδ t ht0 ht1)
    obtain ⟨K₁, hK₁⟩ := h1_bound
    obtain ⟨K₂, hK₂⟩ := hB_bound
    obtain ⟨K₃, hK₃⟩ := hP_bound
    obtain ⟨K₄, hK₄⟩ := hT_bound (T.filter (· ≠ α₀)) fun μ hμ ↦
      ⟨hT_le μ (Multiset.mem_of_mem_filter hμ), (Multiset.mem_filter.mp hμ).2⟩
    refine ⟨K₁ + K₂ + K₃ + K₄, fun k ↦ ?_⟩
    set t : ℝ := 1 - 1 / ((k : ℝ) + 2)
    set z : ℂ := (t : ℂ) / α₀
    have hsplit : T = T.filter (· = α₀) + T.filter (· ≠ α₀) :=
      (Multiset.filter_add_not (· = α₀) T).symm
    have heq_part :
        ((T.filter (· = α₀)).map fun μ ↦ (1 - μ * z)⁻¹).sum =
          (T.count α₀ : ℂ) * ((k : ℂ) + 2) := by
      have hfil : T.filter (· = α₀) = Multiset.replicate (T.count α₀) α₀ := by
        ext x
        rw [Multiset.count_filter, Multiset.count_replicate]
        by_cases hx : x = α₀
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      rw [hfil, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
      congr 1
      have h1 : 1 - α₀ * z = ((k : ℂ) + 2)⁻¹ := by
        have hk0 : (k : ℂ) + 2 ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 2).ne'
        simp only [z, t, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
          Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat]
        field_simp [hα₀_ne, hk0]
        ring
      rw [h1, inv_inv]
    have hsum_split :
        (T.map fun μ ↦ (1 - μ * z)⁻¹).sum =
          (T.count α₀ : ℂ) * ((k : ℂ) + 2) +
            ((T.filter (· ≠ α₀)).map fun μ ↦ (1 - μ * z)⁻¹).sum := by
      conv_lhs => rw [hsplit]
      rw [Multiset.map_add, Multiset.sum_add, heq_part]
    have hrearr : h z + (T.count α₀ : ℂ) * ((k : ℂ) + 2) =
        (1 - z)⁻¹ + (C : ℂ) * (1 - (B : ℂ) * z)⁻¹ - P z -
          ((T.filter (· ≠ α₀)).map fun μ ↦ (1 - μ * z)⁻¹).sum := by
      simp only [h, g, hsum_split]
      ring
    dsimp only
    rw [hrearr]
    have h1 := norm_sub_le
      ((1 - z)⁻¹ + (C : ℂ) * (1 - (B : ℂ) * z)⁻¹ - P z)
      (((T.filter (· ≠ α₀)).map fun μ ↦ (1 - μ * z)⁻¹).sum)
    have h2 := norm_sub_le ((1 - z)⁻¹ + (C : ℂ) * (1 - (B : ℂ) * z)⁻¹) (P z)
    have h3 := norm_add_le (1 - z)⁻¹ ((C : ℂ) * (1 - (B : ℂ) * z)⁻¹)
    linarith [hK₁ k, hK₂ k, hK₃ k, hK₄ k]
  -- Now split on whether `(M : ℂ) ∈ T`.
  by_cases hM_mem : (M : ℂ) ∈ T
  · -- Case 1: `(M : ℂ) ∈ T`, evaluate on the positive real axis `x_k = (1 - 1/(k+2)) / M`.
    have hM_norm : ‖(M : ℂ)‖ = M := by
      rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    obtain ⟨K, hK⟩ := hbound_away (M : ℂ) hM_mem hM_norm
    have hm_pos : 1 ≤ T.count (M : ℂ) := Multiset.count_pos.mpr hM_mem
    obtain ⟨k, hk⟩ := exists_nat_gt K
    set t : ℝ := 1 - 1 / ((k : ℝ) + 2)
    have ht_pos : 0 < t := by
      have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have ht_lt : t < 1 := by
      have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    set x : ℝ := t / M
    have hx_pos : 0 < x := div_pos ht_pos hM_pos
    have hx_lt : ‖(x : ℂ)‖ < 1 / M := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      exact div_lt_div_of_pos_right ht_lt hM_pos
    have hnonneg : 0 ≤ (h (x : ℂ)).re := by
      have hre_sum : HasSum (fun n : ℕ ↦ b n * x ^ n) (h (x : ℂ)).re := by
        have h1 := Complex.reCLM.hasSum (hsum_b (x : ℂ) hx_lt)
        refine h1.congr_fun fun n ↦ ?_
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
        simp only [Complex.reCLM_apply, Complex.ofReal_re]
      rw [← hre_sum.tsum_eq]
      exact tsum_nonneg fun n ↦ mul_nonneg (hb_nonneg n) (pow_nonneg hx_pos.le n)
    have hre_le : (h (x : ℂ)).re + (T.count (M : ℂ) : ℝ) * ((k : ℝ) + 2) ≤ K := by
      have hxz : (x : ℂ) = (t : ℂ) / (M : ℂ) := by simp [x]
      have h1 := hK k
      dsimp only at h1
      rw [← hxz] at h1
      calc (h (x : ℂ)).re + (T.count (M : ℂ) : ℝ) * ((k : ℝ) + 2)
          = (h (x : ℂ) + (T.count (M : ℂ) : ℂ) * ((k : ℂ) + 2)).re := by simp
        _ ≤ ‖h (x : ℂ) + (T.count (M : ℂ) : ℂ) * ((k : ℂ) + 2)‖ :=
            Complex.re_le_norm _
        _ ≤ K := h1
    have hcount_ge : (1 : ℝ) ≤ (T.count (M : ℂ) : ℝ) := by exact_mod_cast hm_pos
    nlinarith
  · -- Case 2: `(M : ℂ) ∉ T`. Shift the Taylor expansion to `r₁ = 1 / (2 M)`.
    set r₁ : ℝ := 1 / (2 * M)
    have hr₁_pos : 0 < r₁ := by positivity
    have hα_lt (α : ℂ) (hα : α.re < M) (hαn : ‖α‖ ≤ M) :
        ‖α / (1 - α * (r₁ : ℂ))‖ < 2 * M := by
      have hden_ne : 1 - α * (r₁ : ℂ) ≠ 0 := by
        intro h0
        have h1 : α * (r₁ : ℂ) = 1 := (sub_eq_zero.mp h0).symm
        have h2 := congrArg (‖·‖) h1
        rw [norm_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le] at h2
        have h3 : ‖α‖ * r₁ ≤ 1 / 2 := by
          calc ‖α‖ * r₁ ≤ M * (1 / (2 * M)) :=
                mul_le_mul_of_nonneg_right hαn hr₁_pos.le
            _ = 1 / 2 := by field_simp [hM_pos.ne']
        linarith
      have h2M : (2 * M : ℂ) * (1 - α * (r₁ : ℂ)) = (2 * M : ℂ) - α := by
        simp only [r₁, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
        field_simp [hM0]
      rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hden_ne)]
      have hmul : 2 * M * ‖1 - α * (r₁ : ℂ)‖ = ‖(2 * M : ℂ) - α‖ := by
        rw [← h2M, norm_mul, show ‖(2 * M : ℂ)‖ = 2 * M by
          rw [show (2 * M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      rw [hmul]
      exact norm_lt_norm_two_mul_sub hM_pos hα
    -- Collect all pole parameters `A = {1, B} ∪ T.toFinset`.
    let A : Finset ℂ := insert (1 : ℂ) (insert (B : ℂ) T.toFinset)
    have hA_prop (α : ℂ) (hα : α ∈ A) : α.re < M ∧ ‖α‖ ≤ M := by
      simp only [A, Finset.mem_insert, Multiset.mem_toFinset] at hα
      rcases hα with rfl | rfl | hμ
      · exact ⟨by simpa using hM_gt_one, by simpa using hM_gt_one.le⟩
      · exact ⟨by simpa using hM_gt_B, by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hM_gt_B.le⟩
      · refine ⟨?_, hT_le α hμ⟩
        have hle : α.re ≤ M := (Complex.re_le_norm α).trans (hT_le α hμ)
        refine lt_of_le_of_ne hle fun hre_eq ↦ hM_mem ?_
        have him_eq : α.im = 0 := by
          have hsq := Complex.sq_norm α
          rw [Complex.normSq_apply, hre_eq] at hsq
          have hle2 : ‖α‖ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg α) (hT_le α hμ) 2
          nlinarith
        have hαeq : α = (M : ℂ) := Complex.ext hre_eq him_eq
        exact hαeq ▸ hμ
    have hA_ne : A.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    obtain ⟨α_max, hα_max_mem, hα_max⟩ :=
      A.exists_max_image (fun α : ℂ ↦ ‖α / (1 - α * (r₁ : ℂ))‖) hA_ne
    set L : ℝ := ‖α_max / (1 - α_max * (r₁ : ℂ))‖
    have hL_lt : L < 2 * M :=
      hα_lt α_max (hA_prop α_max hα_max_mem).1 (hA_prop α_max hα_max_mem).2
    have hL_nonneg : 0 ≤ L := norm_nonneg _
    -- Pick `ρ > r₁ = 1 / (2 * M)` such that `L * ρ < 1`.
    have hρ_ex : ∃ ρ : ℝ, r₁ < ρ ∧ L * ρ < 1 := by
      by_cases hL0 : L = 0
      · refine ⟨1 / M, ?_, by rw [hL0, zero_mul]; norm_num⟩
        simp only [r₁]; field_simp [hM_pos.ne']; linarith
      · have hLpos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
        have hlt : r₁ < 1 / L := by
          simp only [r₁]
          exact one_div_lt_one_div_of_lt hLpos hL_lt
        refine ⟨(r₁ + 1 / L) / 2, by linarith, ?_⟩
        have : (r₁ + 1 / L) / 2 < 1 / L := by linarith
        calc L * ((r₁ + 1 / L) / 2) < L * (1 / L) := mul_lt_mul_of_pos_left this hLpos
          _ = 1 := mul_one_div_cancel hLpos.ne'
    obtain ⟨ρ, hρ_gt, hLρ_lt⟩ := hρ_ex
    have hρ_pos : 0 < ρ := lt_trans hr₁_pos hρ_gt
    have hα_prod_lt (α : ℂ) (hα : α ∈ A) : ‖α / (1 - α * (r₁ : ℂ))‖ * ρ < 1 := by
      calc ‖α / (1 - α * (r₁ : ℂ))‖ * ρ ≤ L * ρ :=
            mul_le_mul_of_nonneg_right (hα_max α hα) hρ_pos.le
        _ < 1 := hLρ_lt
    -- For every `k`, identify `c_k := ∑' m, choose (m + k) k * b (m + k) * r₁^m`.
    have hr₁_norm_lt (α : ℂ) (hα : α ∈ A) : ‖α * (r₁ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
      calc ‖α‖ * r₁ ≤ M * (1 / (2 * M)) :=
            mul_le_mul_of_nonneg_right (hA_prop α hα).2 hr₁_pos.le
        _ = 1 / 2 := by field_simp [hM_pos.ne']
        _ < 1 := by norm_num
    let c_closed : ℕ → ℂ := fun k ↦
      1 / (1 - (r₁ : ℂ)) ^ (k + 1) +
        (C : ℂ) * ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1)) -
        (T.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum -
        ∑ n ∈ Finset.range N₀, (Nat.choose n k : ℂ) * (a n : ℂ) * (r₁ : ℂ) ^ (n - k)
    have hsum_ck (k : ℕ) :
        HasSum (fun m : ℕ ↦ (Nat.choose (m + k) k : ℂ) * (b (m + k) : ℂ) * (r₁ : ℂ) ^ m)
          (c_closed k) := by
      have h1 : HasSum
          (fun m : ℕ ↦ (Nat.choose (m + k) k : ℂ) * (1 : ℂ) ^ (m + k) * (r₁ : ℂ) ^ m)
          ((1 : ℂ) ^ k / (1 - (1 : ℂ) * (r₁ : ℂ)) ^ (k + 1)) :=
        hasSum_choose_mul_alpha_pow (hr₁_norm_lt 1 (Finset.mem_insert_self _ _)) k
      have h2 : HasSum (fun m : ℕ ↦ (C : ℂ) *
            ((Nat.choose (m + k) k : ℂ) * (B : ℂ) ^ (m + k) * (r₁ : ℂ) ^ m))
          ((C : ℂ) * ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1))) :=
        (hasSum_choose_mul_alpha_pow
          (hr₁_norm_lt (B : ℂ)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) k).mul_left (C : ℂ)
      have h3 : HasSum (fun m : ℕ ↦
            (Nat.choose (m + k) k : ℂ) * (T.map (· ^ (m + k))).sum * (r₁ : ℂ) ^ m)
          ((T.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum) := by
        have hgen (U : Multiset ℂ) (hU : ∀ μ ∈ U, μ ∈ A) :
            HasSum (fun m : ℕ ↦
              (Nat.choose (m + k) k : ℂ) * (U.map (· ^ (m + k))).sum * (r₁ : ℂ) ^ m)
            ((U.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum) := by
          induction U using Multiset.induction_on with
          | empty => simp
          | cons μ U ih =>
            have hhead := hasSum_choose_mul_alpha_pow
              (hr₁_norm_lt μ (hU μ (Multiset.mem_cons_self _ _))) k
            have htail := ih fun x hx ↦ hU x (Multiset.mem_cons_of_mem hx)
            simp only [Multiset.map_cons, Multiset.sum_cons]
            refine (hhead.add htail).congr_fun fun m ↦ ?_
            ring
        exact hgen T fun μ hμ ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Multiset.mem_toFinset.mpr hμ))
      have ha_shift : HasSum (fun m : ℕ ↦
            (Nat.choose (m + k) k : ℂ) * (a (m + k) : ℂ) * (r₁ : ℂ) ^ m)
          (1 / (1 - (r₁ : ℂ)) ^ (k + 1) +
            (C : ℂ) * ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1)) -
            (T.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum) := by
        have hcomb : HasSum
            (fun m : ℕ ↦ (Nat.choose (m + k) k : ℂ) * (a (m + k) : ℂ) * (r₁ : ℂ) ^ m)
            (1 ^ k / (1 - 1 * (r₁ : ℂ)) ^ (k + 1) +
              (C : ℂ) * ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1)) -
              (T.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum) := by
          refine ((h1.add h2).sub h3).congr_fun fun m ↦ ?_
          rw [ha_coe_all (m + k), one_pow]
          ring
        simpa only [one_pow, one_mul] using hcomb
      have hfin_shift : HasSum (fun m : ℕ ↦ if m + k < N₀ then
              (Nat.choose (m + k) k : ℂ) * (a (m + k) : ℂ) * (r₁ : ℂ) ^ m else 0)
          (∑ n ∈ Finset.range N₀,
            (Nat.choose n k : ℂ) * (a n : ℂ) * (r₁ : ℂ) ^ (n - k)) := by
        have hsum_range : HasSum (fun m : ℕ ↦ if m + k < N₀ then
              (Nat.choose (m + k) k : ℂ) * (a (m + k) : ℂ) * (r₁ : ℂ) ^ m else 0)
            (∑ m ∈ Finset.range N₀, if m + k < N₀ then
              (Nat.choose (m + k) k : ℂ) * (a (m + k) : ℂ) * (r₁ : ℂ) ^ m else 0) :=
          hasSum_sum_of_ne_finset_zero (s := Finset.range N₀) fun m hm ↦ by
            have hge : N₀ ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
            simp [show ¬ m + k < N₀ by omega]
        convert hsum_range using 1
        symm
        rw [← Finset.sum_filter]
        have hfilt :
            ∑ n ∈ Finset.range N₀,
              (Nat.choose n k : ℂ) * (a n : ℂ) * (r₁ : ℂ) ^ (n - k) =
            ∑ n ∈ (Finset.range N₀).filter (k ≤ ·),
              (Nat.choose n k : ℂ) * (a n : ℂ) * (r₁ : ℂ) ^ (n - k) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hkn : k ≤ n
          · simp [hkn]
          · simp [hkn, Nat.choose_eq_zero_of_lt (lt_of_not_ge hkn)]
        rw [hfilt]
        refine Finset.sum_nbij' (fun m ↦ m + k) (fun n ↦ n - k) ?_ ?_ ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
          exact ⟨hm.2, Nat.le_add_left k m⟩
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
          exact ⟨by omega, by omega⟩
        · intro m _; omega
        · intro n hn
          simp only [Finset.mem_filter] at hn
          omega
        · intro m _
          have hsub : m + k - k = m := by omega
          rw [hsub]
      refine (ha_shift.sub hfin_shift).congr_fun fun m ↦ ?_
      simp only [b]
      by_cases hmk : N₀ ≤ m + k
      · have hnot : ¬ m + k < N₀ := not_lt.mpr hmk
        simp [hmk, hnot]
      · have hlt : m + k < N₀ := lt_of_not_ge hmk
        simp [hmk, hlt]
    have hsum_ck_re (k : ℕ) :
        HasSum (fun m : ℕ ↦ (Nat.choose (m + k) k : ℝ) * b (m + k) * r₁ ^ m)
          (c_closed k).re := by
      have h1 := Complex.reCLM.hasSum (hsum_ck k)
      refine h1.congr_fun fun m ↦ ?_
      have hcoe : (Nat.choose (m + k) k : ℂ) * (b (m + k) : ℂ) * (r₁ : ℂ) ^ m =
          (((Nat.choose (m + k) k : ℝ) * b (m + k) * r₁ ^ m : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcoe, Complex.reCLM_apply, Complex.ofReal_re]
    have hck_re_nonneg (k : ℕ) : 0 ≤ (c_closed k).re := by
      rw [← (hsum_ck_re k).tsum_eq]
      exact tsum_nonneg fun m ↦ by
        have := hb_nonneg (m + k)
        positivity
    -- Show `∑' k, (c_closed k).re * ρ^k` converges using `hα_prod_lt`.
    have hsumm_term (α : ℂ) (hα : α ∈ A) :
        Summable (fun k : ℕ ↦ ‖α ^ k / (1 - α * (r₁ : ℂ)) ^ (k + 1)‖ * ρ ^ k) := by
      have hgeo : Summable (fun k : ℕ ↦ (‖α / (1 - α * (r₁ : ℂ))‖ * ρ) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (hα_prod_lt α hα)
      refine (hgeo.mul_left ‖(1 - α * (r₁ : ℂ))⁻¹‖).congr fun k ↦ ?_
      rw [norm_inv, norm_div, mul_pow, div_pow, norm_div, norm_pow, norm_pow, pow_succ]
      ring
    have hsumm_c_norm : Summable (fun k : ℕ ↦ ‖c_closed k‖ * ρ ^ k) := by
      have h1 : Summable (fun k : ℕ ↦ ‖1 / (1 - (r₁ : ℂ)) ^ (k + 1)‖ * ρ ^ k) := by
        simpa using hsumm_term 1 (Finset.mem_insert_self _ _)
      have h2 : Summable (fun k : ℕ ↦
          ‖(C : ℂ) *
            ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1))‖ * ρ ^ k) := by
        have hB := (hsumm_term (B : ℂ)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).mul_left ‖(C : ℂ)‖
        refine hB.congr fun k ↦ ?_
        rw [norm_mul, mul_assoc]
      have h3 : Summable (fun k : ℕ ↦
          ‖(T.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum‖ * ρ ^ k) := by
        have hgen (U : Multiset ℂ) (hU : ∀ μ ∈ U, μ ∈ A) :
            Summable (fun k : ℕ ↦
              ‖(U.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum‖ *
                ρ ^ k) := by
          induction U using Multiset.induction_on with
          | empty => simp
          | cons μ U ih =>
            have hhead := hsumm_term μ (hU μ (Multiset.mem_cons_self _ _))
            have htail := ih fun x hx ↦ hU x (Multiset.mem_cons_of_mem hx)
            refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
              (hhead.add htail)
            simp only [Multiset.map_cons, Multiset.sum_cons]
            have htri := norm_add_le (μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1))
              ((U.map fun x ↦ x ^ k / (1 - x * (r₁ : ℂ)) ^ (k + 1)).sum)
            nlinarith [pow_nonneg hρ_pos.le k]
        exact hgen T fun μ hμ ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Multiset.mem_toFinset.mpr hμ))
      have h4 : Summable (fun k : ℕ ↦
          ‖∑ n ∈ Finset.range N₀,
            (Nat.choose n k : ℂ) * (a n : ℂ) * (r₁ : ℂ) ^ (n - k)‖ * ρ ^ k) := by
        refine summable_of_ne_finset_zero (s := Finset.range N₀) fun k hk ↦ ?_
        have hge : N₀ ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
        have hzero :
            ∑ n ∈ Finset.range N₀,
              (Nat.choose n k : ℂ) * (a n : ℂ) * (r₁ : ℂ) ^ (n - k) = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hlt : n < k := lt_of_lt_of_le (Finset.mem_range.mp hn) hge
          simp [Nat.choose_eq_zero_of_lt hlt]
        rw [hzero, norm_zero, zero_mul]
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
        (((h1.add h2).add h3).add h4)
      have ht1 := norm_sub_le
        (1 / (1 - (r₁ : ℂ)) ^ (k + 1) +
          (C : ℂ) * ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1)) -
          (T.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum)
        (∑ n ∈ Finset.range N₀, (Nat.choose n k : ℂ) * (a n : ℂ) * (r₁ : ℂ) ^ (n - k))
      have ht2 := norm_sub_le
        (1 / (1 - (r₁ : ℂ)) ^ (k + 1) +
          (C : ℂ) * ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1)))
        ((T.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum)
      have ht3 := norm_add_le (1 / (1 - (r₁ : ℂ)) ^ (k + 1))
        ((C : ℂ) * ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1)))
      have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ_pos.le k
      change ‖1 / (1 - (r₁ : ℂ)) ^ (k + 1) +
          (C : ℂ) * ((B : ℂ) ^ k / (1 - (B : ℂ) * (r₁ : ℂ)) ^ (k + 1)) -
          (T.map fun μ ↦ μ ^ k / (1 - μ * (r₁ : ℂ)) ^ (k + 1)).sum -
          ∑ n ∈ Finset.range N₀,
            (Nat.choose n k : ℂ) * (a n : ℂ) * (r₁ : ℂ) ^ (n - k)‖ * ρ ^ k ≤ _
      nlinarith
    have hsumm_c_re : Summable (fun k : ℕ ↦ (c_closed k).re * ρ ^ k) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hck_re_nonneg k) (pow_nonneg hρ_pos.le k))
        (fun k ↦ mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (pow_nonneg hρ_pos.le k))
        hsumm_c_norm
    set S_bound : ℝ := ∑' k : ℕ, (c_closed k).re * ρ ^ k
    -- Bound every partial sum `∑_{n < N} b_n (r₁ + ρ)^n ≤ S_bound`.
    have hpartial_le (N : ℕ) : ∑ n ∈ Finset.range N, b n * (r₁ + ρ) ^ n ≤ S_bound := by
      have hexp (n : ℕ) (hn : n ∈ Finset.range N) :
          b n * (r₁ + ρ) ^ n =
            ∑ k ∈ Finset.range N, b n * (Nat.choose n k : ℝ) * r₁ ^ (n - k) * ρ ^ k := by
        rw [add_comm r₁ ρ, add_pow, Finset.mul_sum]
        have hsub : Finset.range (n + 1) ⊆ Finset.range N :=
          Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k _ ↦ by ring
        · intro k _ hk_not
          have hgt : n < k := Nat.lt_of_succ_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hk_not))
          simp [Nat.choose_eq_zero_of_lt hgt]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hterm_le (k : ℕ) (hk : k ∈ Finset.range N) :
          ∑ n ∈ Finset.range N, b n * (Nat.choose n k : ℝ) * r₁ ^ (n - k) * ρ ^ k ≤
            (c_closed k).re * ρ ^ k := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ_pos.le k)
        have hinner :
            ∑ n ∈ Finset.range N, b n * (Nat.choose n k : ℝ) * r₁ ^ (n - k) =
            ∑ m ∈ Finset.range (N - k),
              (Nat.choose (m + k) k : ℝ) * b (m + k) * r₁ ^ m := by
          have hfilt :
              ∑ n ∈ Finset.range N, b n * (Nat.choose n k : ℝ) * r₁ ^ (n - k) =
              ∑ n ∈ (Finset.range N).filter (k ≤ ·),
                b n * (Nat.choose n k : ℝ) * r₁ ^ (n - k) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            by_cases hkn : k ≤ n
            · simp [hkn]
            · simp [hkn, Nat.choose_eq_zero_of_lt (lt_of_not_ge hkn)]
          rw [hfilt]
          refine (Finset.sum_nbij' (fun m ↦ m + k) (fun n ↦ n - k) ?_ ?_ ?_ ?_ ?_).symm
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
            exact ⟨by omega, Nat.le_add_left k m⟩
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
            omega
          · intro m _; omega
          · intro n hn
            simp only [Finset.mem_filter] at hn
            omega
          · intro m _
            have hsub : m + k - k = m := by omega
            rw [hsub]
            ring
        rw [hinner, ← (hsum_ck_re k).tsum_eq]
        exact (hsum_ck_re k).summable.sum_le_tsum (Finset.range (N - k)) fun m _ ↦ by
          have := hb_nonneg (m + k)
          positivity
      exact (Finset.sum_le_sum hterm_le).trans <|
        hsumm_c_re.sum_le_tsum (Finset.range N) fun k _ ↦
          mul_nonneg (hck_re_nonneg k) (pow_nonneg hρ_pos.le k)
    -- Hence `‖h z‖ ≤ S_bound` for every `‖z‖ < 1 / M`.
    have hnorm_h_le (z : ℂ) (hz : ‖z‖ < 1 / M) : ‖h z‖ ≤ S_bound := by
      have hz_le : ‖z‖ ≤ r₁ + ρ := by
        have h1 : 1 / M = r₁ + r₁ := by simp only [r₁]; field_simp [hM_pos.ne']; ring
        linarith
      have hsumm_norm : Summable (fun n : ℕ ↦ ‖(b n : ℂ) * z ^ n‖) := by
        refine summable_of_sum_range_le (c := S_bound) (fun n ↦ norm_nonneg _) fun N ↦ ?_
        calc ∑ n ∈ Finset.range N, ‖(b n : ℂ) * z ^ n‖
            = ∑ n ∈ Finset.range N, b n * ‖z‖ ^ n := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hb_nonneg n)]
          _ ≤ ∑ n ∈ Finset.range N, b n * (r₁ + ρ) ^ n :=
              Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg z) hz_le n) (hb_nonneg n)
          _ ≤ S_bound := hpartial_le N
      have htsum_le : ∑' n : ℕ, ‖(b n : ℂ) * z ^ n‖ ≤ S_bound :=
        hsumm_norm.tsum_le_of_sum_range_le fun N ↦ by
          calc ∑ n ∈ Finset.range N, ‖(b n : ℂ) * z ^ n‖
              = ∑ n ∈ Finset.range N, b n * ‖z‖ ^ n := by
                refine Finset.sum_congr rfl fun n _ ↦ ?_
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hb_nonneg n)]
            _ ≤ ∑ n ∈ Finset.range N, b n * (r₁ + ρ) ^ n :=
                Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg z) hz_le n) (hb_nonneg n)
            _ ≤ S_bound := hpartial_le N
      rw [← (hsum_b z hz).tsum_eq]
      exact (norm_tsum_le_tsum_norm hsumm_norm).trans htsum_le
    -- Contradict the pole of `h` at `z_k = (1 - 1 / (k + 2)) / μ₀`.
    obtain ⟨K, hK⟩ := hbound_away μ₀ hμ₀_mem rfl
    have hm_pos : 1 ≤ T.count μ₀ := Multiset.count_pos.mpr hμ₀_mem
    obtain ⟨k, hk⟩ := exists_nat_gt (K + S_bound)
    set t : ℝ := 1 - 1 / ((k : ℝ) + 2)
    have ht_pos : 0 < t := by
      have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have ht_lt : t < 1 := by
      have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    set z : ℂ := (t : ℂ) / μ₀
    have hz_lt : ‖z‖ < 1 / M := by
      simp only [z, norm_div, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact div_lt_div_of_pos_right ht_lt hM_pos
    have hnorm_pole : ‖(T.count μ₀ : ℂ) * ((k : ℂ) + 2)‖ ≤ K + S_bound := by
      have h1 : (T.count μ₀ : ℂ) * ((k : ℂ) + 2) =
          (h z + (T.count μ₀ : ℂ) * ((k : ℂ) + 2)) - h z := by ring
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add (by simpa [z, t] using hK k) (hnorm_h_le z hz_lt))
    have hnorm_eq :
        ‖(T.count μ₀ : ℂ) * ((k : ℂ) + 2)‖ =
          (T.count μ₀ : ℝ) * ((k : ℝ) + 2) := by
      have hcoe : (T.count μ₀ : ℂ) * ((k : ℂ) + 2) =
          (((T.count μ₀ : ℝ) * ((k : ℝ) + 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcoe, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_eq] at hnorm_pole
    have hcount_ge : (1 : ℝ) ≤ (T.count μ₀ : ℝ) := by exact_mod_cast hm_pos
    nlinarith

end Pringsheim

/-! ### 2. Bombieri's Derivative-Free Upper Bound -/

section Bombieri

private lemma exists_distinct_ord_riemannRochSpace {Fq F : Type*} [Field Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    {P₀ : Place Fq F} (hP₀ : P₀.degree = 1) (n : ℕ) :
    ∃ v : Fin (Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P₀)) → F,
      (∀ j, v j ∈ riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint P₀)) ∧
      (∀ j, v j ≠ 0) ∧
      (∀ j, -(n : ℤ) ≤ P₀.ord (v j) ∧ P₀.ord (v j) ≤ 0) ∧
      Function.Injective (fun j ↦ P₀.ord (v j)) := by
  induction n with
  | zero =>
    have hdim0 : Divisor.dim (((0 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) = 1 := by
      simp only [Nat.cast_zero, zero_smul, Divisor.dim_zero hF]
      exact isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex
    refine ⟨fun _ ↦ (1 : F), fun _ ↦ ?_, fun _ ↦ one_ne_zero,
      fun _ ↦ ?_, fun i j _ ↦ ?_⟩
    · simp only [Nat.cast_zero, zero_smul]
      exact one_mem_riemannRochSpace_iff.mpr le_rfl
    · simp
    · exact Fin.ext (by omega)
  | succ n ih =>
    let Dn : Divisor Fq F := (n : ℤ) • WeilDivisor.ofPoint P₀
    let Dn1 : Divisor Fq F := ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀
    obtain ⟨v, hv_mem, hv_ne, hv_ord, hv_inj⟩ := ih
    have hDn1 : Dn1 = Dn + WeilDivisor.ofPoint P₀ := by
      simp only [Dn1, Dn, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
    let _ : FiniteDimensional Fq (riemannRochSpace Dn) := finiteDimensional_riemannRochSpace hF Dn
    let _ : FiniteDimensional Fq (riemannRochSpace Dn1) := finiteDimensional_riemannRochSpace hF Dn1
    have hle_sub : riemannRochSpace Dn ≤ riemannRochSpace Dn1 :=
      riemannRochSpace_mono (by rw [hDn1]; exact WeilDivisor.le_add_ofPoint Dn P₀)
    have hle_dim : Divisor.dim Dn ≤ Divisor.dim Dn1 := by
      rw [Divisor.dim_def, Divisor.dim_def]
      exact Submodule.finrank_mono hle_sub
    have hadd_le : Divisor.dim Dn1 ≤ Divisor.dim Dn + 1 := by
      rw [Divisor.dim_def, Divisor.dim_def, hDn1]
      simpa [hP₀] using finrank_riemannRochSpace_add_ofPoint_le hF Dn P₀ inferInstance
    rcases Nat.eq_or_lt_of_le hle_dim with heq | hlt
    · let e : Fin (Divisor.dim Dn1) ≃ Fin (Divisor.dim Dn) := finCongr heq.symm
      refine ⟨fun i ↦ v (e i), fun i ↦ hle_sub (hv_mem (e i)), fun i ↦ hv_ne (e i),
        fun i ↦ ?_, fun i j hij ↦ e.injective (hv_inj hij)⟩
      have h1 := hv_ord (e i)
      dsimp only
      exact ⟨by omega, h1.2⟩
    · have hs' : Divisor.dim Dn1 = Divisor.dim Dn + 1 := by omega
      have hlt_sub : riemannRochSpace Dn < riemannRochSpace Dn1 := by
        rw [Divisor.dim_def, Divisor.dim_def] at hlt
        exact Submodule.lt_of_le_of_finrank_lt_finrank hle_sub hlt
      obtain ⟨f, hf_mem, hf_not⟩ := exists_mem_notMem_of_lt hlt_sub
      have hf0 : f ≠ 0 := fun h0 ↦ hf_not (h0 ▸ zero_mem _)
      have hf_spec := (mem_riemannRochSpace_zsmul_ofPoint_iff hf0).mp hf_mem
      have hf_ord : P₀.ord f = -((n + 1 : ℕ) : ℤ) := by
        have hlt_ord : P₀.ord f < -(n : ℤ) := by
          by_contra hge
          push Not at hge
          exact hf_not ((mem_riemannRochSpace_zsmul_ofPoint_iff hf0).mpr ⟨hge, hf_spec.2⟩)
        have hge_ord := hf_spec.1
        omega
      let e : Fin (Divisor.dim Dn1) ≃ Fin (Divisor.dim Dn + 1) := finCongr hs'
      let w : Fin (Divisor.dim Dn + 1) → F := Fin.snoc v f
      have hw_mem (k : Fin (Divisor.dim Dn + 1)) : w k ∈ riemannRochSpace Dn1 :=
        Fin.lastCases (by simpa [w] using hf_mem)
          (fun j ↦ by simpa [w] using hle_sub (hv_mem j)) k
      have hw_ne (k : Fin (Divisor.dim Dn + 1)) : w k ≠ 0 :=
        Fin.lastCases (by simpa [w] using hf0) (fun j ↦ by simpa [w] using hv_ne j) k
      have hw_ord (k : Fin (Divisor.dim Dn + 1)) :
          -((n + 1 : ℕ) : ℤ) ≤ P₀.ord (w k) ∧ P₀.ord (w k) ≤ 0 :=
        Fin.lastCases (by simp only [w, Fin.snoc_last, hf_ord]; omega)
          (fun j ↦ by have h1 := hv_ord j; simp only [w, Fin.snoc_castSucc]; omega) k
      have hw_inj : Function.Injective (fun k ↦ P₀.ord (w k)) := by
        intro a b
        revert b
        refine Fin.lastCases ?_ (fun i ↦ ?_) a
        · refine Fin.lastCases (fun _ ↦ rfl) (fun j hab' ↦ ?_)
          simp only [w, Fin.snoc_last, Fin.snoc_castSucc, hf_ord] at hab'
          have h1 := (hv_ord j).1
          omega
        · refine Fin.lastCases (fun hab' ↦ ?_) (fun j hab' ↦ ?_)
          · simp only [w, Fin.snoc_last, Fin.snoc_castSucc, hf_ord] at hab'
            have h1 := (hv_ord i).1
            omega
          · simp only [w, Fin.snoc_castSucc] at hab'
            exact congrArg Fin.castSucc (hv_inj hab')
      exact ⟨fun i ↦ w (e i), fun i ↦ hw_mem (e i), fun i ↦ hw_ne (e i),
        fun i ↦ hw_ord (e i), fun i j hij ↦ e.injective (hw_inj hij)⟩

/-- **Bombieri's derivative-free upper bound** for a geometric algebraic function field `F / Fq`
over a square finite field `|Fq| = q²` with `q > (g + 1)²`:
`N_1(F / Fq) ≤ q² + (2 g + 1) q`. -/
theorem ncard_degree_one_le_bombieri {Fq F : Type*} [Field Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    {q : ℕ} (hq_card : Nat.card Fq = q ^ 2) (hq_gt : (genus Fq F + 1) ^ 2 < q) :
    ({P : Place Fq F | P.degree = 1}).ncard ≤ q ^ 2 + (2 * genus Fq F + 1) * q := by
  classical
  let g : ℕ := genus Fq F
  let S1 : Set (Place Fq F) := {P : Place Fq F | P.degree = 1}
  by_cases hS1_empty : S1 = ∅
  · rw [show ({P : Place Fq F | P.degree = 1} : Set (Place Fq F)) = S1 from rfl,
      hS1_empty, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨P₀, hP₀⟩ := Set.ne_empty_iff_nonempty.mp hS1_empty
  have hP₀_deg : P₀.degree = 1 := hP₀
  change (g + 1) ^ 2 < q at hq_gt
  have hsq_ge1 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g)
  have hq_ge2 : 2 ≤ q := by omega
  have hg_lt_q : g < q := by nlinarith
  have hFq_fin : Finite Fq :=
    Nat.finite_of_card_ne_zero (by rw [hq_card]; positivity)
  let _ : Fintype Fq := Fintype.ofFinite Fq
  -- Express `q = p ^ a` where `p = ringChar Fq` is prime, so `x ↦ x ^ q` is additive on `F`.
  let p : ℕ := ringChar Fq
  let _ : CharP Fq p := ringChar.charP Fq
  obtain ⟨k_exp, hp_prime, hFq_pow⟩ := FiniteField.card Fq p
  have hq_dvd : q ∣ p ^ (k_exp : ℕ) := by
    refine ⟨q, ?_⟩
    rw [← sq, ← hq_card, Nat.card_eq_fintype_card, hFq_pow]
  obtain ⟨a, _, hq_eq_pow⟩ := (Nat.dvd_prime_pow hp_prime).mp hq_dvd
  let _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : CharP F p := charP_of_injective_algebraMap (algebraMap Fq F).injective p
  -- Set up Riemann–Roch parameters `m = q + 2 g`, `n = q - 1`.
  let m : ℕ := q + 2 * g
  let n : ℕ := q - 1
  let Dn : Divisor Fq F := (n : ℤ) • WeilDivisor.ofPoint P₀
  let Dm : Divisor Fq F := (m : ℤ) • WeilDivisor.ofPoint P₀
  let Dcod : Divisor Fq F := ((m + q * n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀
  let Daux : Divisor Fq F := ((q * m + n : ℕ) : ℤ) • WeilDivisor.ofPoint P₀
  let s : ℕ := Divisor.dim Dn
  obtain ⟨v, hv_mem, hv_ne, hv_ord, hv_inj⟩ :=
    exists_distinct_ord_riemannRochSpace hF hex hP₀_deg n
  -- Construct `Φ : (Fin s → L(m P₀)) →ₗ[Fq] L((m + q n) P₀)`, `w ↦ ∑ w_j v_j^q`.
  have hterm_cod (j : Fin s) (x : riemannRochSpace Dm) :
      (x : F) * (v j) ^ q ∈ riemannRochSpace Dcod := by
    have hvq : (v j) ^ q ∈ riemannRochSpace ((q : ℤ) • Dn) :=
      pow_mem_riemannRochSpace_zsmul (hv_mem j) q
    have hmul := mul_mem_riemannRochSpace_add x.property hvq
    have hdiv_eq : Dm + (q : ℤ) • Dn = Dcod := by
      simp only [Dm, Dn, Dcod, smul_smul, ← add_smul]
      congr 1
    rwa [hdiv_eq] at hmul
  let Φ : (Fin s → riemannRochSpace Dm) →ₗ[Fq] riemannRochSpace Dcod :=
    { toFun := fun w ↦
        ⟨∑ j : Fin s, (w j : F) * (v j) ^ q,
          sum_mem fun j _ ↦ hterm_cod j (w j)⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext <| by
        change ∑ j : Fin s, ((w₁ j : F) + (w₂ j : F)) * (v j) ^ q =
          (∑ j : Fin s, (w₁ j : F) * (v j) ^ q) + (∑ j : Fin s, (w₂ j : F) * (v j) ^ q)
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ Subtype.ext <| by
        change ∑ j : Fin s, (c • (w j : F)) * (v j) ^ q =
          c • ∑ j : Fin s, (w j : F) * (v j) ^ q
        simp only [Finset.smul_sum, smul_mul_assoc] }
  -- Dimension count: `finrank codomain < finrank domain`.
  let _ : FiniteDimensional Fq (riemannRochSpace Dm) := finiteDimensional_riemannRochSpace hF Dm
  let _ : FiniteDimensional Fq (riemannRochSpace Dcod) := finiteDimensional_riemannRochSpace hF Dcod
  have hdeg_Dn : Divisor.degree Dn = (n : ℤ) := by
    simp [Dn, Divisor.degree_ofPoint, hP₀_deg]
  have hdeg_Dm : Divisor.degree Dm = (m : ℤ) := by
    simp [Dm, Divisor.degree_ofPoint, hP₀_deg]
  have hdeg_Dcod : Divisor.degree Dcod = ((m + q * n : ℕ) : ℤ) := by
    simp [Dcod, Divisor.degree_ofPoint, hP₀_deg]
  have hs_ge : q - g ≤ s := by
    have hR := Divisor.degree_add_one_sub_genus_le_dim hF Dn
    rw [hdeg_Dn] at hR
    change (n : ℤ) + 1 - (g : ℤ) ≤ (s : ℤ) at hR
    omega
  have hdm_ge : q + g + 1 ≤ Module.finrank Fq (riemannRochSpace Dm) := by
    have hR := Divisor.degree_add_one_sub_genus_le_dim hF Dm
    rw [hdeg_Dm, Divisor.dim_def] at hR
    change (m : ℤ) + 1 - (g : ℤ) ≤ (Module.finrank Fq (riemannRochSpace Dm) : ℤ) at hR
    omega
  have hm_eq : m + q * n = q ^ 2 + 2 * g := by
    have hqn : q * n + q = q ^ 2 := by
      have h1 : q * (q - 1) = q * q - q := Nat.mul_sub_one q q
      have h2 : q ≤ q * q := by nlinarith
      change q * (q - 1) + q = q ^ 2
      rw [h1, Nat.sub_add_cancel h2, sq]
    dsimp only [m]
    omega
  have hdcod_eq : Module.finrank Fq (riemannRochSpace Dcod) = q ^ 2 + g + 1 := by
    have hRR := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex (D := Dcod) (by
        rw [hdeg_Dcod, hm_eq]
        change 2 * (g : ℤ) - 1 ≤ ((q ^ 2 + 2 * g : ℕ) : ℤ)
        have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg (q : ℤ)
        push_cast
        linarith)
    rw [Divisor.dim_def, hdeg_Dcod, hm_eq] at hRR
    change (Module.finrank Fq (riemannRochSpace Dcod) : ℤ) =
      ((q ^ 2 + 2 * g : ℕ) : ℤ) + 1 - (g : ℤ) at hRR
    omega
  have hlt_rank : Module.finrank Fq (riemannRochSpace Dcod) <
      Module.finrank Fq (Fin s → riemannRochSpace Dm) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hdcod_eq]
    have hmul_ge : (q - g) * (q + g + 1) ≤ s * Module.finrank Fq (riemannRochSpace Dm) :=
      Nat.mul_le_mul hs_ge hdm_ge
    have hstrict : q ^ 2 + g + 1 < (q - g) * (q + g + 1) := by
      zify [hg_lt_q.le]
      change ((q : ℤ) ^ 2 + (g : ℤ) + 1) < ((q : ℤ) - (g : ℤ)) * ((q : ℤ) + (g : ℤ) + 1)
      have hgt_z : ((g : ℤ) + 1) ^ 2 < (q : ℤ) := by exact_mod_cast hq_gt
      nlinarith
    exact lt_of_lt_of_le hstrict hmul_ge
  have hnot_inj : ¬ Function.Injective Φ := fun hinj ↦
    not_le_of_gt hlt_rank (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker_ne : ∃ w : Fin s → riemannRochSpace Dm, w ≠ 0 ∧ Φ w = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    exact hall w hw0 hw
  obtain ⟨w, hw_ne, hΦw⟩ := hker_ne
  have hΦw_val : ∑ j : Fin s, (w j : F) * (v j) ^ q = 0 := congrArg Subtype.val hΦw
  -- Define the auxiliary function `f := ∑ j, w_j ^ q * v_j ∈ L((q m + n) P₀)`.
  let f : F := ∑ j : Fin s, (w j : F) ^ q * v j
  have hf_mem_aux : f ∈ riemannRochSpace Daux := by
    refine sum_mem fun j _ ↦ ?_
    have hwq : (w j : F) ^ q ∈ riemannRochSpace ((q : ℤ) • Dm) :=
      pow_mem_riemannRochSpace_zsmul (w j).property q
    have hmul := mul_mem_riemannRochSpace_add hwq (hv_mem j)
    have hdiv_eq : (q : ℤ) • Dm + Dn = Daux := by
      simp only [Dm, Dn, Daux, smul_smul, ← add_smul]
      congr 1
    rwa [hdiv_eq] at hmul
  -- Step A: `f ≠ 0` because the nonzero summands have pairwise distinct `P₀`-orders mod `q`.
  have hf_ne_zero : f ≠ 0 := by
    let J : Finset (Fin s) := Finset.univ.filter fun j ↦ (w j : F) ≠ 0
    have hJ_ne : J.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hw_ne
      ext j
      by_contra hne0
      have hmem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty j hmem
    have hf_eq_J : f = ∑ j ∈ J, (w j : F) ^ q * v j := by
      simp only [f, J, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (w j : F) = 0
      · simp [hj, zero_pow (by omega : q ≠ 0)]
      · simp [hj]
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
      J.exists_min_image (fun j : Fin s ↦ P₀.ord ((w j : F) ^ q * v j)) hJ_ne
    have hterm_ne (j : Fin s) (hj : j ∈ J) : (w j : F) ^ q * v j ≠ 0 :=
      mul_ne_zero (pow_ne_zero q (Finset.mem_filter.mp hj).2) (hv_ne j)
    rw [hf_eq_J]
    refine P₀.sum_ne_zero_of_forall_ord_lt hj₀_mem (hterm_ne j₀ hj₀_mem)
      fun j hj hjne ↦ ?_
    have hle := hj₀_min j hj
    refine lt_of_le_of_ne hle fun heq ↦ hjne ?_
    have hwj₀ : (w j₀ : F) ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hwj : (w j : F) ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [P₀.ord_mul (pow_ne_zero q hwj₀) (hv_ne j₀), P₀.ord_pow,
      P₀.ord_mul (pow_ne_zero q hwj) (hv_ne j), P₀.ord_pow] at heq
    have hdvd : (q : ℤ) ∣ P₀.ord (v j) - P₀.ord (v j₀) := by
      refine ⟨P₀.ord (w j₀ : F) - P₀.ord (w j : F), ?_⟩
      linarith
    have hord_j := hv_ord j
    have hord_j₀ := hv_ord j₀
    have habs : |P₀.ord (v j) - P₀.ord (v j₀)| < (q : ℤ) := by
      rw [abs_lt]; omega
    have hdiff0 : P₀.ord (v j) - P₀.ord (v j₀) = 0 := by
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hge := Int.le_of_dvd (by omega : 0 < -(P₀.ord (v j) - P₀.ord (v j₀)))
          (dvd_neg.mpr hdvd)
        omega
      · have hge := Int.le_of_dvd hgt hdvd
        omega
    exact hv_inj (sub_eq_zero.mp hdiff0)
  -- Step B: `f ^ q = ∑ j, ((w j) ^ (q ^ 2) - w j) * (v j) ^ q`, so `1 ≤ P.ord f` at every
  -- degree-1 place `P ≠ P₀`.
  have hfq_eq : f ^ q = ∑ j : Fin s, ((w j : F) ^ (q ^ 2) - (w j : F)) * (v j) ^ q := by
    have hpow : f ^ q = ∑ j : Fin s, ((w j : F) ^ q * v j) ^ q := by
      change (∑ j : Fin s, (w j : F) ^ q * v j) ^ q = _
      rw [hq_eq_pow]
      exact map_sum (iterateFrobenius F p a)
        (fun j : Fin s ↦ (w j : F) ^ (p ^ a) * v j) Finset.univ
    calc f ^ q = ∑ j : Fin s, ((w j : F) ^ q * v j) ^ q := hpow
      _ = ∑ j : Fin s, (w j : F) ^ (q ^ 2) * (v j) ^ q := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← pow_mul, sq]
      _ = (∑ j : Fin s, (w j : F) ^ (q ^ 2) * (v j) ^ q) -
            (∑ j : Fin s, (w j : F) * (v j) ^ q) := by rw [hΦw_val, sub_zero]
      _ = ∑ j : Fin s, ((w j : F) ^ (q ^ 2) - (w j : F)) * (v j) ^ q := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
  have hord_pos_at (P : Place Fq F) (hP_deg : P.degree = 1) (hP_ne : P ≠ P₀) :
      1 ≤ P.ord f := by
    have hw_int (j : Fin s) : (w j : F) ∈ P.integers := by
      by_cases h0 : (w j : F) = 0
      · rw [h0]; exact zero_mem _
      · exact P.mem_integers_iff_ord_nonneg.mpr
          (((mem_riemannRochSpace_zsmul_ofPoint_iff h0).mp (w j).property).2 P hP_ne)
    have hv_int (j : Fin s) : v j ∈ P.integers :=
      P.mem_integers_iff_ord_nonneg.mpr
        (((mem_riemannRochSpace_zsmul_ofPoint_iff (hv_ne j)).mp (hv_mem j)).2 P hP_ne)
    have hf_int : f ∈ P.integers :=
      P.mem_integers_iff_ord_nonneg.mpr
        (((mem_riemannRochSpace_zsmul_ofPoint_iff hf_ne_zero).mp hf_mem_aux).2 P hP_ne)
    let _ : Fintype P.ResidueField :=
      Fintype.ofEquiv Fq (P.residueFieldEquivOfDegreeEqOne hP_deg).toEquiv
    have hcard_res : Fintype.card P.ResidueField = q ^ 2 := by
      rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (P.residueFieldEquivOfDegreeEqOne hP_deg).symm.toEquiv, hq_card]
    let f_int : P.integers := ⟨f, hf_int⟩
    have hres_fq : IsLocalRing.residue P.integers (f_int ^ q) = 0 := by
      have hsub_eq : f_int ^ q =
          ∑ j : Fin s,
            ((⟨(w j : F), hw_int j⟩ : P.integers) ^ (q ^ 2) - ⟨(w j : F), hw_int j⟩) *
              (⟨v j, hv_int j⟩ : P.integers) ^ q := by
        apply Subtype.ext
        change P.integers.subtype (f_int ^ q) =
          P.integers.subtype (∑ j : Fin s,
            ((⟨(w j : F), hw_int j⟩ : P.integers) ^ (q ^ 2) - ⟨(w j : F), hw_int j⟩) *
              (⟨v j, hv_int j⟩ : P.integers) ^ q)
        simp only [map_sum, map_mul, map_sub, map_pow]
        exact hfq_eq
      rw [hsub_eq, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_mul, map_sub, map_pow, ← hcard_res, FiniteField.pow_card, sub_self, zero_mul]
    rw [map_pow] at hres_fq
    have hres_f : IsLocalRing.residue P.integers f_int = 0 := eq_zero_of_pow_eq_zero hres_fq
    have hord_pos : 0 < P.ord f :=
      (P.residue_eq_zero_iff_ord_pos (f := f_int) hf_ne_zero).mp hres_f
    omega
  -- Step C: `f ∈ L((q m + n) P₀ - ∑_{P ∈ A} P)`, so `|A| ≤ q m + n`.
  have hS1_fin : S1.Finite := (Place.finite_setOf_degree_le hF 1).subset fun P hP ↦ le_of_eq hP
  let A : Finset (Place Fq F) := (hS1_fin.toFinset).erase P₀
  have hmem_A (P : Place Fq F) : P ∈ A ↔ P.degree = 1 ∧ P ≠ P₀ := by
    simp only [A, Finset.mem_erase, Set.Finite.mem_toFinset, S1, Set.mem_ofPred_eq, and_comm]
  let Dfinal : Divisor Fq F := Daux - ∑ P ∈ A, WeilDivisor.ofPoint P
  have hf_mem_final : f ∈ riemannRochSpace Dfinal := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne_zero]
    intro Q
    have hQ_aux := (mem_riemannRochSpace_iff_neg_le_ord hf_ne_zero).mp hf_mem_aux Q
    have hcoeff : Dfinal.coeff Q = Daux.coeff Q - if Q ∈ A then 1 else 0 := by
      simp [Dfinal, WeilDivisor.coeff_sub, WeilDivisor.coeff_sum_ofPoint]
    rw [hcoeff]
    by_cases hQA : Q ∈ A
    · obtain ⟨hQdeg, hQne⟩ := (hmem_A Q).mp hQA
      have hDauxQ : Daux.coeff Q = 0 := by
        simp [Daux, WeilDivisor.coeff_ofPoint_of_ne hQne]
      have hordQ := hord_pos_at Q hQdeg hQne
      simp only [hQA, ↓reduceIte, hDauxQ, zero_sub, neg_neg]
      exact hordQ
    · simp only [hQA, ↓reduceIte, sub_zero]
      exact hQ_aux
  have hdeg_nonneg : 0 ≤ Divisor.degree Dfinal := by
    have hnonneg : 0 ≤ Divisor.principal hF (Units.mk0 f hf_ne_zero) + Dfinal := by
      rw [WeilDivisor.le_iff]
      intro Q
      have hQ := (mem_riemannRochSpace_iff_neg_le_ord hf_ne_zero).mp hf_mem_final Q
      simp only [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal,
        Units.val_mk0]
      omega
    have hdeg := Divisor.degree_nonneg hnonneg
    rwa [map_add, Divisor.degree_principal, zero_add] at hdeg
  have hdeg_final : Divisor.degree Dfinal = ((q * m + n : ℕ) : ℤ) - (A.card : ℤ) := by
    rw [map_sub, show Divisor.degree Daux = ((q * m + n : ℕ) : ℤ) by
      simp [Daux, Divisor.degree_ofPoint, hP₀_deg]]
    congr 1
    rw [map_sum]
    have hsum1 : ∑ P ∈ A, Divisor.degree (WeilDivisor.ofPoint P) = ∑ _P ∈ A, (1 : ℤ) :=
      Finset.sum_congr rfl fun P hP ↦ by
        rw [Divisor.degree_ofPoint, ((hmem_A P).mp hP).1, Nat.cast_one]
    rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hA_le : A.card ≤ q * m + n := by omega
  have hS1_card : S1.ncard = A.card + 1 := by
    rw [Set.ncard_eq_toFinset_card S1 hS1_fin]
    have hmemP₀ : P₀ ∈ hS1_fin.toFinset := hS1_fin.mem_toFinset.mpr hP₀
    exact (Finset.card_erase_add_one hmemP₀).symm
  have hbound : q * m + n + 1 = q ^ 2 + (2 * g + 1) * q := by
    have hn1 : n + 1 = q := Nat.sub_add_cancel (by omega)
    have hqm : q * m = q ^ 2 + 2 * g * q := by
      dsimp only [m]
      rw [mul_add, sq]
      ring
    linarith
  change S1.ncard ≤ q ^ 2 + (2 * g + 1) * q
  omega

end Bombieri

end TauCeti.FunctionField
