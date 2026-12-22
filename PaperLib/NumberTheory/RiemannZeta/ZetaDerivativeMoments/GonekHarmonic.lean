/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.GonekSieve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Dist

/-!
# Dyadic Prime-Power Harmonic Sum Bound for the Gonek–Landau Explicit Formula

This module establishes the dyadic prime-power harmonic sum bound
`∑ Λ(n) / |x - n| ≤ C * log(2x) * log log(3x)` over `x / 2 < n < 2 * x` with `|x - n| > 1`
under standard Lean axioms, combining the short-interval weak Brun–Titchmarsh prime bound from
`GonekSieve` with elementary spacing bounds for higher prime powers.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.exists_sum_vonMangoldt_div_abs_sub_le`: dyadic harmonic sum
  bound for `Λ(n) / |x - n|` on `(x / 2, 2 * x)` away from `|x - n| ≤ 1`.

## References

* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, Contemporary Mathematics **143** (1993), 395–413, Theorem 1.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Real Filter Set Finset
open scoped ArithmeticFunction

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 2: Dyadic Prime-Power Harmonic Sum Bound on `(x / 2, 2 * x)` -/

private lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hun : ∑ a ∈ t i ∪ s.biUnion t, f a + ∑ a ∈ t i ∩ s.biUnion t, f a =
        ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := Finset.sum_union_inter
    have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
    linarith

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [inv_div] at h1
      have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    linarith

private lemma real_pow_sub_ge {a b : ℝ} {r : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    |a - b| * (r : ℝ) * (min a b) ^ (r - 1) ≤ |a ^ r - b ^ r| := by
  have hgeom : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      (v - u) * (r : ℝ) * u ^ (r - 1) ≤ v ^ r - u ^ r := by
    intro u v hu huv
    rw [geom_sum₂_mul v u r |> fun h ↦ h.symm]
    have hsum : (r : ℝ) * u ^ (r - 1) ≤ ∑ i ∈ Finset.range r, v ^ i * u ^ (r - 1 - i) := by
      calc (r : ℝ) * u ^ (r - 1)
          = ∑ _i ∈ Finset.range r, u ^ (r - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range r, v ^ i * u ^ (r - 1 - i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hir : i ≤ r - 1 := by have := Finset.mem_range.mp hi; omega
            calc u ^ (r - 1) = u ^ i * u ^ (r - 1 - i) := by
                  rw [← pow_add, Nat.add_sub_cancel' hir]
              _ ≤ v ^ i * u ^ (r - 1 - i) := by gcongr
    have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr huv)
    linarith
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_sub_comm a b, abs_sub_comm (a ^ r) (b ^ r),
      abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab r))]
    exact hgeom a b ha hab
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba r))]
    exact hgeom b a hb hba

private lemma harmonic_scale_bound {x : ℝ} (hx2 : 2 ≤ x) :
    ∑ k ∈ Finset.Icc 1 (Nat.log 2 (2 * ⌊x⌋₊ + 1) + 1), (1 : ℝ) / (k : ℝ) ≤
      (1 + 2 / Real.log 2) + Real.log (Real.log (3 * x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M : ℕ := Nat.log 2 (2 * ⌊x⌋₊ + 1) + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_le : (M : ℝ) ≤ (2 / Real.log 2) * Real.log (3 * x) := by
    have hpow : (2 : ℕ) ^ (Nat.log 2 (2 * ⌊x⌋₊ + 1)) ≤ 2 * ⌊x⌋₊ + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ (Nat.log 2 (2 * ⌊x⌋₊ + 1)) ≤ 3 * x := by
      have h1 : ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * x := by
        push_cast; linarith [Nat.floor_le hx_pos.le]
      exact (by exact_mod_cast hpow : (2 : ℝ) ^ (Nat.log 2 (2 * ⌊x⌋₊ + 1)) ≤ _).trans h1
    have hlog_le : (Nat.log 2 (2 * ⌊x⌋₊ + 1) : ℝ) * Real.log 2 ≤ Real.log (3 * x) := by
      have := Real.log_le_log (by positivity) hpow_r
      rwa [Real.log_pow] at this
    have h1_le_log3x : (1 : ℝ) ≤ Real.log (3 * x) := by
      have h : Real.exp 1 ≤ 3 * x := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h
    have h1_le_div : (1 : ℝ) ≤ Real.log (3 * x) / Real.log 2 := by
      have : Real.log 2 ≤ 1 := by
        have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h
      exact (one_le_div hlog2_pos).mpr (this.trans h1_le_log3x)
    have hM_cast : (M : ℝ) = (Nat.log 2 (2 * ⌊x⌋₊ + 1) : ℝ) + 1 := by push_cast [M]; ring
    rw [hM_cast]
    have hdiv : (Nat.log 2 (2 * ⌊x⌋₊ + 1) : ℝ) ≤ Real.log (3 * x) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_le
    linarith [show (2 / Real.log 2) * Real.log (3 * x) =
      2 * (Real.log (3 * x) / Real.log 2) by ring]
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (2 / Real.log 2) + Real.log (Real.log (3 * x)) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (M : ℝ)) hM_le
    rw [Real.log_mul (by positivity) (Real.log_pos (by linarith)).ne'] at h1
    exact h1
  have hlog2log2_le : Real.log (2 / Real.log 2) ≤ 2 / Real.log 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / Real.log 2 by positivity)]
  linarith [harmonic_le_one_add_log M hM1, hlogM_le, hlog2log2_le]

private lemma primes_harmonic_sum_le {C_BT : ℝ} (hC_BT : 0 < C_BT)
    (hBT : ∀ a L : ℕ, 2 ≤ L →
      (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤ C_BT * (L : ℝ) / Real.log (L : ℝ))
    {x : ℝ} (hx2 : 2 ≤ x) :
    ∑ p ∈ ((Finset.Icc (1 : ℕ) (2 * ⌊x⌋₊ + 1)).filter
        (fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ 1 < |x - (n : ℝ)|)).filter Nat.Prime,
      Λ p / |x - (p : ℝ)| ≤
      ((5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) / Real.log (Real.log 6) +
        8 * C_BT / Real.log 2) * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hll6_pos : 0 < Real.log (Real.log 6) :=
    Real.log_pos (by
      have h : Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h)
  have hll3x_ge : Real.log (Real.log 6) ≤ Real.log (Real.log (3 * x)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  have h1_le_ll : (1 : ℝ) ≤ Real.log (Real.log (3 * x)) / Real.log (Real.log 6) :=
    (one_le_div hll6_pos).mpr hll3x_ge
  set K_p : ℝ := (5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) / Real.log (Real.log 6) +
      8 * C_BT / Real.log 2
  set S := (Finset.Icc (1 : ℕ) (2 * ⌊x⌋₊ + 1)).filter
    (fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ 1 < |x - (n : ℝ)|)
  set M : ℕ := Nat.log 2 (2 * ⌊x⌋₊ + 1) + 1
  have hharmM : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤
      (1 + 2 / Real.log 2) + Real.log (Real.log (3 * x)) := harmonic_scale_bound hx2
  change ∑ p ∈ S.filter Nat.Prime, Λ p / |x - (p : ℝ)| ≤
      K_p * Real.log (2 * x) * Real.log (Real.log (3 * x))
  set Sp := S.filter Nat.Prime
  rw [← Finset.sum_filter_add_sum_filter_not Sp (fun p : ℕ ↦ |x - (p : ℝ)| ≤ 2)]
  -- Sub-part 1a: `1 < |x - p| ≤ 2`: at most 5 integers in `[⌊x⌋₊ - 2, ⌊x⌋₊ + 2]`.
  have h1a : ∑ p ∈ Sp.filter (fun p : ℕ ↦ |x - (p : ℝ)| ≤ 2), Λ p / |x - (p : ℝ)| ≤
      5 * Real.log (2 * x) := by
    have hsub : Sp.filter (fun p : ℕ ↦ |x - (p : ℝ)| ≤ 2) ⊆
        Finset.Icc (⌊x⌋₊ - 2) (⌊x⌋₊ + 2) := by
      intro p hp
      obtain ⟨hpS, hp2⟩ := Finset.mem_filter.mp hp
      have hfl := Nat.floor_le hx_pos.le
      have hlt := Nat.lt_floor_add_one x
      have hlo : (⌊x⌋₊ : ℝ) - 2 ≤ (p : ℝ) := by linarith [(abs_le.mp hp2).2]
      have hhi : (p : ℝ) < (⌊x⌋₊ : ℝ) + 3 := by linarith [(abs_le.mp hp2).1]
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_cases h2 : 2 ≤ ⌊x⌋₊
        · have : ((⌊x⌋₊ - 2 : ℕ) : ℝ) ≤ (p : ℝ) := by rw [Nat.cast_sub h2]; push_cast; linarith
          exact_mod_cast this
        · omega
      · have : p < ⌊x⌋₊ + 3 := by
          exact_mod_cast (by push_cast; linarith : (p : ℝ) < ((⌊x⌋₊ + 3 : ℕ) : ℝ))
        omega
    have hcard : (Sp.filter (fun p : ℕ ↦ |x - (p : ℝ)| ≤ 2)).card ≤ 5 := by
      calc _ ≤ (Finset.Icc (⌊x⌋₊ - 2) (⌊x⌋₊ + 2)).card := Finset.card_le_card hsub
        _ = ⌊x⌋₊ + 2 + 1 - (⌊x⌋₊ - 2) := Nat.card_Icc _ _
        _ ≤ 5 := by omega
    calc ∑ p ∈ Sp.filter (fun p : ℕ ↦ |x - (p : ℝ)| ≤ 2), Λ p / |x - (p : ℝ)|
        ≤ ∑ _p ∈ Sp.filter (fun p : ℕ ↦ |x - (p : ℝ)| ≤ 2), Real.log (2 * x) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          obtain ⟨_, _, hlt2x, hgt1⟩ := Finset.mem_filter.mp hpS
          have hΛ : Λ p ≤ Real.log (2 * x) :=
            ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
              (Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).1) hlt2x.le)
          exact (div_le_self ArithmeticFunction.vonMangoldt_nonneg hgt1.le).trans hΛ
      _ = ((Sp.filter (fun p : ℕ ↦ |x - (p : ℝ)| ≤ 2)).card : ℝ) * Real.log (2 * x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * Real.log (2 * x) := by gcongr; exact_mod_cast hcard
  -- Sub-part 1b: `|x - p| > 2`, covered by dyadic shells `2^k < |x - p| ≤ 2^(k+1)`.
  have h1b : ∑ p ∈ Sp.filter (fun p : ℕ ↦ ¬ |x - (p : ℝ)| ≤ 2), Λ p / |x - (p : ℝ)| ≤
      (8 * C_BT / Real.log 2) * Real.log (2 * x) *
        ((1 + 2 / Real.log 2) + Real.log (Real.log (3 * x))) := by
    set Sp2 := Sp.filter (fun p : ℕ ↦ ¬ |x - (p : ℝ)| ≤ 2)
    -- Each `p ∈ Sp2` lies in shell `k ∈ Icc 1 M` where `2^k < |x - p| ≤ 2^(k+1)`.
    have hcover : Sp2 ⊆ (Finset.Icc 1 M).biUnion fun k ↦
        Sp2.filter (fun p : ℕ ↦
          (2 : ℝ) ^ k < |x - (p : ℝ)| ∧ |x - (p : ℝ)| ≤ (2 : ℝ) ^ (k + 1)) := by
      intro p hp
      obtain ⟨hpSp, hgt2⟩ := Finset.mem_filter.mp hp
      push Not at hgt2
      have hpS := (Finset.mem_filter.mp hpSp).1
      obtain ⟨hpIcc, hgt_half, hlt2x, _⟩ := Finset.mem_filter.mp hpS
      have habs_lt : |x - (p : ℝ)| < x := by
        rw [abs_lt]; constructor <;> linarith
      set k : ℕ := Nat.log 2 ⌊|x - (p : ℝ)|⌋₊
      have hfl_ge2 : 2 ≤ ⌊|x - (p : ℝ)|⌋₊ := Nat.le_floor hgt2.le
      have hk1 : 1 ≤ k := by
        have := Nat.log_mono_right (b := 2) hfl_ge2
        have hlog22 : Nat.log 2 2 = 1 := by decide
        omega
      have hkM : k ≤ M := by
        have hfl_le : ⌊|x - (p : ℝ)|⌋₊ ≤ 2 * ⌊x⌋₊ + 1 := by
          have : (⌊|x - (p : ℝ)|⌋₊ : ℝ) ≤ (2 * ⌊x⌋₊ + 1 : ℕ) := by
            calc (⌊|x - (p : ℝ)|⌋₊ : ℝ) ≤ |x - (p : ℝ)| := Nat.floor_le (abs_nonneg _)
              _ ≤ x := habs_lt.le
              _ ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
              _ ≤ ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        exact (Nat.log_mono_right hfl_le).trans (Nat.le_succ _)
      have hpow_lo : (2 : ℝ) ^ k ≤ |x - (p : ℝ)| := by
        have h1 : (2 : ℕ) ^ k ≤ ⌊|x - (p : ℝ)|⌋₊ := Nat.pow_log_le_self 2 (by omega)
        exact (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ _).trans (Nat.floor_le (abs_nonneg _))
      have hpow_hi : |x - (p : ℝ)| < (2 : ℝ) ^ (k + 1) := by
        have h1 : ⌊|x - (p : ℝ)|⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two _
        have h2 : |x - (p : ℝ)| < (⌊|x - (p : ℝ)|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : (⌊|x - (p : ℝ)|⌋₊ : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h3; linarith
      -- Handle `(2 : ℝ) ^ k = |x - p|` by shifting to `k - 1` (`k ≥ 2`), as `|x - p| > 2`.
      by_cases heq : (2 : ℝ) ^ k < |x - (p : ℝ)|
      · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkM⟩,
          Finset.mem_filter.mpr ⟨hp, heq, hpow_hi.le⟩⟩
      · have heq' : |x - (p : ℝ)| = (2 : ℝ) ^ k := le_antisymm (not_lt.mp heq) hpow_lo
        have hk2 : 2 ≤ k := by
          by_contra hklt
          have hk_eq1 : k = 1 := by omega
          rw [hk_eq1, pow_one] at heq'
          linarith
        refine Finset.mem_biUnion.mpr ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
        · rw [heq']; exact pow_lt_pow_right₀ one_lt_two (by omega)
        · rw [heq', Nat.sub_add_cancel (by omega)]
    have hshell : ∀ k ∈ Finset.Icc 1 M,
        ∑ p ∈ Sp2.filter (fun p : ℕ ↦
            (2 : ℝ) ^ k < |x - (p : ℝ)| ∧ |x - (p : ℝ)| ≤ (2 : ℝ) ^ (k + 1)),
          Λ p / |x - (p : ℝ)| ≤
            (8 * C_BT / Real.log 2) * Real.log (2 * x) * ((1 : ℝ) / (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      set Sk := Sp2.filter (fun p : ℕ ↦
        (2 : ℝ) ^ k < |x - (p : ℝ)| ∧ |x - (p : ℝ)| ≤ (2 : ℝ) ^ (k + 1))
      -- Cover `Sk` by two prime intervals of length `L_k := 2^(k+1) + 2 ≤ 4 * 2^k`.
      set Lk : ℕ := 2 ^ (k + 1) + 2
      have hLk2 : 2 ≤ Lk := Nat.le_add_left 2 _
      set I_right := (Finset.Ioc (⌊x⌋₊ + 2 ^ k - 1) (⌊x⌋₊ + 2 ^ k - 1 + Lk)).filter Nat.Prime
      set I_left :=
        (Finset.Ioc (⌊x⌋₊ - 2 ^ (k + 1) - 1) (⌊x⌋₊ - 2 ^ (k + 1) - 1 + Lk)).filter Nat.Prime
      have hSk_sub : Sk ⊆ I_right ∪ I_left := by
        intro p hp
        obtain ⟨hpSp2, hlo, hhi⟩ := Finset.mem_filter.mp hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpSp2).1).2
        have hfl := Nat.floor_le hx_pos.le
        have hlt := Nat.lt_floor_add_one x
        have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        rcases le_or_gt x (p : ℝ) with hxp | hpx
        · refine Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp_prime⟩)
          · rw [abs_of_nonpos (by linarith)] at hlo
            have h1 : ((⌊x⌋₊ + 2 ^ k : ℕ) : ℝ) < (p : ℝ) := by push_cast; linarith
            have h2 : ⌊x⌋₊ + 2 ^ k < p := by exact_mod_cast h1
            omega
          · rw [abs_of_nonpos (by linarith)] at hhi
            have h1 : (p : ℝ) < ((⌊x⌋₊ + 1 + 2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; linarith
            have h2 : p < ⌊x⌋₊ + 1 + 2 ^ (k + 1) := by exact_mod_cast h1
            dsimp only [Lk]; omega
        · refine Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp_prime⟩)
          · rw [abs_of_pos (by linarith)] at hhi
            by_cases hsub : 2 ^ (k + 1) + 1 ≤ ⌊x⌋₊
            · have h1 : (⌊x⌋₊ : ℝ) - ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (p : ℝ) := by push_cast; linarith
              have h2 : ((⌊x⌋₊ - 2 ^ (k + 1) - 1 : ℕ) : ℝ) < (p : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
              exact_mod_cast h2
            · have : ⌊x⌋₊ - 2 ^ (k + 1) - 1 = 0 := by omega
              rw [this]; exact hp_prime.pos
          · rw [abs_of_pos (by linarith)] at hlo
            have h1 : (p : ℝ) < (⌊x⌋₊ : ℝ) + 1 - ((2 ^ k : ℕ) : ℝ) := by push_cast; linarith
            by_cases hsub : 2 ^ (k + 1) + 1 ≤ ⌊x⌋₊
            · have h2 : (p : ℝ) < ((⌊x⌋₊ - 2 ^ (k + 1) - 1 + Lk : ℕ) : ℝ) := by
                have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
                have hle : ⌊x⌋₊ + 1 - 2 ^ k ≤ ⌊x⌋₊ - 2 ^ (k + 1) - 1 + Lk := by
                  dsimp only [Lk]; omega
                have hcast : (⌊x⌋₊ : ℝ) + 1 - ((2 ^ k : ℕ) : ℝ) ≤
                    ((⌊x⌋₊ + 1 - 2 ^ k : ℕ) : ℝ) := by
                  rw [Nat.cast_sub (by omega)]
                  push_cast; linarith
                exact h1.trans_le (hcast.trans (by exact_mod_cast hle))
              exact (Nat.cast_lt.mp h2).le
            · have hle : ⌊x⌋₊ + 1 ≤ Lk := by dsimp only [Lk]; omega
              have hp_lt : p < ⌊x⌋₊ + 1 := by
                have : (p : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
                exact_mod_cast this
              omega
      have hSk_card : (Sk.card : ℝ) ≤ 8 * C_BT * (2 : ℝ) ^ k / ((k : ℝ) * Real.log 2) := by
        have hcu : Sk.card ≤ I_right.card + I_left.card :=
          (Finset.card_le_card hSk_sub).trans (Finset.card_union_le _ _)
        have h1 := hBT (⌊x⌋₊ + 2 ^ k - 1) Lk hLk2
        have h2 := hBT (⌊x⌋₊ - 2 ^ (k + 1) - 1) Lk hLk2
        have hLk_le : (Lk : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
          have : (2 : ℕ) ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
          have : Lk ≤ 4 * 2 ^ k := by dsimp only [Lk]; rw [pow_succ]; omega
          exact_mod_cast this
        have hlogLk_ge : (k : ℝ) * Real.log 2 ≤ Real.log (Lk : ℝ) := by
          have hle : (2 : ℝ) ^ k ≤ (Lk : ℝ) := by
            have : 2 ^ k ≤ Lk := by dsimp only [Lk]; rw [pow_succ]; omega
            exact_mod_cast this
          have := Real.log_le_log (by positivity) hle
          rwa [Real.log_pow] at this
        have hcard_r : (Sk.card : ℝ) ≤ (I_right.card : ℝ) + (I_left.card : ℝ) := by
          exact_mod_cast hcu
        calc (Sk.card : ℝ) ≤ C_BT * (Lk : ℝ) / Real.log (Lk : ℝ) +
              C_BT * (Lk : ℝ) / Real.log (Lk : ℝ) := by linarith
          _ = 2 * C_BT * (Lk : ℝ) / Real.log (Lk : ℝ) := by ring
          _ ≤ 2 * C_BT * (4 * (2 : ℝ) ^ k) / ((k : ℝ) * Real.log 2) :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity) hlogLk_ge
          _ = 8 * C_BT * (2 : ℝ) ^ k / ((k : ℝ) * Real.log 2) := by ring
      calc ∑ p ∈ Sk, Λ p / |x - (p : ℝ)|
          ≤ ∑ _p ∈ Sk, Real.log (2 * x) / (2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨hpSp2, hlo, _⟩ := Finset.mem_filter.mp hp
            have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hpSp2).1).1
            obtain ⟨hpIcc, _, hlt2x, _⟩ := Finset.mem_filter.mp hpS
            have hΛ : Λ p ≤ Real.log (2 * x) :=
              ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
                (Nat.cast_pos.mpr (Finset.mem_Icc.mp hpIcc).1) hlt2x.le)
            exact div_le_div₀ hlog2x_pos.le hΛ (by positivity) hlo.le
        _ = (Sk.card : ℝ) * (Real.log (2 * x) / (2 : ℝ) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * C_BT * (2 : ℝ) ^ k / ((k : ℝ) * Real.log 2)) *
              (Real.log (2 * x) / (2 : ℝ) ^ k) := by gcongr
        _ = (8 * C_BT / Real.log 2) * Real.log (2 * x) * ((1 : ℝ) / (k : ℝ)) := by
            have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2k_ne, hlog2_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]
    calc ∑ p ∈ Sp2, Λ p / |x - (p : ℝ)|
        ≤ ∑ p ∈ (Finset.Icc 1 M).biUnion (fun k ↦
            Sp2.filter (fun p : ℕ ↦
              (2 : ℝ) ^ k < |x - (p : ℝ)| ∧ |x - (p : ℝ)| ≤ (2 : ℝ) ^ (k + 1))),
            Λ p / |x - (p : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover
            (fun _ _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
      _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ Sp2.filter
            (fun p : ℕ ↦ (2 : ℝ) ^ k < |x - (p : ℝ)| ∧ |x - (p : ℝ)| ≤ (2 : ℝ) ^ (k + 1)),
            Λ p / |x - (p : ℝ)| :=
          sum_biUnion_le (f := fun p ↦ Λ p / |x - (p : ℝ)|)
            (fun _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
      _ ≤ ∑ k ∈ Finset.Icc 1 M,
            (8 * C_BT / Real.log 2) * Real.log (2 * x) * ((1 : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum hshell
      _ = (8 * C_BT / Real.log 2) * Real.log (2 * x) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (8 * C_BT / Real.log 2) * Real.log (2 * x) *
            ((1 + 2 / Real.log 2) + Real.log (Real.log (3 * x))) := by gcongr
  have hconst : (5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) * Real.log (2 * x) ≤
      ((5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) / Real.log (Real.log 6)) *
        Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
    calc (5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) * Real.log (2 * x)
        = (5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) * Real.log (2 * x) * 1 := by ring
      _ ≤ (5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) * Real.log (2 * x) *
            (Real.log (Real.log (3 * x)) / Real.log (Real.log 6)) := by gcongr
      _ = _ := by ring
  have hsum_eq :
      5 * Real.log (2 * x) +
        8 * C_BT / Real.log 2 * Real.log (2 * x) *
          (1 + 2 / Real.log 2 + Real.log (Real.log (3 * x))) =
      (5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) * Real.log (2 * x) +
        (8 * C_BT / Real.log 2) * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by ring
  have hKp_eq : K_p * Real.log (2 * x) * Real.log (Real.log (3 * x)) =
      ((5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) / Real.log (Real.log 6)) *
        Real.log (2 * x) * Real.log (Real.log (3 * x)) +
      (8 * C_BT / Real.log 2) * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
    dsimp only [K_p]; ring
  linarith

private lemma higher_powers_harmonic_sum_le {x : ℝ} (hx2 : 2 ≤ x) :
    ∑ n ∈ ((Finset.Icc (1 : ℕ) (2 * ⌊x⌋₊ + 1)).filter
        (fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ 1 < |x - (n : ℝ)|)).filter
        (fun n ↦ ¬ n.Prime),
      Λ n / |x - (n : ℝ)| ≤
      ((3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) / Real.log (Real.log 6) + 3) *
        Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hll6_pos : 0 < Real.log (Real.log 6) :=
    Real.log_pos (by
      have h : Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h)
  have hll3x_ge : Real.log (Real.log 6) ≤ Real.log (Real.log (3 * x)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  have h1_le_ll : (1 : ℝ) ≤ Real.log (Real.log (3 * x)) / Real.log (Real.log 6) :=
    (one_le_div hll6_pos).mpr hll3x_ge
  set K_h : ℝ := (3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) / Real.log (Real.log 6) + 3
  set S := (Finset.Icc (1 : ℕ) (2 * ⌊x⌋₊ + 1)).filter
    (fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ 1 < |x - (n : ℝ)|)
  set M : ℕ := Nat.log 2 (2 * ⌊x⌋₊ + 1) + 1
  have hharmM : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤
      (1 + 2 / Real.log 2) + Real.log (Real.log (3 * x)) := harmonic_scale_bound hx2
  change ∑ n ∈ S.filter (fun n ↦ ¬ n.Prime), Λ n / |x - (n : ℝ)| ≤
      K_h * Real.log (2 * x) * Real.log (Real.log (3 * x))
  set Sh := S.filter (fun n ↦ ¬ n.Prime)
  -- Every `n ∈ Sh` with `Λ n ≠ 0` is `p ^ r` for some prime `p` and `2 ≤ r ≤ M`.
  have hcover : Sh.filter (fun n ↦ Λ n ≠ 0) ⊆
      (Finset.Icc 2 M).biUnion fun r ↦
        ((Finset.Icc 2 (2 * ⌊x⌋₊ + 1)).filter (fun m ↦ m ^ r ∈ Sh)).image (· ^ r) := by
    intro n hn
    obtain ⟨hnSh, hΛ⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnS, hnotp⟩ := Finset.mem_filter.mp hnSh
    obtain ⟨p, r, hp, hr, rfl⟩ :=
      (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hr2 : 2 ≤ r := by
      rcases eq_or_ne r 1 with rfl | hr1
      · exfalso; rw [pow_one] at hnotp; exact hnotp hp
      · omega
    have hpr_le : p ^ r ≤ 2 * ⌊x⌋₊ + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2
    have h2r_le : 2 ^ r ≤ 2 * ⌊x⌋₊ + 1 :=
      (Nat.pow_le_pow_left hp.two_le r).trans hpr_le
    have hrM : r ≤ M := by
      have : r ≤ Nat.log 2 (2 * ⌊x⌋₊ + 1) :=
        (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr h2r_le
      omega
    have hp_le : p ≤ 2 * ⌊x⌋₊ + 1 := (Nat.le_self_pow (by omega) p).trans hpr_le
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr2, hrM⟩,
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hnSh⟩, rfl⟩⟩
  have hsum_eq_filter :
      ∑ n ∈ Sh, Λ n / |x - (n : ℝ)| = ∑ n ∈ Sh.filter (fun n ↦ Λ n ≠ 0), Λ n / |x - (n : ℝ)| := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  -- Bound each fixed exponent `r ∈ Icc 2 M`.
  have hfor_r : ∀ r ∈ Finset.Icc 2 M,
      ∑ n ∈ ((Finset.Icc 2 (2 * ⌊x⌋₊ + 1)).filter (fun m ↦ m ^ r ∈ Sh)).image (· ^ r),
        Λ n / |x - (n : ℝ)| ≤
        3 * Real.log (2 * x) * ((1 : ℝ) / (r : ℝ)) +
          (32 / Real.log 2) * Real.log (2 * x) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    set Am := (Finset.Icc 2 (2 * ⌊x⌋₊ + 1)).filter (fun m ↦ m ^ r ∈ Sh)
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.pow_left_injective (by omega : r ≠ 0) h)]
    -- Bound `Λ (m ^ r) ≤ log (2 * x) / r` for `m ∈ Am`.
    have hΛ_r : ∀ m ∈ Am, Λ (m ^ r) ≤ Real.log (2 * x) / (r : ℝ) := by
      intro m hm
      have hmrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).2).1
      have hlt2x : ((m ^ r : ℕ) : ℝ) < 2 * x := (Finset.mem_filter.mp hmrS).2.2.1
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : r ≠ 0)]
      have h1 : Λ m ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      have h2 : (r : ℝ) * Real.log (m : ℝ) ≤ Real.log (2 * x) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hlt2x.le)
      exact h1.trans ((le_div_iff₀' hr_pos).mpr h2)
    set m₀ : ℕ := Nat.floor (x ^ (1 / (r : ℝ)))
    rw [← Finset.sum_filter_add_sum_filter_not Am (fun m ↦ m₀ ≤ m + 1 ∧ m ≤ m₀ + 1)]
    -- Near `m₀`: at most 3 integers `{m₀ - 1, m₀, m₀ + 1}`, each with `|x - m^r| > 1`.
    have hnear_m :
        ∑ m ∈ Am.filter (fun m ↦ m₀ ≤ m + 1 ∧ m ≤ m₀ + 1), Λ (m ^ r) / |x - ((m ^ r : ℕ) : ℝ)| ≤
          3 * Real.log (2 * x) * ((1 : ℝ) / (r : ℝ)) := by
      have hsub : Am.filter (fun m ↦ m₀ ≤ m + 1 ∧ m ≤ m₀ + 1) ⊆ Finset.Icc (m₀ - 1) (m₀ + 1) := by
        intro m hm; obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have hcard : (Am.filter (fun m ↦ m₀ ≤ m + 1 ∧ m ≤ m₀ + 1)).card ≤ 3 := by
        calc _ ≤ (Finset.Icc (m₀ - 1) (m₀ + 1)).card := Finset.card_le_card hsub
          _ = m₀ + 1 + 1 - (m₀ - 1) := Nat.card_Icc _ _
          _ ≤ 3 := by omega
      calc ∑ m ∈ Am.filter (fun m ↦ m₀ ≤ m + 1 ∧ m ≤ m₀ + 1),
            Λ (m ^ r) / |x - ((m ^ r : ℕ) : ℝ)|
          ≤ ∑ _m ∈ Am.filter (fun m ↦ m₀ ≤ m + 1 ∧ m ≤ m₀ + 1),
              Real.log (2 * x) / (r : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmAm := (Finset.mem_filter.mp hm).1
            have hgt1 : 1 < |x - ((m ^ r : ℕ) : ℝ)| :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmAm).2).1).2.2.2
            exact (div_le_self ArithmeticFunction.vonMangoldt_nonneg hgt1.le).trans (hΛ_r m hmAm)
        _ = ((Am.filter (fun m ↦ m₀ ≤ m + 1 ∧ m ≤ m₀ + 1)).card : ℝ) *
              (Real.log (2 * x) / (r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (Real.log (2 * x) / (r : ℝ)) := by gcongr; exact_mod_cast hcard
        _ = 3 * Real.log (2 * x) * ((1 : ℝ) / (r : ℝ)) := by ring
    -- Far from `m₀`: `|m - m₀| ≥ 2`, so `|x - m^r| ≥ (d / 2) * r * √(x / 2)`.
    have hfar_m :
        ∑ m ∈ Am.filter (fun m ↦ ¬ (m₀ ≤ m + 1 ∧ m ≤ m₀ + 1)),
          Λ (m ^ r) / |x - ((m ^ r : ℕ) : ℝ)| ≤
          (32 / Real.log 2) * Real.log (2 * x) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
      set Af := Am.filter (fun m ↦ ¬ (m₀ ≤ m + 1 ∧ m ≤ m₀ + 1))
      have hsqrt_pos : 0 < Real.sqrt (x / 2) := Real.sqrt_pos.mpr (by linarith)
      have hterm : ∀ m ∈ Af,
          Λ (m ^ r) / |x - ((m ^ r : ℕ) : ℝ)| ≤
            (2 * Real.log (2 * x) / ((r : ℝ) ^ 2 * Real.sqrt (x / 2))) *
              ((1 : ℝ) / (Nat.dist m m₀ : ℝ)) := by
        intro m hm
        obtain ⟨hmAm, hfar⟩ := Finset.mem_filter.mp hm
        have hdist2 : 2 ≤ Nat.dist m m₀ := by
          simp only [Nat.dist]; omega
        have hdist_pos : (0 : ℝ) < (Nat.dist m m₀ : ℝ) := by positivity
        have hdiff_m : (Nat.dist m m₀ : ℝ) / 2 ≤ |(m : ℝ) - x ^ (1 / (r : ℝ))| := by
          have hfl := Nat.floor_le (Real.rpow_nonneg hx_pos.le (1 / (r : ℝ)))
          have hlt := Nat.lt_floor_add_one (x ^ (1 / (r : ℝ)))
          rcases le_or_gt m m₀ with hle | hgt
          · have hdeq : Nat.dist m m₀ = m₀ - m := by simp [Nat.dist, Nat.sub_eq_zero_of_le hle]
            have hle_r : (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hle
            have hm_le_xr : (m : ℝ) ≤ x ^ (1 / (r : ℝ)) := hle_r.trans hfl
            rw [hdeq, Nat.cast_sub hle, abs_of_nonpos (by linarith)]
            have hd2 : (2 : ℝ) ≤ (m₀ : ℝ) - (m : ℝ) := by
              have : 2 ≤ m₀ - m := hdeq ▸ hdist2
              rw [← Nat.cast_sub hle]; exact_mod_cast this
            linarith
          · have hdeq : Nat.dist m m₀ = m - m₀ := by
              simp [Nat.dist, Nat.sub_eq_zero_of_le hgt.le]
            have hgt_r : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
            have hxr_lt_m : x ^ (1 / (r : ℝ)) < (m : ℝ) := hlt.trans_le hgt_r
            rw [hdeq, Nat.cast_sub hgt.le, abs_of_pos (by linarith)]
            have hd2 : (2 : ℝ) ≤ (m : ℝ) - (m₀ : ℝ) := by
              have : 2 ≤ m - m₀ := hdeq ▸ hdist2
              rw [← Nat.cast_sub hgt.le]; exact_mod_cast this
            linarith
        have hmrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hmAm).2).1
        have hgt_half : x / 2 < ((m ^ r : ℕ) : ℝ) := (Finset.mem_filter.mp hmrS).2.1
        have hmin_ge : (x / 2) ^ (1 / (r : ℝ)) ≤ min (m : ℝ) (x ^ (1 / (r : ℝ))) := by
          refine le_min ?_ (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))
          have hpow_le : ((x / 2) ^ (1 / (r : ℝ))) ^ r ≤ (m : ℝ) ^ r := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
              one_div_mul_cancel hr_pos.ne', Real.rpow_one]
            exact_mod_cast hgt_half.le
          exact le_of_pow_le_pow_left₀ (by omega : r ≠ 0) (Nat.cast_nonneg m) hpow_le
        have hmin_pow : Real.sqrt (x / 2) ≤ (min (m : ℝ) (x ^ (1 / (r : ℝ)))) ^ (r - 1) := by
          have hx2_ge1 : (1 : ℝ) ≤ x / 2 := by linarith
          calc Real.sqrt (x / 2) = (x / 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
            _ ≤ (x / 2) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) := by
                refine Real.rpow_le_rpow_of_exponent_le hx2_ge1 ?_
                rw [div_le_div_iff₀ (by norm_num) hr_pos, Nat.cast_sub (by omega : 1 ≤ r)]
                have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
                push_cast; linarith
            _ = ((x / 2) ^ (1 / (r : ℝ))) ^ (r - 1) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
            _ ≤ (min (m : ℝ) (x ^ (1 / (r : ℝ)))) ^ (r - 1) :=
                pow_le_pow_left₀ (by positivity) hmin_ge _
        have hpow_diff :
            (Nat.dist m m₀ : ℝ) / 2 * (r : ℝ) * Real.sqrt (x / 2) ≤ |x - ((m ^ r : ℕ) : ℝ)| := by
          have hxr : (x ^ (1 / (r : ℝ))) ^ r = x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
              one_div_mul_cancel hr_pos.ne', Real.rpow_one]
          have h1 := real_pow_sub_ge (Nat.cast_nonneg m)
            (Real.rpow_nonneg hx_pos.le (1 / (r : ℝ))) (by omega : 1 ≤ r)
          rw [hxr, abs_sub_comm ((m : ℝ) ^ r) x] at h1
          have hcast_mr : ((m ^ r : ℕ) : ℝ) = (m : ℝ) ^ r := by push_cast; rfl
          rw [hcast_mr]
          calc (Nat.dist m m₀ : ℝ) / 2 * (r : ℝ) * Real.sqrt (x / 2)
              ≤ |(m : ℝ) - x ^ (1 / (r : ℝ))| * (r : ℝ) *
                  (min (m : ℝ) (x ^ (1 / (r : ℝ)))) ^ (r - 1) := by gcongr
            _ ≤ |x - (m : ℝ) ^ r| := h1
        calc Λ (m ^ r) / |x - ((m ^ r : ℕ) : ℝ)|
            ≤ (Real.log (2 * x) / (r : ℝ)) /
                ((Nat.dist m m₀ : ℝ) / 2 * (r : ℝ) * Real.sqrt (x / 2)) :=
              div_le_div₀ (by positivity) (hΛ_r m hmAm) (by positivity) hpow_diff
          _ = (2 * Real.log (2 * x) / ((r : ℝ) ^ 2 * Real.sqrt (x / 2))) *
                ((1 : ℝ) / (Nat.dist m m₀ : ℝ)) := by
              field_simp [hr_pos.ne', hsqrt_pos.ne', hdist_pos.ne']
      -- Split `Af` into `m < m₀` and `m > m₀`; inject into `Icc 1 (2 * ⌊x⌋₊ + 1)`.
      set N_max : ℕ := 2 * ⌊x⌋₊ + 1
      have hsum_dist :
          ∑ m ∈ Af, (1 : ℝ) / (Nat.dist m m₀ : ℝ) ≤ 2 * (1 + Real.log (N_max : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Af (· < m₀)]
        have hleft : ∑ m ∈ Af.filter (· < m₀), (1 : ℝ) / (Nat.dist m m₀ : ℝ) ≤
            ∑ d ∈ Finset.Icc 1 N_max, (1 : ℝ) / (d : ℝ) := by
          have hinj : Set.InjOn (fun m ↦ Nat.dist m m₀) (Af.filter (· < m₀) : Set ℕ) := by
            intro m₁ hm₁ m₂ hm₂ heq
            have h1 := (Finset.mem_filter.mp hm₁).2; have h2 := (Finset.mem_filter.mp hm₂).2
            simp only [Nat.dist, Nat.sub_eq_zero_of_le h1.le, Nat.sub_eq_zero_of_le h2.le,
              zero_add] at heq
            omega
          have hmaps : ∀ m ∈ Af.filter (· < m₀), Nat.dist m m₀ ∈ Finset.Icc 1 N_max := by
            intro m hm
            have hlt := (Finset.mem_filter.mp hm).2
            have hm₀_le : m₀ ≤ N_max := by
              have h1 : x ^ (1 / (r : ℝ)) ≤ x := by
                calc x ^ (1 / (r : ℝ)) ≤ x ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by linarith)
                        ((div_le_one hr_pos).mpr (by exact_mod_cast (by omega : 1 ≤ r)))
                  _ = x := Real.rpow_one x
              have h2 : m₀ ≤ ⌊x⌋₊ := Nat.floor_mono h1
              dsimp only [N_max]; omega
            refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
            · simp only [Nat.dist, Nat.sub_eq_zero_of_le hlt.le, zero_add]; omega
            · simp only [Nat.dist, Nat.sub_eq_zero_of_le hlt.le, zero_add]; omega
          calc ∑ m ∈ Af.filter (· < m₀), (1 : ℝ) / (Nat.dist m m₀ : ℝ)
              = ∑ d ∈ (Af.filter (· < m₀)).image (fun m ↦ Nat.dist m m₀), (1 : ℝ) / (d : ℝ) :=
                (Finset.sum_image (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ))
                  (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
            _ ≤ ∑ d ∈ Finset.Icc 1 N_max, (1 : ℝ) / (d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                  (fun _ _ _ ↦ by positivity)
        have hright : ∑ m ∈ Af.filter (fun m ↦ ¬ m < m₀), (1 : ℝ) / (Nat.dist m m₀ : ℝ) ≤
            ∑ d ∈ Finset.Icc 1 N_max, (1 : ℝ) / (d : ℝ) := by
          have hinj : Set.InjOn (fun m ↦ Nat.dist m m₀)
              (Af.filter (fun m ↦ ¬ m < m₀) : Set ℕ) := by
            intro m₁ hm₁ m₂ hm₂ heq
            have h1 := not_lt.mp (Finset.mem_filter.mp hm₁).2
            have h2 := not_lt.mp (Finset.mem_filter.mp hm₂).2
            simp only [Nat.dist, Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2,
              add_zero] at heq
            omega
          have hmaps : ∀ m ∈ Af.filter (fun m ↦ ¬ m < m₀),
              Nat.dist m m₀ ∈ Finset.Icc 1 N_max := by
            intro m hm
            have hge := not_lt.mp (Finset.mem_filter.mp hm).2
            have hmAf := (Finset.mem_filter.mp hm).1
            have hfar := (Finset.mem_filter.mp hmAf).2
            have hm_le : m ≤ N_max :=
              (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmAf).1).1).2
            refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
            · simp only [Nat.dist, Nat.sub_eq_zero_of_le hge, add_zero]; omega
            · simp only [Nat.dist, Nat.sub_eq_zero_of_le hge, add_zero]; omega
          calc ∑ m ∈ Af.filter (fun m ↦ ¬ m < m₀), (1 : ℝ) / (Nat.dist m m₀ : ℝ)
              = ∑ d ∈ (Af.filter (fun m ↦ ¬ m < m₀)).image (fun m ↦ Nat.dist m m₀),
                  (1 : ℝ) / (d : ℝ) :=
                (Finset.sum_image (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ))
                  (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
            _ ≤ ∑ d ∈ Finset.Icc 1 N_max, (1 : ℝ) / (d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                  (fun _ _ _ ↦ by positivity)
        have hhm := harmonic_le_one_add_log N_max (by dsimp only [N_max]; omega)
        linarith
      -- Bound `(1 + log N_max) / √(x / 2) ≤ 8 / log 2`.
      have hratio : (1 + Real.log (N_max : ℝ)) / Real.sqrt (x / 2) ≤ 8 / Real.log 2 := by
        have hN_le : (N_max : ℝ) ≤ 3 * x := by
          dsimp only [N_max]; push_cast; linarith [Nat.floor_le hx_pos.le]
        have hlogN : Real.log (N_max : ℝ) ≤ Real.log 6 + Real.log (x / 2) := by
          have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (N_max : ℝ)) hN_le
          rw [show 3 * x = 6 * (x / 2) by ring, Real.log_mul (by norm_num) (by linarith)] at h1
          exact h1
        have hlog_sqrt : Real.log (x / 2) ≤ 2 * Real.sqrt (x / 2) := by
          have h1 : Real.log (x / 2) = 2 * Real.log (Real.sqrt (x / 2)) := by
            rw [Real.log_sqrt (by linarith)]; ring
          linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
        have hsqrt_ge1 : 1 ≤ Real.sqrt (x / 2) := by
          rw [Real.one_le_sqrt]; linarith
        have hlog6_le : Real.log 6 ≤ 3 := by
          have h : (6 : ℝ) ≤ Real.exp 3 := by
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h2 : (8 : ℝ) ≤ (Real.exp 1) ^ 3 := by
              calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
                _ ≤ (Real.exp 1) ^ 3 := by gcongr
            rw [← exp_natCast_mul] at h2; norm_num at h2; linarith
          simpa [Real.log_exp] using Real.log_le_log (by norm_num) h
        have hnum : 1 + Real.log (N_max : ℝ) ≤ 6 * Real.sqrt (x / 2) := by linarith
        have h6_le : (6 : ℝ) ≤ 8 / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]; linarith [Real.log_two_lt_d9]
        exact (div_le_iff₀ hsqrt_pos).mpr (by nlinarith)
      calc ∑ m ∈ Af, Λ (m ^ r) / |x - ((m ^ r : ℕ) : ℝ)|
          ≤ ∑ m ∈ Af, (2 * Real.log (2 * x) / ((r : ℝ) ^ 2 * Real.sqrt (x / 2))) *
              ((1 : ℝ) / (Nat.dist m m₀ : ℝ)) := Finset.sum_le_sum hterm
        _ = (2 * Real.log (2 * x) / ((r : ℝ) ^ 2 * Real.sqrt (x / 2))) *
              ∑ m ∈ Af, (1 : ℝ) / (Nat.dist m m₀ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * Real.log (2 * x) / ((r : ℝ) ^ 2 * Real.sqrt (x / 2))) *
              (2 * (1 + Real.log (N_max : ℝ))) := by gcongr
        _ = 4 * Real.log (2 * x) * ((1 + Real.log (N_max : ℝ)) / Real.sqrt (x / 2)) *
              ((1 : ℝ) / (r : ℝ) ^ 2) := by ring
        _ ≤ 4 * Real.log (2 * x) * (8 / Real.log 2) * ((1 : ℝ) / (r : ℝ) ^ 2) := by gcongr
        _ = (32 / Real.log 2) * Real.log (2 * x) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by ring
    linarith
  -- Sum `1 / r^2` over `r ∈ Icc 2 M` is at most `1` (telescoping `1/r^2 ≤ 1/(r-1) - 1/r`).
  have hsum_sq : ∑ r ∈ Finset.Icc 2 M, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 := by
    have htele : ∀ n : ℕ, ∑ r ∈ Finset.Icc 2 n, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 := by
      intro n
      have hstep : ∑ r ∈ Finset.Icc 2 n, (1 : ℝ) / ((r : ℝ) ^ 2) ≤
          ∑ r ∈ Finset.Icc 2 n, ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          linarith
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast
        rw [div_sub_div _ _ hr1_pos.ne' hr_pos.ne', one_mul, mul_one,
          show (r : ℝ) - ((r : ℝ) - 1) = 1 by ring]
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos hr1_pos hr_pos) (by nlinarith)
      refine hstep.trans ?_
      clear hstep
      induction n with
      | zero => simp
      | succ k ihk =>
        rcases lt_or_ge k 1 with hk0 | hk1
        · have hk_eq : k = 0 := by omega
          subst hk_eq; simp
        · have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          -- Prove directly `∑_{r=2}^n (1/(r-1) - 1/r) = 1 - 1/n` for `n ≥ 1`.
          have hexact : ∀ m : ℕ, 1 ≤ m →
              ∑ r ∈ Finset.Icc 2 m, ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) =
                1 - (1 : ℝ) / (m : ℝ) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ j hj ihj =>
              have hIj : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
                ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIj, Finset.sum_insert (by simp), ihj, Nat.add_sub_cancel]
              ring
          rw [hexact (k + 1) (by omega)]
          linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity]
    exact htele M
  have hsum_r : ∑ r ∈ Finset.Icc 2 M, (1 : ℝ) / (r : ℝ) ≤
      (1 + 2 / Real.log 2) + Real.log (Real.log (3 * x)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
      (fun _ _ _ ↦ by positivity)).trans hharmM
  have hmain_h :
      ∑ n ∈ Sh, Λ n / |x - (n : ℝ)| ≤
        3 * Real.log (2 * x) * ((1 + 2 / Real.log 2) + Real.log (Real.log (3 * x))) +
          (32 / Real.log 2) * Real.log (2 * x) := by
    rw [hsum_eq_filter]
    calc ∑ n ∈ Sh.filter (fun n ↦ Λ n ≠ 0), Λ n / |x - (n : ℝ)|
        ≤ ∑ n ∈ (Finset.Icc 2 M).biUnion (fun r ↦
            ((Finset.Icc 2 (2 * ⌊x⌋₊ + 1)).filter (fun m ↦ m ^ r ∈ Sh)).image (· ^ r)),
            Λ n / |x - (n : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover
            (fun _ _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
      _ ≤ ∑ r ∈ Finset.Icc 2 M,
            ∑ n ∈ ((Finset.Icc 2 (2 * ⌊x⌋₊ + 1)).filter (fun m ↦ m ^ r ∈ Sh)).image (· ^ r),
              Λ n / |x - (n : ℝ)| :=
          sum_biUnion_le (f := fun n ↦ Λ n / |x - (n : ℝ)|)
            (fun _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
      _ ≤ ∑ r ∈ Finset.Icc 2 M,
            (3 * Real.log (2 * x) * ((1 : ℝ) / (r : ℝ)) +
              (32 / Real.log 2) * Real.log (2 * x) * ((1 : ℝ) / ((r : ℝ) ^ 2))) :=
          Finset.sum_le_sum hfor_r
      _ = 3 * Real.log (2 * x) * (∑ r ∈ Finset.Icc 2 M, (1 : ℝ) / (r : ℝ)) +
            (32 / Real.log 2) * Real.log (2 * x) *
              (∑ r ∈ Finset.Icc 2 M, (1 : ℝ) / ((r : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * Real.log (2 * x) * ((1 + 2 / Real.log 2) + Real.log (Real.log (3 * x))) +
            (32 / Real.log 2) * Real.log (2 * x) * 1 := by gcongr
      _ = _ := by ring
  have hconst_h : (3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) * Real.log (2 * x) ≤
      ((3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) / Real.log (Real.log 6)) *
        Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
    calc (3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) * Real.log (2 * x)
        = (3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) * Real.log (2 * x) * 1 := by ring
      _ ≤ (3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) * Real.log (2 * x) *
            (Real.log (Real.log (3 * x)) / Real.log (Real.log 6)) := by gcongr
      _ = _ := by ring
  have hsum_h :
      3 * Real.log (2 * x) * (1 + 2 / Real.log 2 + Real.log (Real.log (3 * x))) +
        32 / Real.log 2 * Real.log (2 * x) =
      (3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) * Real.log (2 * x) +
        3 * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by ring
  have hKh_eq : K_h * Real.log (2 * x) * Real.log (Real.log (3 * x)) =
      ((3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) / Real.log (Real.log 6)) *
        Real.log (2 * x) * Real.log (Real.log (3 * x)) +
      3 * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
    dsimp only [K_h]; ring
  linarith

/-- **Dyadic prime-power harmonic sum bound** on `(x / 2, 2 * x)` away from `|x - n| ≤ 1`:
`∑ Λ(n) / |x - n| ≤ C * log(2x) * log log(3x)` uniformly for `x ≥ 2`. -/
theorem exists_sum_vonMangoldt_div_abs_sub_le :
    ∃ C > 0, ∀ {x : ℝ}, 2 ≤ x →
      ∑ n ∈ (Finset.Icc (1 : ℕ) (2 * ⌊x⌋₊ + 1)).filter
          (fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ 1 < |x - (n : ℝ)|),
        Λ n / |x - (n : ℝ)| ≤ C * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
  obtain ⟨C_BT, hC_BT, hBT⟩ := exists_card_primes_Ioc_le
  have hll6_pos : 0 < Real.log (Real.log 6) :=
    Real.log_pos (by
      have h : Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_p : ℝ := (5 + 8 * C_BT / Real.log 2 * (1 + 2 / Real.log 2)) / Real.log (Real.log 6) +
      8 * C_BT / Real.log 2
  set K_h : ℝ := (3 * (1 + 2 / Real.log 2) + 32 / Real.log 2) / Real.log (Real.log 6) + 3
  refine ⟨K_p + K_h, by positivity, fun {x} hx2 ↦ ?_⟩
  set S := (Finset.Icc (1 : ℕ) (2 * ⌊x⌋₊ + 1)).filter
    (fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ 1 < |x - (n : ℝ)|)
  rw [← Finset.sum_filter_add_sum_filter_not S Nat.Prime]
  have hp := primes_harmonic_sum_le hC_BT hBT hx2
  have hh := higher_powers_harmonic_sum_le hx2
  linarith

end PaperLib.ZetaDerivativeMoments
