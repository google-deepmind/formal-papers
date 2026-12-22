/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssExtHeights

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Exterior twisted systems and the Plücker dual-gap reduction

This module completes the exterior-power / Plücker dual-gap reduction for the
Evertse–Schlickewei–Schmidt quantitative subspace theorem. Re-exporting the exterior systems
(`extForms`, `extDualForms`, `extWeights`, `essExtThreshold`) from `EssExtHeights` and
(`pluckerSubspace`, `essZeroLineSubspace`) from `EssExtMatrix`, it proves:

* `exists_plucker_dual_gap`: given a cell `(L, w)` and a large-height point `y` with
  `twistedHeight L w (affMulH y) y ≤ (affMulH y) ^ (-7 / (8 * n))`, produces `1 ≤ p < n` where
  either `y` already lies in a fixed proper rational zero-line subspace `essZeroLineSubspace`, or
  over a finite extension `E / K` there exist a Plücker vector `z : Fin N → E` and a monotone
  dual basis `ξ : Fin (N - 1) → Fin N → E` orthogonal to `z` satisfying the box bound, dual
  negative-sum gap `≤ -1 / (2 * (n - 1) ^ 2)`, and Plücker height lower bound.
-/

public noncomputable section

open Finset Function Matrix Module NumberField
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

section Helpers

/-- Pigeonhole gap lemma for monotone positive numbers `μ : Fin n → ℝ`. -/
private theorem pigeonhole_successiveInf_gap {n : ℕ} (hn : 2 ≤ n)
    {μ : Fin n → ℝ} (hμ_pos : ∀ j, 0 < μ j) (hμ_mono : Monotone μ)
    {r₀ Q : ℝ} (hQ_pos : 0 < Q) (hQ_big : essExtThreshold n ≤ Real.log Q)
    (hμ0 : μ ⟨0, by omega⟩ ≤ r₀) (hr₀ : r₀ ≤ Q ^ (-(7 : ℝ) / (8 * (n : ℝ))))
    (hprod : (1 : ℝ) ≤ (n.factorial : ℝ) * ∏ j : Fin n, μ j) :
    ∃ p : ℕ, ∃ hp1 : 1 ≤ p, ∃ hpn : p < n, r₀ < μ ⟨p, hpn⟩ ∧
      μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩ ≤
        Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) := by
  have hlogQ_pos : 0 < Real.log Q :=
    lt_of_lt_of_le (by rw [essExtThreshold_def]; positivity) hQ_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let a : Fin n → ℝ := fun j ↦ Real.log (μ j) / Real.log Q
  have ha_mono : Monotone a := fun i j hij ↦
    div_le_div_of_nonneg_right (Real.log_le_log (hμ_pos i) (hμ_mono hij)) hlogQ_pos.le
  have hneg_eq : -(1 : ℝ) / (8 * (n : ℝ)) = -(1 / (8 * (n : ℝ))) := neg_div _ _
  have hsum_a : -(1 : ℝ) / (8 * (n : ℝ)) ≤ ∑ j : Fin n, a j := by
    have hlog_nf : Real.log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2 :=
      ((log_factorial_le_mul n).trans_eq (by rw [max_eq_right hn1])).trans
        ((mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))
          hn_pos.le).trans_eq (sq _).symm)
    have hlog_prod : 0 ≤ Real.log (n.factorial : ℝ) + ∑ j : Fin n, Real.log (μ j) := by
      have h1 := Real.log_le_log zero_lt_one hprod
      rw [Real.log_one, Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
        (Finset.prod_pos fun j _ ↦ hμ_pos j).ne',
        Real.log_prod (fun j _ ↦ (hμ_pos j).ne')] at h1
      exact h1
    have hT_bd : 8 * (n : ℝ) ^ 3 ≤ essExtThreshold n := by
      rw [essExtThreshold_def]
      have h4n : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h1 := (pow_le_pow_right₀ hn1 (by omega : 3 ≤ 6)).trans
        (le_mul_of_one_le_right (by positivity) h4n)
      linarith only [h1, show (0 : ℝ) ≤ (n : ℝ) ^ 6 * (4 : ℝ) ^ n by positivity]
    have hdiv : Real.log (n.factorial : ℝ) / Real.log Q ≤ 1 / (8 * (n : ℝ)) := by
      rw [div_le_div_iff₀ hlogQ_pos (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hlog_nf (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ))
      have h2 : (n : ℝ) ^ 2 * (8 * (n : ℝ)) = 8 * (n : ℝ) ^ 3 := by ring
      linarith only [h1, h2, hT_bd, hQ_big]
    rw [show ∑ j : Fin n, a j = (∑ j : Fin n, Real.log (μ j)) / Real.log Q by
      simp [a, Finset.sum_div]]
    have hneg := div_le_div_of_nonneg_right (by linarith only [hlog_prod] :
      -Real.log (n.factorial : ℝ) ≤ ∑ j : Fin n, Real.log (μ j)) hlogQ_pos.le
    rw [neg_div] at hneg
    linarith only [hneg, hdiv, hneg_eq]
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ μ j ≤ r₀
  have hS_ne : S.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ0⟩⟩
  let k₀ : Fin n := S.max' hS_ne
  have hk₀_le : μ k₀ ≤ r₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have ha_k0 : a k₀ ≤ -(7 : ℝ) / (8 * (n : ℝ)) := by
    have hlog := Real.log_le_log (hμ_pos k₀) (hk₀_le.trans hr₀)
    rw [Real.log_rpow hQ_pos] at hlog
    exact (div_le_iff₀ hlogQ_pos).mpr hlog
  have h16 : (1 : ℝ) / (8 * (n : ℝ)) ≤ 1 / 16 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn2])
  have hk₀_lt : k₀.val + 1 < n := by
    by_contra hge
    have hk0_top : ∀ j : Fin n, j ≤ k₀ := fun j ↦
      Fin.le_def.mpr (by have := j.isLt; have := k₀.isLt; omega)
    have hall : ∑ j : Fin n, a j ≤ -(7 : ℝ) / 8 := by
      calc ∑ j : Fin n, a j
          ≤ ∑ _j : Fin n, (-(7 : ℝ) / (8 * (n : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ (ha_mono (hk0_top j)).trans ha_k0
        _ = (n : ℝ) * (-(7 : ℝ) / (8 * (n : ℝ))) := by simp
        _ = -(7 : ℝ) / 8 := by field_simp [hn_pos.ne']
    linarith only [hsum_a, hall, h16, hneg_eq]
  set m : ℕ := n - 1 - k₀.val with hm_def
  have hm_pos : 0 < m := by omega
  let jTop : Fin n := ⟨n - 1, by omega⟩
  have hsplit : ∑ j : Fin n, a j ≤
      ((k₀.val + 1 : ℕ) : ℝ) * a k₀ + (m : ℝ) * a jTop := by
    let sL : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val ≤ k₀.val
    let sR : Finset (Fin n) := Finset.univ.filter fun j ↦ k₀.val < j.val
    have hdisj : Disjoint sL sR := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : sL ∪ sR = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sL, sR]
      exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt j.val k₀.val⟩
    have hcardL : sL.card = k₀.val + 1 := by
      have heq : sL = (Finset.range (k₀.val + 1)).attach.image
          (fun x ↦ (⟨x.val, by have := Finset.mem_range.mp x.property; omega⟩ : Fin n)) := by
        ext j
        simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj ↦ ⟨j.val, by omega, rfl⟩,
          fun ⟨x, hx, hxj⟩ ↦ by rw [← hxj]; exact Nat.le_of_lt_succ hx⟩
      rw [heq, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hcardR : sR.card = m := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hcardL] at htot; omega
    rw [← hunion, Finset.sum_union hdisj]
    have hL : ∑ j ∈ sL, a j ≤ ((k₀.val + 1 : ℕ) : ℝ) * a k₀ :=
      (Finset.sum_le_sum fun j hj ↦ ha_mono (Fin.le_def.mpr (Finset.mem_filter.mp hj).2)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcardL])
    have hR : ∑ j ∈ sR, a j ≤ (m : ℝ) * a jTop :=
      (Finset.sum_le_sum fun j _ ↦ ha_mono (show j ≤ jTop from
        Fin.le_def.mpr (by have := j.isLt; dsimp [jTop]; omega))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcardR])
    exact add_le_add hL hR
  have hgap_tot : (13 : ℝ) / 16 ≤ (m : ℝ) * (a jTop - a k₀) := by
    have hmn : ((k₀.val + 1 : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : k₀.val + 1 + m = n)
    have hmul : (n : ℝ) * a k₀ ≤ -(7 : ℝ) / 8 :=
      (mul_le_mul_of_nonneg_left ha_k0 hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
    have hrew : ((k₀.val + 1 : ℕ) : ℝ) * a k₀ + (m : ℝ) * a jTop =
        (n : ℝ) * a k₀ + (m : ℝ) * (a jTop - a k₀) := by rw [← hmn]; ring
    linarith only [hsum_a, hsplit, hrew, hmul, h16, hneg_eq]
  let diff : Fin m → ℝ :=
    fun t ↦ a ⟨k₀.val + t.val + 1, by omega⟩ - a ⟨k₀.val + t.val, by omega⟩
  have htelesc : ∑ t : Fin m, diff t = a jTop - a k₀ := by
    have haux : ∀ d : ℕ, (hd : k₀.val + d < n) →
        ∑ t : Fin d, (a ⟨k₀.val + t.val + 1, by omega⟩ - a ⟨k₀.val + t.val, by omega⟩) =
          a ⟨k₀.val + d, hd⟩ - a k₀ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have heq : (⟨k₀.val + d + 1, hd⟩ : Fin n) = ⟨k₀.val + (d + 1), hd⟩ :=
          Fin.ext (show k₀.val + d + 1 = k₀.val + (d + 1) by omega)
        rw [heq]; ring
    have hlast : (⟨k₀.val + m, by omega⟩ : Fin n) = jTop :=
      Fin.ext (show k₀.val + m = n - 1 by omega)
    simpa [diff, hlast] using haux m (by omega)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmax : ∃ t : Fin m, (13 : ℝ) / (16 * (m : ℝ) ^ 2) ≤ diff t := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩) (fun t _ ↦ hall t)
    rw [htelesc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hlt' : (m : ℝ) * (a jTop - a k₀) < (13 : ℝ) / 16 :=
      (mul_lt_mul_of_pos_left hlt hm_rpos).trans_eq (by field_simp [hm_rpos.ne'])
    linarith only [hgap_tot, hlt']
  obtain ⟨t, ht⟩ := hmax
  set p : ℕ := k₀.val + t.val + 1 with hp_def
  have hp1 : 1 ≤ p := by omega
  have hpn : p < n := by omega
  have hr₀_lt : r₀ < μ ⟨p, hpn⟩ := by
    by_contra hle; push Not at hle
    have h1 := Fin.le_def.mp (Finset.le_max' S _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    change p ≤ k₀.val at h1; omega
  have hdiff_ge : (13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) ≤ diff t :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm_rpos.le (by exact_mod_cast (by omega : m ≤ n - 1)) 2)
      (by norm_num))).trans ht
  have hratio : μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩ ≤
      Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) := by
    have hp1_eq : (⟨p - 1, by omega⟩ : Fin n) = ⟨k₀.val + t.val, by omega⟩ :=
      Fin.ext (show p - 1 = k₀.val + t.val by omega)
    rw [hp1_eq, ← Real.log_le_log_iff (div_pos (hμ_pos _) (hμ_pos _))
      (Real.rpow_pos_of_pos hQ_pos _),
      Real.log_div (hμ_pos _).ne' (hμ_pos _).ne', Real.log_rpow hQ_pos]
    have h1 := mul_le_mul_of_nonneg_right hdiff_ge hlogQ_pos.le
    have h2 : diff t * Real.log Q =
        Real.log (μ ⟨p, hpn⟩) - Real.log (μ ⟨k₀.val + t.val, by omega⟩) := by
      dsimp only [diff, a]
      rw [sub_mul, div_mul_cancel₀ _ hlogQ_pos.ne', div_mul_cancel₀ _ hlogQ_pos.ne']
    linarith only [h1, h2, show -(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * Real.log Q =
      -((13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * Real.log Q) by ring]
  exact ⟨p, hp1, hpn, hr₀_lt, hratio⟩

/-- Box bound helper for each dual exterior basis vector. -/
private theorem essDual_box_bound {n p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n)
    {Q T hdual hext hprodExt : ℝ} (hQ_pos : 0 < Q) (hlogQ : Real.log Q = T)
    (hT_big : essExtThreshold n ≤ T) (hdual_pos : 0 < hdual) (hext_pos : 0 < hext)
    (hdual_lb : 1 ≤ (n.choose p : ℝ) * Q ^ ((n : ℝ) + 1 / 2) * hdual)
    (hext_lb : 1 ≤ (n.choose p : ℝ) * Q ^ ((n : ℝ) + 1 / 2) * hext)
    (hdual_ub : hdual ≤ ((n.choose p - 1).factorial : ℝ) * (hprodExt / hext))
    (hprod_ub : hprodExt ≤
      ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (n.choose p) *
        (32 : ℝ) ^ (n ^ 2 * (n - 1).choose (p - 1))) :
    |Real.log hdual / T| ≤ (n : ℝ) + 1 := by
  set N := n.choose p
  set m1 := (n - 1).choose (p - 1)
  have hN2 : 2 ≤ N := two_le_choose hp1 hpn
  have hT_pos : 0 < T := lt_of_lt_of_le (by rw [essExtThreshold_def]; positivity) hT_big
  have hT_raw : 1024 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n ≤ T := by
    rw [← essExtThreshold_def]; exact hT_big
  have hbud := essExt_log_budgets hn hp1 hpn hT_raw
  rw [abs_le, le_div_iff₀ hT_pos, div_le_iff₀ hT_pos]
  constructor
  · have hlog := Real.log_le_log zero_lt_one hdual_lb
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < N)).ne'
    rw [Real.log_one, Real.log_mul (by positivity) hdual_pos.ne',
      Real.log_mul hN_ne (Real.rpow_pos_of_pos hQ_pos _).ne',
      Real.log_rpow hQ_pos, hlogQ] at hlog
    linarith only [hlog, hbud.2.1]
  · have hfacN : ((N - 1).factorial : ℝ) * (N : ℝ) = (N.factorial : ℝ) := by
      have hnat : (N - 1).factorial * N = N.factorial := by
        obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, mul_comm, Nat.factorial_succ]
      exact_mod_cast hnat
    have hprod_nn : 0 ≤ hprodExt := by
      by_contra hneg; push Not at hneg
      have : ((N - 1).factorial : ℝ) * (hprodExt / hext) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos hneg hext_pos)
      linarith only [hdual_pos, hdual_ub, this]
    have hub : hdual ≤ (N.factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ N *
        (32 : ℝ) ^ (n ^ 2 * m1) * Q ^ ((n : ℝ) + 1 / 2) := by
      have h1 : hprodExt / hext ≤ (N : ℝ) * Q ^ ((n : ℝ) + 1 / 2) * hprodExt := by
        rw [div_le_iff₀ hext_pos]
        calc hprodExt = 1 * hprodExt := (one_mul _).symm
          _ ≤ ((N : ℝ) * Q ^ ((n : ℝ) + 1 / 2) * hext) * hprodExt :=
              mul_le_mul_of_nonneg_right hext_lb hprod_nn
          _ = (N : ℝ) * Q ^ ((n : ℝ) + 1 / 2) * hprodExt * hext := by ring
      calc hdual ≤ ((N - 1).factorial : ℝ) * (hprodExt / hext) := hdual_ub
        _ ≤ ((N - 1).factorial : ℝ) * ((N : ℝ) * Q ^ ((n : ℝ) + 1 / 2) * hprodExt) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((N - 1).factorial : ℝ) * ((N : ℝ) * Q ^ ((n : ℝ) + 1 / 2) *
              (((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ N * (32 : ℝ) ^ (n ^ 2 * m1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ub (by positivity))
              (by positivity)
        _ = (N.factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ N *
              (32 : ℝ) ^ (n ^ 2 * m1) * Q ^ ((n : ℝ) + 1 / 2) := by rw [← hfacN]; ring
    have hlog := Real.log_le_log hdual_pos hub
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hQ_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne' (by positivity),
      Real.log_pow, Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos p)).ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow hQ_pos, hlogQ] at hlog
    linarith only [hlog, hbud.2.2.1]

/-- Dual negative-sum gap helper for `exists_plucker_dual_gap`. -/
private theorem essDual_gap_bound {n p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n)
    {Q T : ℝ} (hQ_pos : 0 < Q) (hlogQ : Real.log Q = T) (hT_big : essExtThreshold n ≤ T)
    {I₀ : Fin (n.choose p)} {idxOf : Fin (n.choose p - 1) → Fin (n.choose p)}
    (hidxOf_ne : ∀ a, idxOf a ≠ I₀) (hidxOf_inj : Function.Injective idxOf)
    {P H : Fin (n.choose p) → ℝ} (hP_pos : ∀ I, 0 < P I) (hH_pos : ∀ I, 0 < H I)
    (hPtot : ∏ I, P I ≤ (32 : ℝ) ^ (n ^ 2 * (n - 1).choose (p - 1)))
    (hH_le : ∀ I, H I ≤
      (((n.choose p - 1).factorial : ℝ) *
        ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (n.choose p - 1)) * ((∏ I', P I') / P I))
    (hratio : P I₀ / P (idxOf ⟨n.choose p - 2, by have := two_le_choose hp1 hpn; omega⟩) ≤
      Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2))) :
    let N := n.choose p
    have hN2 : 2 ≤ N := two_le_choose hp1 hpn
    (∑ k : Fin N, Real.log (H (idxOf ⟨min k.val (N - 2), by omega⟩)) / T) ≤
      -(1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2) := by
  intro N hN2
  set m1 := (n - 1).choose (p - 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by rw [essExtThreshold_def]; positivity) hT_big
  have hT_raw : 1024 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n ≤ T := by
    rw [← essExtThreshold_def]; exact hT_big
  have hbud := essExt_log_budgets hn hp1 hpn hT_raw
  let Cstep : ℝ := ((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)
  have hCstep_pos : 0 < Cstep := by positivity
  let a_last : Fin (N - 1) := ⟨N - 2, by omega⟩
  let Imax : Fin N := idxOf a_last
  have hsum_split : ∑ k : Fin N, Real.log (H (idxOf ⟨min k.val (N - 2), by omega⟩)) =
      Real.log ((∏ a : Fin (N - 1), H (idxOf a)) * H Imax) := by
    rw [Real.log_mul (Finset.prod_pos fun a _ ↦ hH_pos _).ne' (hH_pos _).ne',
      Real.log_prod (fun a _ ↦ (hH_pos _).ne')]
    let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ by
        congr 3; exact Fin.ext (show min (e a.castSucc).val (N - 2) = a.val by dsimp [e]; omega)
    · congr 3
      exact Fin.ext (show min (e (Fin.last (N - 1))).val (N - 2) = N - 2 by dsimp [e]; omega)
  rw [← Finset.sum_div, hsum_split, div_le_iff₀ hT_pos]
  have hprod_ne : ∏ a : Fin (N - 1), P (idxOf a) = ∏ I ∈ Finset.univ.erase I₀, P I := by
    rw [← Finset.prod_image (f := P) (fun _ _ _ _ h ↦ hidxOf_inj h)]
    congr 1
    refine Finset.eq_of_subset_of_card_le (fun I hI ↦ ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hI
      exact Finset.mem_erase.mpr ⟨hidxOf_ne a, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ I₀), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hidxOf_inj, Finset.card_univ, Fintype.card_fin]
  have hPtot_pos : 0 < ∏ I' : Fin N, P I' := Finset.prod_pos fun I' _ ↦ hP_pos I'
  have hprod_bd : (∏ a : Fin (N - 1), H (idxOf a)) * H Imax ≤
      Cstep ^ N * ((32 : ℝ) ^ (n ^ 2 * m1)) ^ (N - 1) *
        Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) := by
    calc (∏ a : Fin (N - 1), H (idxOf a)) * H Imax
        ≤ (∏ a : Fin (N - 1), (Cstep * ((∏ I' : Fin N, P I') / P (idxOf a)))) *
            (Cstep * ((∏ I' : Fin N, P I') / P Imax)) :=
          mul_le_mul (Finset.prod_le_prod₀ (fun a _ ↦ (hH_pos _).le)
            fun a _ ↦ hH_le (idxOf a)) (hH_le Imax) (hH_pos _).le
            (Finset.prod_nonneg fun a _ ↦ mul_nonneg hCstep_pos.le
              (div_nonneg hPtot_pos.le (hP_pos _).le))
      _ = Cstep ^ N * ((∏ I' : Fin N, P I') ^ (N - 1) * (P I₀ / P Imax)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            hprod_ne]
          have hP_split := Finset.mul_prod_erase Finset.univ P (Finset.mem_univ I₀)
          have herase_pos : 0 < ∏ I ∈ Finset.univ.erase I₀, P I :=
            Finset.prod_pos fun I _ ↦ hP_pos I
          have hCpow : Cstep ^ (N - 1) * Cstep = Cstep ^ N := by
            rw [← pow_succ, show N - 1 + 1 = N by omega]
          have hPpow : (∏ I' : Fin N, P I') ^ (N - 1) * (∏ I' : Fin N, P I') /
              (∏ I ∈ Finset.univ.erase I₀, P I) =
              (∏ I' : Fin N, P I') ^ (N - 1) * P I₀ := by
            rw [← hP_split]; field_simp [herase_pos.ne']
          calc Cstep ^ (N - 1) * ((∏ I' : Fin N, P I') ^ (N - 1) /
                  ∏ I ∈ Finset.univ.erase I₀, P I) *
                (Cstep * ((∏ I' : Fin N, P I') / P Imax))
              = (Cstep ^ (N - 1) * Cstep) *
                  (((∏ I' : Fin N, P I') ^ (N - 1) * (∏ I' : Fin N, P I') /
                    ∏ I ∈ Finset.univ.erase I₀, P I) / P Imax) := by ring
            _ = Cstep ^ N * ((∏ I' : Fin N, P I') ^ (N - 1) * (P I₀ / P Imax)) := by
                rw [hCpow, hPpow, mul_div_assoc]
      _ ≤ Cstep ^ N * ((32 : ℝ) ^ (n ^ 2 * m1)) ^ (N - 1) *
            Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hPtot_pos.le hPtot _)
            hratio (div_nonneg (hP_pos _).le (hP_pos _).le) (by positivity))
            (pow_nonneg hCstep_pos.le _)
  have hlog := Real.log_le_log (mul_pos (Finset.prod_pos fun a _ ↦ hH_pos _) (hH_pos _)) hprod_bd
  have hlogCstep : Real.log Cstep = Real.log ((N - 1).factorial : ℝ) +
      ((N - 1 : ℕ) : ℝ) *
        (Real.log (p.factorial : ℝ) + (p : ℝ) * Real.log (5 / 4 : ℝ)) := by
    dsimp only [Cstep]
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (by positivity), Real.log_pow,
      Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (by positivity), Real.log_pow]
  rw [Real.log_mul (mul_pos (pow_pos hCstep_pos _) (by positivity)).ne'
      (Real.rpow_pos_of_pos hQ_pos _).ne',
    Real.log_mul (pow_pos hCstep_pos _).ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_rpow hQ_pos, hlogQ, hlogCstep] at hlog
  linarith only [hlog, hbud.2.2.2.1,
    show (5 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * T +
      -(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * T =
      -(1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2) * T by ring]

/-- Height lower bound helper for the Plücker vector `z` when `finrank ≥ 2`. -/
private theorem essPlucker_height_bound {n p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n)
    {Q T hdual hz_ext hb_ext Hz logHz : ℝ}
    (hQ_pos : 0 < Q) (hlogQ : Real.log Q = T) (hT_big : essExtThreshold n ≤ T)
    (hdual_pos : 0 < hdual) (hHz_pos : 0 < Hz) (hlogHz : Real.log Hz = logHz)
    (hpair : 1 ≤ (n.choose p : ℝ) * hdual * hb_ext)
    (hliouv : hb_ext ≤
      ((n.choose p * (n.choose p).factorial : ℕ) : ℝ) *
        ((n.choose p : ℝ) * Hz) ^ ((n + 1) * n.choose p) * hz_ext)
    (hdual_z : hdual * hz_ext ≤
      (((n.choose p - 1).factorial : ℝ) *
          ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (n.choose p - 1)) *
        ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) *
        (32 : ℝ) ^ (n ^ 2 * (n - 1).choose (p - 1)) *
        Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2))) :
    (1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * n.choose p : ℕ) : ℝ)) * T ≤
      logHz := by
  set N := n.choose p
  set m1 := (n - 1).choose (p - 1)
  have hN2 : 2 ≤ N := two_le_choose hp1 hpn
  have hT_raw : 1024 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n ≤ T := by
    rw [← essExtThreshold_def]; exact hT_big
  have hbud := essExt_log_budgets hn hp1 hpn hT_raw
  let Cstep : ℝ := ((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)
  have hCstep_pos : 0 < Cstep := by positivity
  have hNpos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcomb : (1 : ℝ) ≤
      ((N : ℝ) * ((N * N.factorial : ℕ) : ℝ) * (N : ℝ) ^ ((n + 1) * N) *
        Cstep * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) * (32 : ℝ) ^ (n ^ 2 * m1)) *
      Hz ^ ((n + 1) * N) * Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) := by
    calc (1 : ℝ) ≤ (N : ℝ) * hdual * hb_ext := hpair
      _ ≤ (N : ℝ) * hdual *
            (((N * N.factorial : ℕ) : ℝ) * ((N : ℝ) * Hz) ^ ((n + 1) * N) * hz_ext) :=
          mul_le_mul_of_nonneg_left hliouv (mul_nonneg hNpos_r.le hdual_pos.le)
      _ = (N : ℝ) * ((N * N.factorial : ℕ) : ℝ) * ((N : ℝ) ^ ((n + 1) * N)) *
            Hz ^ ((n + 1) * N) * (hdual * hz_ext) := by rw [mul_pow]; ring
      _ ≤ (N : ℝ) * ((N * N.factorial : ℕ) : ℝ) * ((N : ℝ) ^ ((n + 1) * N)) *
            Hz ^ ((n + 1) * N) *
            (Cstep * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) * (32 : ℝ) ^ (n ^ 2 * m1) *
              Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hdual_z (by positivity)
      _ = _ := by ring
  have hlog := Real.log_le_log zero_lt_one hcomb
  have hlogCstep : Real.log Cstep = Real.log ((N - 1).factorial : ℝ) +
      ((N - 1 : ℕ) : ℝ) *
        (Real.log (p.factorial : ℝ) + (p : ℝ) * Real.log (5 / 4 : ℝ)) := by
    dsimp only [Cstep]
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (by positivity), Real.log_pow,
      Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (by positivity), Real.log_pow]
  have hA_pos : 0 < (N : ℝ) * ((N * N.factorial : ℕ) : ℝ) * (N : ℝ) ^ ((n + 1) * N) *
      Cstep * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) * (32 : ℝ) ^ (n ^ 2 * m1) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hNpos_r (by positivity)) (by positivity))
      hCstep_pos) (by positivity)) (by positivity)
  rw [Real.log_one, Real.log_mul (mul_pos hA_pos (pow_pos hHz_pos _)).ne'
      (Real.rpow_pos_of_pos hQ_pos _).ne',
    Real.log_mul hA_pos.ne' (pow_pos hHz_pos _).ne',
    Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos hNpos_r (by positivity)) (by positivity))
      hCstep_pos) (by positivity)).ne' (by positivity),
    Real.log_mul (mul_pos (mul_pos (mul_pos hNpos_r (by positivity)) (by positivity))
      hCstep_pos).ne' (by positivity),
    Real.log_mul (mul_pos (mul_pos hNpos_r (by positivity)) (by positivity)).ne' hCstep_pos.ne',
    Real.log_mul (mul_pos hNpos_r (by positivity)).ne' (by positivity),
    Real.log_mul hNpos_r.ne' (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.factorial_pos N))).ne',
    Nat.cast_mul, Real.log_mul hNpos_r.ne' (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne',
    Real.log_pow, Real.log_pow,
    Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos p)).ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_rpow hQ_pos, hlogQ, hlogHz, hlogCstep] at hlog
  have hden_pos : (0 : ℝ) < (((n + 1) * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos n) (by omega : 0 < N)
  have hsplit_lhs : (1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * N : ℕ) : ℝ)) * T =
      ((1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2) * T) / (((n + 1) * N : ℕ) : ℝ) := by ring
  rw [hsplit_lhs, div_le_iff₀ hden_pos]
  linarith only [hlog, hbud.2.2.2.2,
    show (5 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * T +
      -(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * T =
      -((1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2) * T) by ring]

/-- Given an invertible matrix `M`, two linearly independent vectors `b₁, b₂` cannot both be
orthogonal to all `N - 1` rows of `(M⁻¹)ᵀ` other than `I₀`. -/
private theorem exists_nonorth_of_two_linearIndependent {E : Type*} [Field E] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) E} (hM : IsUnit M.det) (I₀ : Fin N)
    {idxOf : Fin (N - 1) → Fin N} (hidx_surj : ∀ I ≠ I₀, ∃ a, idxOf a = I)
    {b₁ b₂ : Fin N → E} (hb_li : LinearIndependent E ![b₁, b₂]) :
    (∃ a : Fin (N - 1), (M⁻¹)ᵀ (idxOf a) ⬝ᵥ b₁ ≠ 0) ∨
      (∃ a : Fin (N - 1), (M⁻¹)ᵀ (idxOf a) ⬝ᵥ b₂ ≠ 0) := by
  classical
  by_contra hnone; push Not at hnone
  have hcol_span : ∀ w : Fin N → E,
      (∀ a : Fin (N - 1), (M⁻¹)ᵀ (idxOf a) ⬝ᵥ w = 0) →
      w = ((M⁻¹)ᵀ I₀ ⬝ᵥ w) • M I₀ := fun w hw ↦ by
    have h1 : (Mᵀ *ᵥ ((M⁻¹)ᵀ *ᵥ w)) = w := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hM,
        Matrix.transpose_one, Matrix.one_mulVec]
    funext j
    rw [← congrFun h1 j]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single I₀]
    · simp only [mul_comm (M I₀ j)]
    · intro I _ hI
      obtain ⟨a, rfl⟩ := hidx_surj I hI
      have h0 : ∑ k : Fin N, M⁻¹ k (idxOf a) * w k = 0 := by
        simpa [dotProduct, Matrix.transpose_apply] using hw a
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1z := hcol_span b₁ hnone.1
  have h2z := hcol_span b₂ hnone.2
  have hli := Fintype.linearIndependent_iff.mp hb_li
  let c₁ : E := (M⁻¹)ᵀ I₀ ⬝ᵥ b₁
  let c₂ : E := (M⁻¹)ᵀ I₀ ⬝ᵥ b₂
  have h1z' : b₁ = c₁ • M I₀ := h1z
  have h2z' : b₂ = c₂ • M I₀ := h2z
  have hg : ∑ i : Fin 2, (![c₂, -c₁] i) • (![b₁, b₂] i) = 0 := by
    rw [Fin.sum_univ_two]
    change c₂ • b₁ + (-c₁) • b₂ = 0
    rw [h1z', h2z', smul_smul, smul_smul]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  have hc1 : c₁ = 0 := neg_eq_zero.mp (hli ![c₂, -c₁] hg 1)
  have hb1_0 : b₁ = 0 := by rw [h1z', hc1, zero_smul]
  exact one_ne_zero (hli ![1, 0] (by simp [Fin.sum_univ_two, hb1_0]) 0)

end Helpers

/-! ### Main Plücker Dual-Gap Theorem -/

/-- **Plücker dual-gap theorem**: reduces a large-height point in a small-twisted-height cell to
either a fixed proper rational zero-line subspace `essZeroLineSubspace`, or an exterior dual basis
over a finite extension `E / K` with monotone heights, box bound `≤ n + 1`, dual negative sum
`≤ -1 / (2 * (n - 1) ^ 2)`, and Plücker height lower bound. -/
theorem exists_plucker_dual_gap {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 2 ≤ n)
    {L : Place K → Fin n → Fin n → K}
    (hL_cell : ∀ v, L v = coordForms K n v ∨
      ∃ idx : Fin n, L v = essFormMatrix (by omega) idx)
    {w : Place K → Fin n → ℝ} (hw_fin : HasFiniteSupport w)
    (hw_sum : ∑ᶠ v : Place K, ∑ i : Fin n, w v i = 0)
    (hw_l1 : ∑ᶠ v : Place K, ∑ i : Fin n, |w v i| ≤ 2 * (n : ℝ) + 1)
    {y : Fin n → Kˣ} (hy_large : essExtThreshold n ≤ affLogH y)
    (hy_small : twistedHeight L w (affMulH y) (fun i ↦ (y i : K)) ≤
      (affMulH y) ^ (-(7 : ℝ) / (8 * (n : ℝ)))) :
    ∃ p : ℕ, ∃ hp1 : 1 ≤ p, ∃ hpn : p < n,
      (∃ Z : Finset (Fin ((n + 1) * n.choose p)),
        essZeroLineSubspace K (by omega) p Z < ⊤ ∧
        (fun i ↦ (y i : K)) ∈ essZeroLineSubspace K (by omega) p Z) ∨
      ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
        let N := n.choose p
        have hN : 2 ≤ N := two_le_choose hp1 hpn
        ∃ (z : Fin N → E) (ξ : Fin (N - 1) → Fin N → E),
          z ≠ 0 ∧
          LinearIndependent E ξ ∧
          (∀ a : Fin (N - 1), ξ a ⬝ᵥ z = 0) ∧
          pluckerSubspace K z < ⊤ ∧
          (fun i ↦ (y i : K)) ∈ pluckerSubspace K z ∧
          Monotone (fun a : Fin (N - 1) ↦
            twistedHeight (pullbackForms K E (extDualForms L p))
              (pullbackWeights K E (fun v i ↦ -extWeights w p v i)) (affMulH y) (ξ a)) ∧
          (∀ a : Fin (N - 1),
            |Real.log (twistedHeight (pullbackForms K E (extDualForms L p))
              (pullbackWeights K E (fun v i ↦ -extWeights w p v i)) (affMulH y) (ξ a)) /
              affLogH y| ≤ (n : ℝ) + 1) ∧
          (∑ k : Fin N,
            Real.log (twistedHeight (pullbackForms K E (extDualForms L p))
              (pullbackWeights K E (fun v i ↦ -extWeights w p v i)) (affMulH y)
              (ξ ⟨min k.val (N - 2), by omega⟩)) / affLogH y) ≤
            -(1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2) ∧
          (1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * N : ℕ) : ℝ)) * affLogH y ≤
            Height.logHeight z / (Module.finrank ℚ E : ℝ) := by
  classical
  have hn0 : 0 < n := by omega
  set Q : ℝ := affMulH y
  have hQ_pos : 0 < Q := affMulH_pos y
  have hQ_ge1 : 1 ≤ Q := one_le_affMulH y
  have hlogQ : Real.log Q = affLogH y := log_affMulH y
  have hL_fixed : ∀ v : Place K, ∃ k : Fin (n + 1),
      Matrix.of (L v) = (essFixedMatrix hn0 k).map (Int.castRingHom K) :=
    fun v ↦ exists_essFixedMatrix_of_cell hn0 (hL_cell v)
  have hL : ∀ v : Place K, LinearIndependent K (L v) := fun v ↦ by
    rcases hL_cell v with h0 | ⟨idx, hidx⟩
    · rw [h0]
      refine Matrix.linearIndependent_row_iff_isUnit.mpr ?_
      change IsUnit (Matrix.of (coordForms K n v))
      rw [coordForms_eq_one]; exact isUnit_one
    · rw [hidx]; exact linearIndependent_essFormMatrix hn0 idx
  have hLfin : (Set.range L).Finite := by
    refine ((Set.finite_univ (α := Fin (n + 1))).image
      (fun k : Fin (n + 1) ↦ fun i j ↦ ((essFixedMatrix hn0 k i j : ℤ) : K))).subset ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨k, hk⟩ := hL_fixed v
    exact ⟨k, Set.mem_univ k, by funext i j; simpa using (congrFun (congrFun hk i) j).symm⟩
  have hdelta : twistedDelta L w Q = 1 := by
    rw [twistedDelta_def, hw_sum, neg_zero, Real.rpow_zero, mul_one, deltaL_def]
    refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
    rcases hL_cell v with h0 | ⟨idx, hidx⟩
    · rw [h0, coordForms_eq_one, Matrix.det_one, map_one]
    · rw [hidx]; exact normAbs_det_essFormMatrix hn0 idx v
  -- Step A: Pigeonhole on `μ j := absSuccessiveInf L w Q (j + 1)`.
  let yvec : Fin n → K := fun i ↦ (y i : K)
  have hy_ne : yvec ≠ 0 := fun h ↦ (y ⟨0, hn0⟩).ne_zero (congrFun h ⟨0, hn0⟩)
  let μ : Fin n → ℝ := fun j ↦ absSuccessiveInf L w Q (j.val + 1)
  have hμ_pos : ∀ j : Fin n, 0 < μ j := fun j ↦
    absSuccessiveInf_pos hL hLfin hw_fin hQ_pos (Nat.succ_pos j.val) j.isLt
  have hμ_mono : Monotone μ := fun i j hij ↦
    absSuccessiveInf_mono L w Q (Nat.succ_le_succ hij) j.isLt
  have hμ0_le : μ ⟨0, hn0⟩ ≤ twistedHeight L w Q yvec := by
    have h1 := absSuccessiveInf_le_rationalSuccessiveInfimum (E := K) hL hLfin hw_fin hQ_pos
      (by omega : 1 ≤ n)
    have hli1 : LinearIndependent K (fun _ : Fin 1 ↦ yvec) :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        rw [Fin.sum_univ_one] at hg
        have h0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hy_ne
        simpa [Fin.eq_zero i] using h0
    have h2 := rationalSuccessiveInfimum_le_of_linearIndependent (L := pullbackForms K K L)
      (c := pullbackWeights K K w) (Q := Q) (twistedHeight_nonneg hQ_pos.le _) hli1
      (fun _ ↦ le_rfl)
    have h3 : twistedHeight (pullbackForms K K L) (pullbackWeights K K w) Q yvec =
        twistedHeight L w Q yvec := by
      simpa using twistedHeight_pullback K K hL hLfin hw_fin hQ_pos yvec
    exact h1.trans (h2.trans_eq h3)
  have hprod_ge : (1 : ℝ) ≤ (n.factorial : ℝ) * ∏ j : Fin n, μ j := by
    simpa [hdelta] using twistedDelta_le_factorial_mul_prod_absSuccessiveInf hL hLfin hw_fin hQ_pos
  obtain ⟨p, hp1, hpn, hr₀_lt, hgap⟩ := pigeonhole_successiveInf_gap hn hμ_pos hμ_mono
    hQ_pos (hlogQ ▸ hy_large) hμ0_le hy_small hprod_ge
  have hT_raw : 1024 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n ≤ affLogH y := by
    rw [← essExtThreshold_def]; exact hy_large
  have hbud := essExt_log_budgets hn hp1 hpn hT_raw
  -- Step B: Roy–Thunder extension basis `u : Fin n → Fin n → E` with `ε = 1 / 4`.
  obtain ⟨E, hfinE, u, hu_li, hu_bd, _⟩ := exists_extension_basis_prod_twistedHeight_le
    hL hLfin hw_fin hQ_pos (by norm_num : (0 : ℝ) < 1 / 4)
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  set LE := pullbackForms K E L
  set wE := pullbackWeights K E w
  have hLE_fixed : ∀ v : Place E, ∃ k : Fin (n + 1),
      Matrix.of (LE v) = (essFixedMatrix hn0 k).map (Int.castRingHom E) := fun v ↦ by
    obtain ⟨k, hk⟩ := hL_fixed (placeComap K E v)
    refine ⟨k, ?_⟩; ext i j
    have hij := congrFun (congrFun hk i) j
    simp only [LE, pullbackForms_def, Matrix.of_apply, Matrix.map_apply, Int.coe_castRingHom]
      at hij ⊢
    rw [hij, map_intCast]
  have hLE : ∀ v, LinearIndependent E (LE v) := linearIndependent_pullbackForms K E hL
  have hLE_fin : (Set.range LE).Finite := finite_range_pullbackForms K E hLfin
  have hwE_fin : HasFiniteSupport wE := hasFiniteSupport_pullbackWeights K E hw_fin
  have hwE_sum : ∑ᶠ v : Place E, ∑ i : Fin n, wE v i = 0 := by
    rw [finsum_pullbackWeights K E hw_fin, hw_sum]
  have hwE_l1 : ∑ᶠ v : Place E, ∑ i : Fin n, |wE v i| ≤ 2 * (n : ℝ) + 1 := by
    rw [finsum_abs_pullbackWeights K E hw_fin]; exact hw_l1
  have hdetExt : ∀ v : Place E, normAbs v (extPowMatrix (p := p) (Matrix.of (LE v))).det = 1 :=
    fun v ↦ by
      obtain ⟨k, hk⟩ := hLE_fixed v
      rw [hk, extPowMatrix_map, show (extPowMatrix (p := p) (essFixedMatrix hn0 k)).map
          (Int.castRingHom E) = (Int.castRingHom E).mapMatrix
          (extPowMatrix (p := p) (essFixedMatrix hn0 k)) from rfl, ← RingHom.map_det]
      rcases Int.isUnit_iff.mp (isUnit_det_extPowMatrix (p := p) (isUnit_det_essFixedMatrix hn0 k))
        with h1 | h1 <;> simp [h1, normAbs_neg]
  have h54_lt : (5 / 4 : ℝ) * μ ⟨p - 1, by omega⟩ < μ ⟨p, hpn⟩ := by
    have h54_rpow : (5 / 4 : ℝ) < Q ^ ((13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) := by
      rw [← Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos hQ_pos _),
        Real.log_rpow hQ_pos, hlogQ]
      exact hbud.1
    have hmul : (5 / 4 : ℝ) * (μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩) < 1 := by
      calc (5 / 4 : ℝ) * (μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩)
          ≤ (5 / 4 : ℝ) * Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hgap (by norm_num)
        _ < Q ^ ((13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) *
              Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) :=
            mul_lt_mul_of_pos_right h54_rpow (Real.rpow_pos_of_pos hQ_pos _)
        _ = 1 := by
            rw [← Real.rpow_add hQ_pos, show (13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) +
              -(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) = 0 by ring, Real.rpow_zero]
    rwa [mul_div_assoc', div_lt_one (hμ_pos _)] at hmul
  let up : Fin p → Fin n → E := fun a ↦ u ⟨a.val, by omega⟩
  have hy_span : algebraMap K E ∘ yvec ∈ Submodule.span E (Set.range up) := by
    by_contra hnot
    let vfam : Fin (p + 1) → Fin n → E := Fin.cons (algebraMap K E ∘ yvec) up
    have hv_li : LinearIndependent E vfam := by
      have hup_li : LinearIndependent E up :=
        hu_li.comp (fun a : Fin p ↦ (⟨a.val, by omega⟩ : Fin n))
          (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      rw [Fintype.linearIndependent_iff]; intro g hg i
      rw [Fin.sum_univ_succ] at hg
      have hg0 : g 0 = 0 := by
        by_contra h0; apply hnot
        have h1 := congrArg ((g 0)⁻¹ • ·) hg
        simp only [vfam, Fin.cons_zero, Fin.cons_succ, smul_add, smul_smul, inv_mul_cancel₀ h0,
          one_smul, smul_zero, Finset.smul_sum] at h1
        have heq : algebraMap K E ∘ yvec = ∑ a : Fin p, (-(g 0)⁻¹ * g a.succ) • up a := by
          rw [eq_neg_of_add_eq_zero_left h1, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [← neg_smul, neg_mul]
        rw [heq]
        exact Submodule.sum_mem _ fun a _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      refine Fin.cases hg0 (fun a ↦ ?_) i
      rw [hg0, zero_smul, zero_add] at hg
      exact Fintype.linearIndependent_iff.mp hup_li (fun b ↦ g b.succ) hg a
    have hbd_all : ∀ a : Fin (p + 1), twistedHeight LE wE Q (vfam a) < μ ⟨p, hpn⟩ :=
      Fin.cases (motive := fun a : Fin (p + 1) ↦ twistedHeight LE wE Q (vfam a) < μ ⟨p, hpn⟩)
        (by simp only [vfam, Fin.cons_zero]
            rwa [twistedHeight_pullback K E hL hLfin hw_fin hQ_pos yvec])
        (fun a ↦ by
          simp only [vfam, Fin.cons_succ, up]
          have h1 := hu_bd ⟨a.val, by omega⟩
          have h2 : μ ⟨a.val, by omega⟩ ≤ μ ⟨p - 1, by omega⟩ :=
            hμ_mono (Fin.le_def.mpr (by dsimp; omega))
          calc twistedHeight LE wE Q (u ⟨a.val, by omega⟩)
              ≤ (1 + 1 / 4) * μ ⟨a.val, by omega⟩ := h1
            _ ≤ (5 / 4 : ℝ) * μ ⟨p - 1, by omega⟩ := by linarith only [h2]
            _ < μ ⟨p, hpn⟩ := h54_lt)
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ
      (fun a : Fin (p + 1) ↦ twistedHeight LE wE Q (vfam a)) Finset.univ_nonempty
    have hrat := rationalSuccessiveInfimum_le_of_linearIndependent
      (twistedHeight_nonneg hQ_pos.le (vfam a₀)) hv_li (fun a ↦ ha₀ a (Finset.mem_univ a))
    have habs := absSuccessiveInf_le_rationalSuccessiveInfimum (E := E) hL hLfin hw_fin hQ_pos
      (by omega : p + 1 ≤ n)
    exact (habs.trans hrat).not_gt (hbd_all a₀)
  -- Step C: Plücker vector `z` and zero-set `Z`.
  set N := n.choose p
  have hN2 : 2 ≤ N := two_le_choose hp1 hpn
  let s₀ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < p
  have hs₀_card : s₀.card = p := by
    have heq : s₀ = Finset.univ.image (fun a : Fin p ↦ (⟨a.val, by omega⟩ : Fin n)) := by
      ext j; simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
    rw [heq, Finset.card_image_of_injective _
      (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  let I₀ : Fin N := (extEquiv n p).symm ⟨s₀, hs₀_card⟩
  have hI₀_set : (extEquiv n p I₀).val = s₀ :=
    congrArg Subtype.val ((extEquiv n p).apply_symm_apply _)
  let MU : Matrix (Fin N) (Fin N) E := extPowMatrix (p := p) (Matrix.of u)
  have hMUunit : IsUnit MU.det := isUnit_det_extPowMatrix
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hu_li))
  let z : Fin N → E := MU I₀
  have hz_eq_plucker : z = pluckerCoords up := by
    funext τ
    simp only [z, MU, extPowMatrix_apply, pluckerCoords_apply]
    have heI₀ : (fun a : Fin p ↦ (⟨a.val, by omega⟩ : Fin n)) =
        (extEquiv n p I₀).val.orderEmbOfFin (extEquiv n p I₀).property :=
      Finset.orderEmbOfFin_unique (extEquiv n p I₀).property
        (fun a ↦ by rw [hI₀_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun _ _ hab ↦ hab)
    congr 1; ext a b; simp [up, ← congrFun heI₀ a]
  have hz_ne : z ≠ 0 :=
    (Matrix.linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hMUunit)).ne_zero I₀
  have hy_plucker : yvec ∈ pluckerSubspace K z := by
    rw [hz_eq_plucker]; exact mem_pluckerSubspace_of_mem_span up hy_span
  have hplucker_lt : pluckerSubspace K z < ⊤ := by
    rw [hz_eq_plucker]; exact pluckerSubspace_lt_top_of_linearIndependent hpn hu_li
  -- Step D: Zero-set `Z` split.
  let Z : Finset (Fin ((n + 1) * N)) :=
    Finset.univ.filter fun idx ↦ (fun j ↦ (essExtRows hn0 p idx j : E)) ⬝ᵥ z = 0
  have hZ_iff : ∀ idx, idx ∈ Z ↔ (fun j ↦ (essExtRows hn0 p idx j : E)) ⬝ᵥ z = 0 :=
    fun idx ↦ by simp [Z]
  have hdim_ge1 : 1 ≤ Module.finrank ℚ (essZeroSubspace hn0 p Z) :=
    one_le_finrank_essZeroSubspace_of_exists_nonzero hn0 p Z hz_ne
      (fun idx hidx ↦ (hZ_iff idx).mp hidx)
  refine ⟨p, hp1, hpn, ?_⟩
  by_cases hdim1 : Module.finrank ℚ (essZeroSubspace hn0 p Z) = 1
  · left
    have hsub := pluckerSubspace_eq_essZeroLineSubspace (K := K) hn0 p Z hdim1 hz_ne
      (fun idx hidx ↦ (hZ_iff idx).mp hidx)
    exact ⟨Z, hsub ▸ hplucker_lt, hsub ▸ hy_plucker⟩
  · right
    have hdim2 : 2 ≤ Module.finrank ℚ (essZeroSubspace hn0 p Z) := by omega
    refine ⟨E, hfinE, ?_⟩
    let ξ_all : Fin N → Fin N → E := fun I ↦ (MU⁻¹)ᵀ I
    have hξall_li : LinearIndependent E ξ_all := by
      have hdet : IsUnit ((MU⁻¹)ᵀ).det := by
        rw [Matrix.det_transpose]
        have h := congrArg Matrix.det (Matrix.mul_nonsing_inv MU hMUunit)
        rw [Matrix.det_mul, Matrix.det_one, mul_comm] at h
        exact IsUnit.of_mul_eq_one _ h
      exact Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
    have hξall_orth : ∀ I : Fin N, I ≠ I₀ → ξ_all I ⬝ᵥ z = 0 := fun I hI ↦ by
      have h1 : ξ_all I ⬝ᵥ z = (MU * MU⁻¹) I₀ I := by
        simp [ξ_all, z, Matrix.mul_apply, dotProduct, mul_comm]
      rw [h1, Matrix.mul_nonsing_inv MU hMUunit, Matrix.one_apply_ne hI.symm]
    let Hdual : (Fin N → E) → ℝ :=
      twistedHeight (extDualForms LE p) (fun v i ↦ -extWeights wE p v i) Q
    let Hext : (Fin N → E) → ℝ := twistedHeight (extForms LE p) (extWeights wE p) Q
    have hHdual_eq : Hdual = twistedHeight (pullbackForms K E (extDualForms L p))
        (pullbackWeights K E (fun v i ↦ -extWeights w p v i)) Q := by
      have hwneg : pullbackWeights K E (fun v i ↦ -extWeights w p v i) =
          fun v i ↦ -extWeights wE p v i := by
        funext v i; simp [wE, pullbackWeights_def, extWeights_def, Finset.mul_sum]
      rw [pullbackForms_extDualForms hL p, hwneg]
    have hcard_ne : Fintype.card {I : Fin N // I ≠ I₀} = N - 1 := by
      simp [Fintype.card_subtype_compl]
    let e_ne : Fin (N - 1) ≃ {I : Fin N // I ≠ I₀} := (Fintype.equivFinOfCardEq hcard_ne).symm
    let σ_sort : Equiv.Perm (Fin (N - 1)) := Tuple.sort (fun a ↦ Hdual (ξ_all (e_ne a).val))
    let idxOf : Fin (N - 1) → Fin N := fun a ↦ (e_ne (σ_sort a)).val
    let ξ : Fin (N - 1) → Fin N → E := fun a ↦ ξ_all (idxOf a)
    have hidxOf_ne : ∀ a : Fin (N - 1), idxOf a ≠ I₀ := fun a ↦ (e_ne (σ_sort a)).property
    have hidxOf_inj : Function.Injective idxOf := fun a b h ↦
      σ_sort.injective (e_ne.injective (Subtype.ext h))
    have hidxOf_surj : ∀ I : Fin N, I ≠ I₀ → ∃ a : Fin (N - 1), idxOf a = I :=
      fun I hI ↦ ⟨σ_sort.symm (e_ne.symm ⟨I, hI⟩), by simp [idxOf]⟩
    have hξ_li : LinearIndependent E ξ := hξall_li.comp idxOf hidxOf_inj
    have hξ_orth : ∀ a : Fin (N - 1), ξ a ⬝ᵥ z = 0 := fun a ↦ hξall_orth _ (hidxOf_ne a)
    have hξ_mono : Monotone (fun a : Fin (N - 1) ↦ Hdual (ξ a)) :=
      Tuple.monotone_sort (fun a ↦ Hdual (ξ_all (e_ne a).val))
    let P : Fin N → ℝ := fun I ↦ ∏ a ∈ (extEquiv n p I).val, μ a
    have hP_pos : ∀ I, 0 < P I := fun I ↦ Finset.prod_pos fun a _ ↦ hμ_pos a
    set m1 : ℕ := (n - 1).choose (p - 1)
    have hPtot : ∏ I : Fin N, P I ≤ (32 : ℝ) ^ (n ^ 2 * m1) := by
      have hprod_eq : ∏ I : Fin N, P I = (∏ a : Fin n, μ a) ^ m1 := by
        have hlog : Real.log (∏ I : Fin N, P I) = Real.log ((∏ a : Fin n, μ a) ^ m1) := by
          rw [Real.log_prod (fun I _ ↦ (hP_pos I).ne'), Real.log_pow,
            Real.log_prod (fun a _ ↦ (hμ_pos a).ne')]
          simp_rw [P, Real.log_prod (fun a _ ↦ (hμ_pos a).ne')]
          exact sum_extWeights_eq hp1 (fun a ↦ Real.log (μ a))
        exact Real.log_injOn_pos (Finset.prod_pos fun I _ ↦ hP_pos I)
          (pow_pos (Finset.prod_pos fun a _ ↦ hμ_pos a) _) hlog
      rw [hprod_eq, pow_mul]
      have hRT := prod_absSuccessiveInf_le hL hLfin hw_fin hQ_pos
      rw [hdelta, mul_one] at hRT
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun a _ ↦ (hμ_pos a).le) hRT m1
    have hHext_le : ∀ I : Fin N, Hext (MU I) ≤ (p.factorial : ℝ) * (5 / 4 : ℝ) ^ p * P I :=
      fun I ↦ calc
        Hext (MU I) ≤ (p.factorial : ℝ) *
            ∏ a ∈ (extEquiv n p I).val, twistedHeight LE wE Q (u a) :=
          twistedHeight_extBasis_le hpn.le hLE hLE_fin hwE_fin hQ_pos hu_li I
        _ ≤ (p.factorial : ℝ) * ∏ a ∈ (extEquiv n p I).val, ((5 / 4 : ℝ) * μ a) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
              (fun a _ ↦ twistedHeight_nonneg hQ_pos.le _) fun a _ ↦ by
                have h := hu_bd a; norm_num at h; exact h) (by positivity)
        _ = (p.factorial : ℝ) * (5 / 4 : ℝ) ^ p * P I := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, (extEquiv n p I).property]; ring
    have hHext_pos : ∀ I : Fin N, 0 < Hext (MU I) := fun I ↦
      twistedHeight_pos hQ_pos (linearIndependent_extForms hLE p)
        ((Matrix.linearIndependent_row_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr hMUunit)).ne_zero I)
    have hHdual_pos : ∀ I : Fin N, 0 < Hdual (ξ_all I) := fun I ↦
      twistedHeight_pos hQ_pos (linearIndependent_extDualForms hLE p) (hξall_li.ne_zero I)
    have hSup_pos :
        ∑ᶠ v : Place E, (⨆ i : Fin N, extWeights wE p v i) ≤ (n : ℝ) + 1 / 2 := by
      have h1 := finsum_ciSup_extWeights_le hpn.le hwE_fin hwE_sum
      linarith only [h1, hwE_l1]
    have hSup_neg :
        ∑ᶠ v : Place E, (⨆ i : Fin N, -extWeights wE p v i) ≤ (n : ℝ) + 1 / 2 := by
      have hneg_sum : ∑ᶠ v : Place E, ∑ a : Fin n, (-wE) v a = 0 := by
        simp [Pi.neg_apply, Finset.sum_neg_distrib, finsum_neg_distrib, hwE_sum]
      have hneg_l1 : ∑ᶠ v : Place E, ∑ a : Fin n, |(-wE) v a| ≤ 2 * (n : ℝ) + 1 := by
        simpa [Pi.neg_apply, abs_neg] using hwE_l1
      have h1 := finsum_ciSup_extWeights_le (p := p) hpn.le
        (hwE_fin.subset fun v hv h0 ↦ hv (by simp [h0])) hneg_sum
      have h1' : ∑ᶠ v : Place E, (⨆ i : Fin N, -extWeights wE p v i) ≤
          (1 / 2 : ℝ) * ∑ᶠ v : Place E, ∑ a : Fin n, |(-wE) v a| := by
        simpa only [extWeights_neg, Pi.neg_apply] using h1
      linarith only [h1', hneg_l1]
    have hHdual_lb :
        ∀ x : Fin N → E, x ≠ 0 → 1 ≤ (N : ℝ) * Q ^ ((n : ℝ) + 1 / 2) * Hdual x :=
      fun x hx ↦ one_le_mul_twistedHeight_of_inv_int_le_one (by omega)
        (linearIndependent_extDualForms hLE p) (finite_range_extDualForms hLE_fin p) (fun v ↦ by
          obtain ⟨k, hk⟩ := hLE_fixed v
          refine ⟨(essExtDualMatrix hn0 p k)⁻¹, ?_, abs_essExtDualMatrix_inv_le_one hn0 p k⟩
          have hinvE : (Matrix.of (LE v))⁻¹ =
              (essFixedMatrix hn0 k)⁻¹.map (Int.castRingHom E) := by
            refine Matrix.inv_eq_right_inv ?_
            rw [hk, show (essFixedMatrix hn0 k).map (Int.castRingHom E) *
                (essFixedMatrix hn0 k)⁻¹.map (Int.castRingHom E) =
                (essFixedMatrix hn0 k * (essFixedMatrix hn0 k)⁻¹).map (Int.castRingHom E) from
                ((Int.castRingHom E).mapMatrix.map_mul _ _).symm,
              Matrix.mul_nonsing_inv _ (isUnit_det_essFixedMatrix hn0 k)]
            exact (Int.castRingHom E).mapMatrix.map_one
          have hdual_eq : Matrix.of (extDualForms LE p v) =
              (essExtDualMatrix hn0 p k).map (Int.castRingHom E) := by
            ext i j
            simp only [Matrix.of_apply, extDualForms_def, essExtDualMatrix_def, Matrix.map_apply,
              Matrix.transpose_apply]
            rw [hinvE, extPowMatrix_map, Matrix.map_apply]
          rw [hdual_eq]
          refine Matrix.inv_eq_right_inv ?_
          rw [show (essExtDualMatrix hn0 p k).map (Int.castRingHom E) *
              (essExtDualMatrix hn0 p k)⁻¹.map (Int.castRingHom E) =
              (essExtDualMatrix hn0 p k * (essExtDualMatrix hn0 p k)⁻¹).map (Int.castRingHom E)
              from ((Int.castRingHom E).mapMatrix.map_mul _ _).symm,
            Matrix.mul_nonsing_inv _ (isUnit_det_essExtDualMatrix hn0 p k)]
          exact (Int.castRingHom E).mapMatrix.map_one)
        ((hasFiniteSupport_extWeights hwE_fin p).subset fun v hv h0 ↦ hv (by
          funext i; have hi : extWeights wE p v i = 0 := congrFun h0 i; simp [hi]))
        hSup_neg hQ_ge1 hx
    have hHext_lb :
        ∀ x : Fin N → E, x ≠ 0 → 1 ≤ (N : ℝ) * Q ^ ((n : ℝ) + 1 / 2) * Hext x :=
      fun x hx ↦ one_le_mul_twistedHeight_of_inv_int_le_one (by omega)
        (linearIndependent_extForms hLE p) (finite_range_extForms hLE_fin p) (fun v ↦ by
          obtain ⟨k, hk⟩ := hLE_fixed v
          refine ⟨(essExtDualMatrix hn0 p k)ᵀ, ?_,
            fun i j ↦ abs_essExtDualMatrix_le_one hn0 p k j i⟩
          have hext_eq : Matrix.of (extForms LE p v) =
              (extPowMatrix (p := p) (essFixedMatrix hn0 k)).map (Int.castRingHom E) := by
            ext i j
            simp only [Matrix.of_apply, extForms_def, Matrix.map_apply]
            rw [hk, extPowMatrix_map, Matrix.map_apply]
          rw [hext_eq]
          refine Matrix.inv_eq_right_inv ?_
          rw [show (extPowMatrix (p := p) (essFixedMatrix hn0 k)).map (Int.castRingHom E) *
              (essExtDualMatrix hn0 p k)ᵀ.map (Int.castRingHom E) =
              (extPowMatrix (p := p) (essFixedMatrix hn0 k) *
                (essExtDualMatrix hn0 p k)ᵀ).map (Int.castRingHom E)
              from ((Int.castRingHom E).mapMatrix.map_mul _ _).symm,
            essExtDualMatrix_def, Matrix.transpose_transpose, ← extPowMatrix_mul,
            Matrix.mul_nonsing_inv _ (isUnit_det_essFixedMatrix hn0 k), extPowMatrix_one]
          exact (Int.castRingHom E).mapMatrix.map_one)
        (hasFiniteSupport_extWeights hwE_fin p) hSup_pos hQ_ge1 hx
    have hHdual_le : ∀ I : Fin N, Hdual (ξ_all I) ≤
        (((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)) *
          ((∏ I' : Fin N, P I') / P I) := fun I ↦ calc
      Hdual (ξ_all I) ≤ ((N - 1).factorial : ℝ) *
          ∏ I' ∈ Finset.univ.erase I, Hext (MU I') :=
        twistedHeight_dualBasis_le hp1 hpn hLE hLE_fin hdetExt hwE_fin hwE_sum hQ_pos hu_li I
      _ ≤ ((N - 1).factorial : ℝ) *
            ∏ I' ∈ Finset.univ.erase I, ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p * P I') :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
            (fun I' _ ↦ (hHext_pos I').le) fun I' _ ↦ hHext_le I') (by positivity)
      _ = (((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)) *
            ∏ I' ∈ Finset.univ.erase I, P I' := by
          rw [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ I), Finset.card_univ, Fintype.card_fin]; ring
      _ = (((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)) *
            ((∏ I' : Fin N, P I') / P I) := by
          congr 1; rw [eq_div_iff (hP_pos I).ne', mul_comm,
            Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    have hratio_ne : ∀ a : Fin (N - 1), P I₀ / P (idxOf a) ≤
        Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) := fun a ↦ by
      have hs_ne : (extEquiv n p (idxOf a)).val ≠ s₀ := fun h ↦
        hidxOf_ne a ((extEquiv n p).injective (Subtype.ext (h.trans hI₀_set.symm)))
      dsimp only [P]; rw [hI₀_set]
      exact (subset_prod_ratio_le hp1 hpn hμ_pos hμ_mono rfl
        (extEquiv n p (idxOf a)).property hs_ne).trans hgap
    -- (1) Box bound, (2) Dual negative-sum gap, (3) Plücker height lower bound.
    have hbox : ∀ a : Fin (N - 1),
        |Real.log (Hdual (ξ a)) / affLogH y| ≤ (n : ℝ) + 1 := fun a ↦
      essDual_box_bound hn hp1 hpn hQ_pos hlogQ hy_large (hHdual_pos _) (hHext_pos (idxOf a))
        (hHdual_lb (ξ a) (hξ_li.ne_zero a))
        (hHext_lb (MU (idxOf a))
          ((Matrix.linearIndependent_row_iff_isUnit.mpr
            ((Matrix.isUnit_iff_isUnit_det _).mpr hMUunit)).ne_zero (idxOf a)))
        (by
          have h1 : Hdual (ξ a) ≤
              ((N - 1).factorial : ℝ) * ∏ I' ∈ Finset.univ.erase (idxOf a), Hext (MU I') :=
            twistedHeight_dualBasis_le hp1 hpn hLE hLE_fin hdetExt hwE_fin hwE_sum hQ_pos
              hu_li (idxOf a)
          have herase : ∏ I' ∈ Finset.univ.erase (idxOf a), Hext (MU I') =
              (∏ I' : Fin N, Hext (MU I')) / Hext (MU (idxOf a)) := by
            rw [eq_div_iff (hHext_pos _).ne', mul_comm]
            exact Finset.mul_prod_erase Finset.univ (fun I' ↦ Hext (MU I')) (Finset.mem_univ _)
          rwa [herase] at h1)
        (calc ∏ I' : Fin N, Hext (MU I')
            ≤ ∏ I' : Fin N, ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p * P I') :=
              Finset.prod_le_prod₀ (fun I' _ ↦ (hHext_pos I').le) fun I' _ ↦ hHext_le I'
          _ = ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ N * ∏ I' : Fin N, P I' := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ N * (32 : ℝ) ^ (n ^ 2 * m1) :=
              mul_le_mul_of_nonneg_left hPtot (by positivity))
    have hdual_gap : (∑ k : Fin N,
        Real.log (Hdual (ξ ⟨min k.val (N - 2), by omega⟩)) / affLogH y) ≤
        -(1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2) :=
      essDual_gap_bound hn hp1 hpn hQ_pos hlogQ hy_large hidxOf_ne hidxOf_inj hP_pos hHdual_pos
        hPtot hHdual_le (hratio_ne ⟨N - 2, by omega⟩)
    have hz_height : (1 : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (((n + 1) * N : ℕ) : ℝ)) *
        affLogH y ≤ Height.logHeight z / (Module.finrank ℚ E : ℝ) := by
      obtain ⟨b₁, b₂, hb_li, hb₁_orth, hb₂_orth, hb₁_bd, hb₂_bd⟩ :=
        exists_cramer_int_basis_essZeroSubspace hn0 p Z hdim2
      have hex_b : ∃ (b : Fin N → ℤ) (a₀ : Fin (N - 1)),
          (∀ idx ∈ Z, essExtRows hn0 p idx ⬝ᵥ b = 0) ∧
          (∀ j, |(b j : ℝ)| ≤ (N.factorial : ℝ)) ∧
          ξ a₀ ⬝ᵥ (fun j ↦ (b j : E)) ≠ 0 := by
        rcases exists_nonorth_of_two_linearIndependent hMUunit I₀ hidxOf_surj (hb_li E) with
          ⟨a₀, ha₀⟩ | ⟨a₀, ha₀⟩
        · exact ⟨b₁, a₀, hb₁_orth, hb₁_bd, ha₀⟩
        · exact ⟨b₂, a₀, hb₂_orth, hb₂_bd, ha₀⟩
      obtain ⟨b, a₀, hb_orth, hb_bd, hdot_ne⟩ := hex_b
      have hbE_ne : (fun j ↦ (b j : E)) ≠ 0 := fun h ↦ hdot_ne (by simp [h])
      have hdual_z : Hdual (ξ a₀) * Hext z ≤
          (((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)) *
            ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) * (32 : ℝ) ^ (n ^ 2 * m1) *
            Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2)) := calc
        Hdual (ξ a₀) * Hext z
            ≤ ((((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)) *
                ((∏ I' : Fin N, P I') / P (idxOf a₀))) *
              ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p * P I₀) :=
              mul_le_mul (hHdual_le (idxOf a₀)) (hHext_le I₀) (hHext_pos _).le
                (mul_nonneg (by positivity)
                  (div_nonneg (Finset.prod_nonneg fun I' _ ↦ (hP_pos I').le) (hP_pos _).le))
        _ = (((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)) *
              ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) *
              ((∏ I' : Fin N, P I') * (P I₀ / P (idxOf a₀))) := by ring
        _ ≤ (((N - 1).factorial : ℝ) * ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) ^ (N - 1)) *
              ((p.factorial : ℝ) * (5 / 4 : ℝ) ^ p) *
              ((32 : ℝ) ^ (n ^ 2 * m1) *
                Q ^ (-(13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hPtot (hratio_ne a₀)
              (div_nonneg (hP_pos _).le (hP_pos _).le) (by positivity)) (by positivity)
        _ = _ := by ring
      exact essPlucker_height_bound hn hp1 hpn hQ_pos hlogQ hy_large (hHdual_pos _)
        (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight z)) _)
        (by rw [Real.log_rpow (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight z)),
          Height.logHeight_eq_log_mulHeight, one_div_mul_eq_div])
        (one_le_mul_dual_mul_primal_of_dotProduct_ne_zero hpn hLE hLE_fin hwE_fin hQ_pos hdot_ne)
        (twistedHeight_ext_intVec_le hn0 hpn hLE_fixed hwE_fin hQ_pos hz_ne Z hZ_iff hb_orth
          hb_bd hbE_ne) hdual_z
    exact ⟨z, ξ, hz_ne, hξ_li, hξ_orth, hplucker_lt, hy_plucker,
      hHdual_eq ▸ hξ_mono, fun a ↦ hHdual_eq ▸ hbox a, hHdual_eq ▸ hdual_gap, hz_height⟩

end TauCeti
