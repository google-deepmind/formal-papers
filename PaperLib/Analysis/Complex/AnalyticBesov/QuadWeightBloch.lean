/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.QuadWeightHerglotz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.BlochCarleson.DyadicHerglotz
import PaperLib.Analysis.Complex.BlochCarleson.KahaneMartingale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp Bloch-to-Real-Part Inequality for 4-Adic Weight Herglotz Functions

Proves the sharp Bloch derivative bound (`Complex.norm_deriv_weightHerglotz_le`): for $0 < t \le
1/32$ and $z \in B(0, 1)$,
$$(1 - \|z\|^2) \|H'_{t^4}(z)\| \le 2^{21} \, t^2 \mathrm{Re}\, H_{t^4}(z).$$

## Main declarations

* `Complex.norm_deriv_weightHerglotz_le`: $(1 - \|z\|^2) \|H'_{t^4}(z)\| \le 2^{21} t^2
  \mathrm{Re}\, H_{t^4}(z)$.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Finset MeasureTheory Metric Set Topology
open scoped Real

section BlochBound

private lemma exp_sub_one_abs_le (y : ℝ) : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hy))]
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h2 : 1 - Real.exp (-y) ≤ y := by linarith
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos y).le
    rw [sub_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos y).ne'] at hmul
    exact hmul
  · rw [abs_of_neg hy, abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hy))]
    have h1 := Real.add_one_le_exp y
    have h3 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    nlinarith

private lemma nat_add_one_pow_four_le_two_pow (r : ℕ) :
    ((r : ℝ) + 1) ^ 4 ≤ 256 * (2 : ℝ) ^ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < 6
    · interval_cases r <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have ihm := ih m (Nat.lt_succ_self m)
      have hstep : (((m : ℝ) + 1) + 1) ^ 4 ≤ 2 * ((m : ℝ) + 1) ^ 4 := by
        set u : ℝ := (m : ℝ) + 1
        have hm5 : 5 ≤ m := by omega
        have hu6 : 6 ≤ u := by
          have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
          dsimp only [u]; linarith
        have hpoly : 2 * u ^ 4 - (u + 1) ^ 4 = u ^ 2 * (u ^ 2 - 4 * u - 6) - 4 * u - 1 := by ring
        have hquad : 0 ≤ u ^ 2 - 4 * u - 6 := by nlinarith
        have hpos : 0 ≤ u ^ 2 * (u ^ 2 - 4 * u - 6) - 4 * u - 1 := by nlinarith
        linarith
      calc (((m + 1 : ℕ) : ℝ) + 1) ^ 4
          = (((m : ℝ) + 1) + 1) ^ 4 := by push_cast; ring
        _ ≤ 2 * ((m : ℝ) + 1) ^ 4 := hstep
        _ ≤ 2 * (256 * (2 : ℝ) ^ m) := by linarith
        _ = 256 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private lemma log_add_sub_div_two_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 16) :
    0 ≤ (Real.log (1 + δ) - Real.log (1 - δ)) / 2 ∧
      (Real.log (1 + δ) - Real.log (1 - δ)) / 2 ≤ 2 * δ := by
  have hp : 0 < 1 + δ := by linarith
  have hm : 0 < 1 - δ := by linarith
  refine ⟨?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hm (by linarith))) (by norm_num)
  · rw [← Real.log_div hp.ne' hm.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hp hm)
    have hdiv : (1 + δ) / (1 - δ) - 1 ≤ 4 * δ := by
      rw [div_sub_one hm.ne', show 1 + δ - (1 - δ) = 2 * δ by ring, div_le_iff₀ hm]
      nlinarith
    linarith

private lemma sqrt_div_sq_le_telescope {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (d : ℝ) / (d : ℝ) ^ 2 ≤
      4 * ((Real.sqrt (d : ℝ))⁻¹ - (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d + 1 : ℕ) := by exact_mod_cast (by omega : 0 < d + 1)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsd1 : 0 < Real.sqrt (d + 1 : ℕ) := Real.sqrt_pos.mpr hd1
  have hdiff : (Real.sqrt d)⁻¹ - (Real.sqrt (d + 1 : ℕ))⁻¹ =
      1 / ((Real.sqrt (d + 1 : ℕ) + Real.sqrt d) * Real.sqrt d * Real.sqrt (d + 1 : ℕ)) := by
    have hsq : Real.sqrt (d + 1 : ℕ) ^ 2 - Real.sqrt d ^ 2 = 1 := by
      rw [Real.sq_sqrt hd1.le, Real.sq_sqrt hd0.le]; push_cast; ring
    have hsum_pos : 0 < Real.sqrt (d + 1 : ℕ) + Real.sqrt d := add_pos hsd1 hsd
    field_simp [hsd.ne', hsd1.ne', hsum_pos.ne']
    nlinarith [hsq]
  rw [hdiff]
  have hle2 : Real.sqrt (d + 1 : ℕ) ≤ Real.sqrt 2 * Real.sqrt d := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    exact_mod_cast (by omega : d + 1 ≤ 2 * d)
  have hs2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hden_le : (Real.sqrt (d + 1 : ℕ) + Real.sqrt d) * Real.sqrt d * Real.sqrt (d + 1 : ℕ) ≤
      4 * (d : ℝ) * Real.sqrt d := by
    have h1 : Real.sqrt (d + 1 : ℕ) + Real.sqrt d ≤ (Real.sqrt 2 + 1) * Real.sqrt d := by linarith
    have h2 : Real.sqrt d * Real.sqrt (d + 1 : ℕ) ≤ Real.sqrt 2 * (d : ℝ) := by
      calc Real.sqrt d * Real.sqrt (d + 1 : ℕ)
          ≤ Real.sqrt d * (Real.sqrt 2 * Real.sqrt d) := mul_le_mul_of_nonneg_left hle2 hsd.le
        _ = Real.sqrt 2 * (Real.sqrt d ^ 2) := by ring
        _ = Real.sqrt 2 * (d : ℝ) := by rw [Real.sq_sqrt hd0.le]
    have h3 : (Real.sqrt (d + 1 : ℕ) + Real.sqrt d) * (Real.sqrt d * Real.sqrt (d + 1 : ℕ)) ≤
        ((Real.sqrt 2 + 1) * Real.sqrt d) * (Real.sqrt 2 * (d : ℝ)) :=
      mul_le_mul h1 h2 (mul_nonneg hsd.le hsd1.le) (by positivity)
    have h4 : (Real.sqrt 2 + 1) * Real.sqrt 2 = 2 + Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc (Real.sqrt (d + 1 : ℕ) + Real.sqrt d) * Real.sqrt d * Real.sqrt (d + 1 : ℕ)
        = (Real.sqrt (d + 1 : ℕ) + Real.sqrt d) * (Real.sqrt d * Real.sqrt (d + 1 : ℕ)) := by ring
      _ ≤ ((Real.sqrt 2 + 1) * Real.sqrt d) * (Real.sqrt 2 * (d : ℝ)) := h3
      _ = ((Real.sqrt 2 + 1) * Real.sqrt 2) * (d : ℝ) * Real.sqrt d := by ring
      _ = (2 + Real.sqrt 2) * (d : ℝ) * Real.sqrt d := by rw [h4]
      _ ≤ 4 * (d : ℝ) * Real.sqrt d := by gcongr; linarith
  have hden_pos : 0 < (Real.sqrt (d + 1 : ℕ) + Real.sqrt d) * Real.sqrt d *
      Real.sqrt (d + 1 : ℕ) := by positivity
  calc Real.sqrt d / (d : ℝ) ^ 2
      = 4 / (4 * (d : ℝ) * Real.sqrt d) := by
        field_simp [hd0.ne', hsd.ne']; nlinarith [Real.sq_sqrt hd0.le]
    _ ≤ 4 / ((Real.sqrt (d + 1 : ℕ) + Real.sqrt d) * Real.sqrt d * Real.sqrt (d + 1 : ℕ)) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    _ = 4 * (1 / ((Real.sqrt (d + 1 : ℕ) + Real.sqrt d) * Real.sqrt d *
          Real.sqrt (d + 1 : ℕ))) := by ring

private lemma sum_ico_sqrt_div_sq_le (N : ℕ) :
    ∑ d ∈ Finset.Ico 1 N, Real.sqrt (d : ℝ) / (d : ℝ) ^ 2 ≤ 4 := by
  by_cases hN : N ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hsum_le : ∑ d ∈ Finset.Ico 1 N, Real.sqrt (d : ℝ) / (d : ℝ) ^ 2 ≤
        4 * ∑ d ∈ Finset.Ico 1 N,
          ((Real.sqrt (d : ℝ))⁻¹ - (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun d hd ↦
        sqrt_div_sq_le_telescope (Finset.mem_Ico.mp hd).1
    have htele : ∑ d ∈ Finset.Ico 1 N,
          ((Real.sqrt (d : ℝ))⁻¹ - (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹) =
        1 - (Real.sqrt (N : ℝ))⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ (Real.sqrt ((1 + k : ℕ) : ℝ))⁻¹) (N - 1)
      simp only [Nat.add_zero, Nat.cast_one, Real.sqrt_one, inv_one,
        show 1 + (N - 1) = N by omega] at h
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
      congr 2
    have hnn : 0 ≤ (Real.sqrt (N : ℝ))⁻¹ := by positivity
    linarith [htele]

private lemma isDyadicMartingale_kahaneNode : IsDyadicMartingale kahaneNode := by
  intro n k _
  simpa [smul_eq_mul, div_eq_inv_mul] using kahaneNode_martingale n k

private lemma circDist_pos_bounds {M k k₀ : ℕ} (hk : k < M) (hk₀ : k₀ < M) (hne : k ≠ k₀) :
    0 < (k + M - k₀) % M ∧ 0 < (k₀ + M - k) % M ∧
      (k + M - k₀) % M + (k₀ + M - k) % M = M := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [show k + M - k₀ = M - (k₀ - k) by omega, Nat.mod_eq_of_lt (by omega : M - (k₀ - k) < M),
      show k₀ + M - k = (k₀ - k) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k₀ - k < M)]
    omega
  · rw [show k + M - k₀ = (k - k₀) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k - k₀ < M),
      show k₀ + M - k = M - (k - k₀) by omega, Nat.mod_eq_of_lt (by omega : M - (k - k₀) < M)]
    omega

private lemma quadWeightNode_ratio_sub_one_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 32)
    {n k k₀ : ℕ} (hn : 1 ≤ n) (hk : k < 4 ^ n) (hk₀ : k₀ < 4 ^ n) (hne : k ≠ k₀) :
    |quadWeightNode δ (2 * n) k / quadWeightNode δ (2 * n) k₀ - 1| ≤
      64 * δ * Real.sqrt (min ((k + 4 ^ n - k₀) % 4 ^ n) ((k₀ + 4 ^ n - k) % 4 ^ n) : ℕ) := by
  set M := 4 ^ n
  set df := (k + M - k₀) % M
  set db := (k₀ + M - k) % M
  set d := min df db
  have hM_eq : M = 2 ^ (2 * n) := by dsimp [M]; rw [pow_mul]; norm_num
  have hk_2n : k < 2 ^ (2 * n) := hM_eq ▸ hk
  have hk₀_2n : k₀ < 2 ^ (2 * n) := hM_eq ▸ hk₀
  obtain ⟨hdf_pos, hdb_pos, hsum_d⟩ := circDist_pos_bounds hk hk₀ hne
  have hd_pos : 1 ≤ d := Nat.le_min.mpr ⟨hdf_pos, hdb_pos⟩
  have hd_half : d ≤ M / 2 := by
    rcases le_or_gt df db with h | h
    · simp only [d, min_eq_left h]; omega
    · simp only [d, min_eq_right h.le]; omega
  set r := Nat.clog 2 (d + 1)
  have hdr_lt : d < 2 ^ r := Nat.lt_of_succ_le (Nat.le_pow_clog (by omega) (d + 1))
  have hr_le : r ≤ 2 * n := by
    refine Nat.clog_le_of_le_pow ?_
    have hM2 : 1 ≤ M / 2 := by
      have : 4 ≤ M := by
        calc 4 = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    rw [← hM_eq]; omega
  have hr_ub : (2 : ℝ) ^ r ≤ 4 * (d : ℝ) := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0, pow_zero]; exact_mod_cast (by omega : 1 ≤ 4 * d)
    · have hprev : 2 ^ (r - 1) < d + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hrpos, pow_succ']
      exact_mod_cast (by omega : 2 ^ r ≤ 4 * d)
  have hkahane : |kahaneNode (2 * n) k - kahaneNode (2 * n) k₀| ≤ ((r : ℝ) + 1) * 2 := by
    rcases le_or_gt df db with h | h
    · have hdist : (k + 2 ^ (2 * n) - k₀) % 2 ^ (2 * n) < 2 ^ r := by
        rw [← hM_eq]; dsimp [d, df] at hdr_lt; rw [min_eq_left h] at hdr_lt; exact hdr_lt
      rw [abs_sub_comm]
      exact isDyadicMartingale_kahaneNode.abs_sub_le_of_circDist (by norm_num)
        (fun m j hj ↦ abs_kahaneNode_mod_sub_le hj) hr_le hk₀_2n hk_2n hdist
    · have hdist : (k₀ + 2 ^ (2 * n) - k) % 2 ^ (2 * n) < 2 ^ r := by
        rw [← hM_eq]; dsimp [d, db] at hdr_lt; rw [min_eq_right h.le] at hdr_lt; exact hdr_lt
      exact isDyadicMartingale_kahaneNode.abs_sub_le_of_circDist (by norm_num)
        (fun m j hj ↦ abs_kahaneNode_mod_sub_le hj) hr_le hk_2n hk₀_2n hdist
  set α : ℝ := (Real.log (1 + δ) - Real.log (1 - δ)) / 2
  have hα := log_add_sub_div_two_le hδ0 (hδ1.trans (by norm_num))
  have hδlt1 : δ < 1 := by linarith
  have hck : 0 < quadWeightNode δ (2 * n) k := quadWeightNode_pos hδ0 hδlt1 (2 * n) k
  have hc0 : 0 < quadWeightNode δ (2 * n) k₀ := quadWeightNode_pos hδ0 hδlt1 (2 * n) k₀
  set y : ℝ := α * (kahaneNode (2 * n) k - kahaneNode (2 * n) k₀)
  have hratio : quadWeightNode δ (2 * n) k / quadWeightNode δ (2 * n) k₀ = Real.exp y := by
    rw [← Real.exp_log (div_pos hck hc0), Real.log_div hck.ne' hc0.ne',
      log_quadWeightNode hδ0 hδlt1 n k, log_quadWeightNode hδ0 hδlt1 n k₀]
    congr 1; dsimp [y, α]; ring
  have hy_abs : |y| ≤ 4 * δ * ((r : ℝ) + 1) := by
    dsimp [y]; rw [abs_mul, abs_of_nonneg hα.1]
    calc α * |kahaneNode (2 * n) k - kahaneNode (2 * n) k₀|
        ≤ (2 * δ) * (((r : ℝ) + 1) * 2) :=
          mul_le_mul hα.2 hkahane (abs_nonneg _) (by positivity)
      _ = 4 * δ * ((r : ℝ) + 1) := by ring
  have h16δ : 16 * δ ≤ Real.log 2 := (show 16 * δ ≤ 1 / 2 by linarith).trans half_lt_log_two.le
  have hexp_r : Real.exp (4 * δ * (r : ℝ)) ^ 4 ≤ 4 * (d : ℝ) := by
    rw [← Real.exp_natCast_mul, show (4 : ℕ) * (4 * δ * (r : ℝ)) = (16 * δ) * (r : ℝ) by
      push_cast; ring]
    calc Real.exp ((16 * δ) * (r : ℝ))
        ≤ Real.exp (Real.log 2 * (r : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h16δ (Nat.cast_nonneg r))
      _ = (2 : ℝ) ^ r := by rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      _ ≤ 4 * (d : ℝ) := hr_ub
  have hcomb : ((r : ℝ) + 1) * Real.exp (4 * δ * (r : ℝ)) ≤ 8 * Real.sqrt (d : ℝ) := by
    have h4pow : (((r : ℝ) + 1) * Real.exp (4 * δ * (r : ℝ))) ^ 4 ≤
        (8 * Real.sqrt (d : ℝ)) ^ 4 := by
      calc (((r : ℝ) + 1) * Real.exp (4 * δ * (r : ℝ))) ^ 4
          = ((r : ℝ) + 1) ^ 4 * Real.exp (4 * δ * (r : ℝ)) ^ 4 := by ring
        _ ≤ (256 * (2 : ℝ) ^ r) * (4 * (d : ℝ)) := mul_le_mul
            (nat_add_one_pow_four_le_two_pow r) hexp_r (pow_nonneg (Real.exp_pos _).le 4)
            (by positivity)
        _ ≤ (256 * (4 * (d : ℝ))) * (4 * (d : ℝ)) := by gcongr
        _ = 4096 * (d : ℝ) ^ 2 := by ring
        _ = (8 * Real.sqrt (d : ℝ)) ^ 4 := by
            rw [mul_pow, show (8 : ℝ) ^ 4 = 4096 by norm_num,
              show Real.sqrt (d : ℝ) ^ 4 = (Real.sqrt (d : ℝ) ^ 2) ^ 2 by ring,
              Real.sq_sqrt (Nat.cast_nonneg d)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp h4pow
  have hexp_1 : Real.exp (4 * δ) ≤ 2 := by
    calc Real.exp (4 * δ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  rw [hratio]
  calc |Real.exp y - 1| ≤ |y| * Real.exp |y| := exp_sub_one_abs_le y
    _ ≤ (4 * δ * ((r : ℝ) + 1)) * Real.exp (4 * δ * ((r : ℝ) + 1)) :=
        mul_le_mul hy_abs (Real.exp_le_exp.mpr hy_abs) (Real.exp_pos _).le (by positivity)
    _ = 4 * δ * Real.exp (4 * δ) * (((r : ℝ) + 1) * Real.exp (4 * δ * (r : ℝ))) := by
        rw [show 4 * δ * ((r : ℝ) + 1) = 4 * δ * (r : ℝ) + 4 * δ by ring, Real.exp_add]; ring
    _ ≤ 4 * δ * 2 * (8 * Real.sqrt (d : ℝ)) := by gcongr
    _ = 64 * δ * Real.sqrt (d : ℝ) := by ring

private lemma exists_shift_mem_Icc_half_sub_ge {n k k₀ : ℕ} (hn : 1 ≤ n)
    (hk : k < 4 ^ n) (hk₀ : k₀ < 4 ^ n) (hne : k ≠ k₀)
    {θ φ₀ : ℝ} (hθ : θ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n))
    (hφ₀ : φ₀ ∈ Icc ((k₀ : ℝ) / (4 : ℝ) ^ n) (((k₀ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n)) :
    ∃ s : ℝ, |s| ≤ 1 / 2 ∧ unitCircleTurn (φ₀ + s) = unitCircleTurn θ ∧
      (((min ((k + 4 ^ n - k₀) % 4 ^ n) ((k₀ + 4 ^ n - k) % 4 ^ n) : ℕ) : ℝ) - 1) *
        (4 : ℝ)⁻¹ ^ n ≤ |s| := by
  set M := 4 ^ n
  set df := (k + M - k₀) % M
  set db := (k₀ + M - k) % M
  set d := min df db
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h4n_inv : (4 : ℝ)⁻¹ ^ n = ((4 : ℝ) ^ n)⁻¹ := inv_pow 4 n
  have h4le : (4 : ℝ)⁻¹ ^ n ≤ 1 / 4 := by
    rw [h4n_inv, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast (show 4 ≤ 4 ^ n by
      calc 4 = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) hn))
  by_cases h1 : |θ - φ₀| ≤ 1 / 2
  · refine ⟨θ - φ₀, h1, by rw [add_sub_cancel], ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdb_eq : db = k₀ - k := by
        dsimp [db]; rw [show k₀ + M - k = (k₀ - k) + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hd_add : d + k ≤ k₀ := by
        have : d ≤ db := min_le_right df db
        omega
      have hd_le : (d : ℝ) + (k : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hd_add
      have hgap : ((k₀ : ℝ) - ((k + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ n)⁻¹ ≤ φ₀ - θ := by
        have h := sub_le_sub hφ₀.1 hθ.2
        rwa [div_sub_div_same, div_eq_mul_inv] at h
      have hge : ((d : ℝ) - 1) * (4 : ℝ)⁻¹ ^ n ≤ φ₀ - θ := by
        rw [h4n_inv]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr h4n_pos.le)) hgap
        push_cast; linarith
      have hge_abs : ((d : ℝ) - 1) * (4 : ℝ)⁻¹ ^ n ≤ |θ - φ₀| := by
        rw [abs_sub_comm]; exact hge.trans (le_abs_self _)
      exact hge_abs
    · have hdf_eq : df = k - k₀ := by
        dsimp [df]; rw [show k + M - k₀ = (k - k₀) + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hd_add : d + k₀ ≤ k := by
        have : d ≤ df := min_le_left df db
        omega
      have hd_le : (d : ℝ) + (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd_add
      have hgap : ((k : ℝ) - ((k₀ + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ n)⁻¹ ≤ θ - φ₀ := by
        have h := sub_le_sub hθ.1 hφ₀.2
        rwa [div_sub_div_same, div_eq_mul_inv] at h
      have hge : ((d : ℝ) - 1) * (4 : ℝ)⁻¹ ^ n ≤ θ - φ₀ := by
        rw [h4n_inv]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr h4n_pos.le)) hgap
        push_cast; linarith
      exact hge.trans (le_abs_self _)
  · rw [not_le] at h1
    rcases lt_or_gt_of_ne
        (by intro h0; rw [h0, abs_zero] at h1; norm_num at h1 : θ - φ₀ ≠ 0) with hneg | hpos
    · have hs_val : θ - φ₀ < -1 / 2 := by rw [abs_of_neg hneg] at h1; linarith
      refine ⟨θ - φ₀ + 1, ?_, ?_, ?_⟩
      · have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ.1
        have hφ1 : φ₀ ≤ 1 := hφ₀.2.trans ((div_le_one h4n_pos).mpr
          (by exact_mod_cast (by omega : k₀ + 1 ≤ 4 ^ n)))
        rw [abs_le]; constructor <;> linarith
      · rw [show φ₀ + (θ - φ₀ + 1) = θ + 1 by ring, unitCircleTurn_periodic]
      · have hk_lt : k < k₀ := by
          by_contra! hle
          have hdif : φ₀ - θ ≤ (4 : ℝ)⁻¹ ^ n := by
            have h1' : φ₀ - θ ≤ ((k₀ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n - (k : ℝ) / (4 : ℝ) ^ n := by
              linarith [hφ₀.2, hθ.1]
            have h2' : ((k₀ + 1 : ℕ) : ℝ) - (k : ℝ) ≤ 1 := by
              have : k₀ + 1 ≤ k + 1 := by omega
              have : ((k₀ + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at this ⊢; linarith
            rw [h4n_inv]
            calc φ₀ - θ ≤ (((k₀ + 1 : ℕ) : ℝ) - k) / (4 : ℝ) ^ n := by rw [sub_div]; exact h1'
              _ ≤ 1 / (4 : ℝ) ^ n := div_le_div_of_nonneg_right h2' h4n_pos.le
              _ = ((4 : ℝ) ^ n)⁻¹ := one_div _
          linarith
        have hdf_eq : df = k + M - k₀ := by dsimp [df]; exact Nat.mod_eq_of_lt (by omega)
        have hd_add : d + k₀ ≤ k + M := by
          have : d ≤ df := min_le_left df db
          omega
        have hd_le : (d : ℝ) + (k₀ : ℝ) ≤ (k : ℝ) + (M : ℝ) := by exact_mod_cast hd_add
        have hgap : 1 + (k : ℝ) / (4 : ℝ) ^ n - ((k₀ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n ≤ θ - φ₀ + 1 := by
          linarith [hθ.1, hφ₀.2]
        have hge : ((d : ℝ) - 1) * (4 : ℝ)⁻¹ ^ n ≤ θ - φ₀ + 1 := by
          rw [h4n_inv]; dsimp [M] at hd_le; push_cast at hgap hd_le ⊢
          have hmul := mul_le_mul_of_nonneg_right
            (show ((d : ℝ) - 1) ≤ (4 : ℝ) ^ n + k - (k₀ + 1) by linarith)
            (inv_nonneg.mpr h4n_pos.le)
          calc ((d : ℝ) - 1) * ((4 : ℝ) ^ n)⁻¹
              ≤ ((4 : ℝ) ^ n + k - (k₀ + 1)) * ((4 : ℝ) ^ n)⁻¹ := hmul
            _ = 1 + k / (4 : ℝ) ^ n - (k₀ + 1 : ℝ) / (4 : ℝ) ^ n := by field_simp [h4n_pos.ne']
            _ ≤ θ - φ₀ + 1 := hgap
        exact hge.trans (le_abs_self _)
    · have hs_val : 1 / 2 < θ - φ₀ := by rw [abs_of_pos hpos] at h1; exact h1
      refine ⟨θ - φ₀ - 1, ?_, ?_, ?_⟩
      · have hφ0 : 0 ≤ φ₀ := le_trans (by positivity) hφ₀.1
        have hθ1 : θ ≤ 1 := hθ.2.trans ((div_le_one h4n_pos).mpr
          (by exact_mod_cast (by omega : k + 1 ≤ 4 ^ n)))
        rw [abs_le]; constructor <;> linarith
      · rw [show φ₀ + (θ - φ₀ - 1) = θ - 1 by ring]
        simpa [sub_add_cancel] using (unitCircleTurn_periodic (θ - 1)).symm
      · have hk₀_lt : k₀ < k := by
          by_contra! hle
          have hdif : θ - φ₀ ≤ (4 : ℝ)⁻¹ ^ n := by
            have h1' : θ - φ₀ ≤ ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n - (k₀ : ℝ) / (4 : ℝ) ^ n := by
              linarith [hθ.2, hφ₀.1]
            have h2' : ((k + 1 : ℕ) : ℝ) - (k₀ : ℝ) ≤ 1 := by
              have : k + 1 ≤ k₀ + 1 := by omega
              have : ((k + 1 : ℕ) : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at this ⊢; linarith
            rw [h4n_inv]
            calc θ - φ₀ ≤ (((k + 1 : ℕ) : ℝ) - k₀) / (4 : ℝ) ^ n := by rw [sub_div]; exact h1'
              _ ≤ 1 / (4 : ℝ) ^ n := div_le_div_of_nonneg_right h2' h4n_pos.le
              _ = ((4 : ℝ) ^ n)⁻¹ := one_div _
          linarith
        have hdb_eq : db = k₀ + M - k := by dsimp [db]; exact Nat.mod_eq_of_lt (by omega)
        have hd_add : d + k ≤ k₀ + M := by
          have : d ≤ db := min_le_right df db
          omega
        have hd_le : (d : ℝ) + (k : ℝ) ≤ (k₀ : ℝ) + (M : ℝ) := by exact_mod_cast hd_add
        have hgap : 1 + (k₀ : ℝ) / (4 : ℝ) ^ n - ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n ≤
            1 - (θ - φ₀) := by linarith [hθ.2, hφ₀.1]
        have hge : ((d : ℝ) - 1) * (4 : ℝ)⁻¹ ^ n ≤ -(θ - φ₀ - 1) := by
          rw [h4n_inv]; dsimp [M] at hd_le; push_cast at hgap hd_le ⊢
          have hmul := mul_le_mul_of_nonneg_right
            (show ((d : ℝ) - 1) ≤ (4 : ℝ) ^ n + k₀ - (k + 1) by linarith)
            (inv_nonneg.mpr h4n_pos.le)
          calc ((d : ℝ) - 1) * ((4 : ℝ) ^ n)⁻¹
              ≤ ((4 : ℝ) ^ n + k₀ - (k + 1)) * ((4 : ℝ) ^ n)⁻¹ := hmul
            _ = 1 + k₀ / (4 : ℝ) ^ n - (k + 1 : ℝ) / (4 : ℝ) ^ n := by field_simp [h4n_pos.ne']
            _ ≤ 1 - (θ - φ₀) := hgap
            _ = -(θ - φ₀ - 1) := by ring
        exact hge.trans (neg_le_abs _)

private lemma norm_unitCircleTurn_sub_ge_of_mem_block {n k k₀ : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {φ₀ : ℝ} (hz_eq : z = (‖z‖ : ℂ) * unitCircleTurn φ₀)
    (hk : k < 4 ^ n) (hk₀ : k₀ < 4 ^ n) (hne : k ≠ k₀)
    (hφ₀ : φ₀ ∈ Icc ((k₀ : ℝ) / (4 : ℝ) ^ n) (((k₀ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n))
    (h1r : 2 * (4 : ℝ)⁻¹ ^ n ≤ 1 - ‖z‖)
    {θ : ℝ} (hθ : θ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n)) :
    ((min ((k + 4 ^ n - k₀) % 4 ^ n) ((k₀ + 4 ^ n - k) % 4 ^ n) : ℕ) : ℝ) / 2 *
        (4 : ℝ)⁻¹ ^ n ≤
      ‖unitCircleTurn θ - z‖ := by
  obtain ⟨s, hs_le, hs_turn, hs_ge⟩ :=
    exists_shift_mem_Icc_half_sub_ge hn hk hk₀ hne hθ hφ₀
  have hge := norm_unitCircleTurn_add_sub_ge hz hz_eq hs_le
  rw [hs_turn] at hge
  calc ((min ((k + 4 ^ n - k₀) % 4 ^ n) ((k₀ + 4 ^ n - k) % 4 ^ n) : ℕ) : ℝ) / 2 *
          (4 : ℝ)⁻¹ ^ n
      = (2 * (4 : ℝ)⁻¹ ^ n +
          (((min ((k + 4 ^ n - k₀) % 4 ^ n) ((k₀ + 4 ^ n - k) % 4 ^ n) : ℕ) : ℝ) - 1) *
            (4 : ℝ)⁻¹ ^ n - (4 : ℝ)⁻¹ ^ n) / 2 := by ring
    _ ≤ ((1 - ‖z‖) + |s|) / 2 := by
        linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n by positivity]
    _ ≤ ‖unitCircleTurn θ - z‖ := hge

private lemma norm_paired_herglotzTurnDeriv_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32)
    {n : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hzeta : ∀ k : ℕ, k < 4 ^ n →
      ∀ θ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        (1 / 2 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ≤ ‖unitCircleTurn θ - z‖)
    (j p : ℕ) (hp : p < 2 * 4 ^ (n + j)) :
    let δ : ℝ := t ^ 4
    let F : ℕ → ℝ := fun k ↦
      32 * Real.pi * (4 : ℝ)⁻¹ ^ (n + j + 1) /
        (‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 * (1 - ‖z‖))
    ‖((quadWeightNode δ (2 * (n + j) + 2) (2 * p) -
        quadWeightNode δ (2 * (n + j) + 1) p : ℝ) : ℂ) *
        ∫ θ in (((2 * p : ℕ) : ℝ) / (2 : ℝ) ^ (2 * (n + j) + 2))..
          (((2 * p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * (n + j) + 2)),
          (herglotzTurnDeriv z θ -
            herglotzTurnDeriv z (θ + (2 : ℝ)⁻¹ ^ (2 * (n + j) + 2)))‖ ≤
      δ * quadWeightNode δ (2 * (n + j)) (p / 2) *
        ((4 : ℝ)⁻¹ ^ (n + j + 1) * F (p / 2 / 4 ^ j)) := by
  intro δ F
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ht2 : t ^ 2 ≤ (1 / 32) ^ 2 := by nlinarith
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_norm
  have hpow2' : (2 : ℝ) ^ (2 * (n + j) + 2) = (4 : ℝ) ^ (n + j + 1) := by
    rw [show 2 * (n + j) + 2 = 2 * (n + j + 1) by omega, pow_mul]; norm_num
  have hinv2' : (2 : ℝ)⁻¹ ^ (2 * (n + j) + 2) = (4 : ℝ)⁻¹ ^ (n + j + 1) := by
    rw [show 2 * (n + j) + 2 = 2 * (n + j + 1) by omega, pow_mul]; norm_num
  set F : ℕ → ℝ := fun k ↦
    32 * Real.pi * (4 : ℝ)⁻¹ ^ (n + j + 1) /
      (‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 * (1 - ‖z‖))
  have hk_lt : p / 2 / 4 ^ j < 4 ^ n := by
    have hp2 : p / 2 < 4 ^ (n + j) := by omega
    rw [pow_add, mul_comm (4 ^ n) (4 ^ j)] at hp2
    exact Nat.div_lt_of_lt_mul hp2
  set k : ℕ := p / 2 / 4 ^ j
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, quadWeightNode_odd,
    quadWeightNode_even_succ, show (2 * p) / 4 = p / 2 by omega]
  have hcoef : |quadWeightNode δ (2 * (n + j)) (p / 2) * (1 + δ * kahaneSign (2 * p)) -
      quadWeightNode δ (2 * (n + j)) (p / 2)| = δ * quadWeightNode δ (2 * (n + j)) (p / 2) := by
    rw [show quadWeightNode δ (2 * (n + j)) (p / 2) * (1 + δ * kahaneSign (2 * p)) -
        quadWeightNode δ (2 * (n + j)) (p / 2) =
        δ * quadWeightNode δ (2 * (n + j)) (p / 2) * kahaneSign (2 * p) by ring,
      abs_mul, abs_kahaneSign, mul_one,
      abs_of_nonneg (mul_nonneg hδ0 (quadWeightNode_pos hδ0 hδ1 _ _).le)]
  rw [hcoef, hpow2', hinv2']
  set a0 : ℝ := ((2 * p : ℕ) : ℝ) / (4 : ℝ) ^ (n + j + 1)
  set a1 : ℝ := ((2 * p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + j + 1)
  have ha01 : a0 ≤ a1 := by dsimp [a0, a1]; gcongr; omega
  have hlen : |a1 - a0| = (4 : ℝ)⁻¹ ^ (n + j + 1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha01)]; dsimp [a0, a1]; push_cast; rw [inv_pow]; ring
  set h : ℝ := (4 : ℝ)⁻¹ ^ (n + j + 1)
  have hh_nn : 0 ≤ h := by dsimp only [h]; positivity
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a0) (b := a1)
    (f := fun θ ↦ herglotzTurnDeriv z θ - herglotzTurnDeriv z (θ + h)) (C := F k)
    fun θ hθ ↦ by
      rw [Set.uIoc_of_le ha01] at hθ
      have hθ_cc : θ ∈ Icc a0 a1 := Set.Ioc_subset_Icc_self hθ
      have hsub : Icc θ (θ + h) ⊆
          Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n) := by
        intro s hs
        have h4p : (0 : ℝ) < (4 : ℝ) ^ (n + j + 1) := by positivity
        have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
        have hpowR : (4 : ℝ) ^ (n + j + 1) = (4 : ℝ) ^ n * (4 * (4 : ℝ) ^ j) := by
          rw [pow_add, pow_succ', pow_add]; ring
        have ha0_eq : (k : ℝ) / (4 : ℝ) ^ n ≤ a0 := by
          rw [div_le_div_iff₀ h4n h4p, hpowR]
          exact_mod_cast (by
            have h1 : k * 4 ^ j ≤ p / 2 := Nat.div_mul_le_self (p / 2) (4 ^ j)
            have h2 : p / 2 * 4 ≤ 2 * p := by omega
            nlinarith)
        have ha1_eq : a1 + h ≤ ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n := by
          have hval : a1 + h = ((2 * p + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + j + 1) := by
            dsimp [a1, h]; push_cast; rw [inv_pow]; ring
          rw [hval, div_le_div_iff₀ h4p h4n, hpowR]
          exact_mod_cast (by
            have h1 : p / 2 + 1 ≤ (k + 1) * 4 ^ j := by
              have := Nat.lt_div_mul_add (pow_pos (by omega : 0 < 4) j) (a := p / 2)
              dsimp [k]; nlinarith
            have h2 : 2 * p + 2 ≤ 4 * (p / 2 + 1) := by omega
            nlinarith)
        exact ⟨le_trans (ha0_eq.trans hθ_cc.1) hs.1,
          hs.2.trans (by linarith [hθ_cc.2, ha1_eq])⟩
      have hderiv_bd : ∀ s ∈ segment ℝ θ (θ + h),
          ‖deriv (herglotzTurnDeriv z) s‖ ≤
            32 * Real.pi /
              (‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 * (1 - ‖z‖)) := by
        intro s hs
        rw [segment_eq_Icc (by linarith [hh_nn])] at hs
        obtain ⟨hd, hnorm⟩ := norm_deriv_herglotzTurnDeriv_le hz s
        rw [hd.deriv]
        have h1 := hzeta k hk_lt s (hsub hs)
        have h2 := one_sub_norm_le_norm_unitCircleTurn_sub z s
        have hcube : (1 / 4 : ℝ) *
              ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 * (1 - ‖z‖) ≤
            ‖unitCircleTurn s - z‖ ^ 3 := by
          have hsq : (1 / 4 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 ≤
              ‖unitCircleTurn s - z‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) h1 2; linarith
          calc (1 / 4 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 * (1 - ‖z‖)
              ≤ ‖unitCircleTurn s - z‖ ^ 2 * ‖unitCircleTurn s - z‖ :=
                mul_le_mul hsq h2 h1z_pos.le (by positivity)
            _ = ‖unitCircleTurn s - z‖ ^ 3 := by ring
        have hpos_k : 0 < ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ :=
          norm_pos_iff.mpr (unitCircleTurn_sub_ne_zero hz _)
        have hden_pos : 0 < (1 / 4 : ℝ) *
            ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 * (1 - ‖z‖) :=
          mul_pos (mul_pos (by norm_num) (pow_pos hpos_k 2)) h1z_pos
        set D : ℝ := ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 * (1 - ‖z‖)
        have hD_pos : 0 < D := mul_pos (pow_pos hpos_k 2) h1z_pos
        calc ‖2 * (2 * Real.pi * Complex.I * unitCircleTurn s) *
                (-z - unitCircleTurn s) / (unitCircleTurn s - z) ^ 3‖
            ≤ 8 * Real.pi / ‖unitCircleTurn s - z‖ ^ 3 := hnorm
          _ ≤ 8 * Real.pi / ((1 / 4 : ℝ) * D) := by
              refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
              · simpa [D, mul_assoc] using hden_pos
              · simpa [D, mul_assoc] using hcube
          _ = 32 * Real.pi / D := by field_simp [hD_pos.ne']; norm_num
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (norm_deriv_herglotzTurnDeriv_le hz s).1.differentiableAt)
        (fun s hs ↦ hderiv_bd s (by rwa [segment_eq_Icc (by linarith [hh_nn])]))
        (convex_Icc θ (θ + h))
        (Set.left_mem_Icc.mpr (by linarith [hh_nn]))
        (Set.right_mem_Icc.mpr (by linarith [hh_nn]))
      rw [norm_sub_rev, show θ + h - θ = h by ring, Real.norm_of_nonneg hh_nn] at hmvt
      refine hmvt.trans_eq ?_
      dsimp only [F, h]
      exact div_mul_eq_mul_div _ _ _
  rw [hlen] at hbd
  exact mul_le_mul_of_nonneg_left (hbd.trans_eq (mul_comm _ _))
    (mul_nonneg hδ0 (quadWeightNode_pos hδ0 hδ1 _ _).le)

private lemma sum_range_two_mul' {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma norm_deriv_weightHerglotz_tail_step_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32)
    {n : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hstep_le : (4 : ℝ)⁻¹ ^ n ≤ t * (1 - ‖z‖))
    (hzeta : ∀ k : ℕ, k < 4 ^ n →
      ∀ θ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        (1 / 2 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ≤ ‖unitCircleTurn θ - z‖)
    (hre_sum : ∑ k ∈ Finset.range (4 ^ n),
      (4 / 9 : ℝ) * ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2) *
        quadWeightNode (t ^ 4) (2 * n) k * (4 : ℝ)⁻¹ ^ n ≤ (weightHerglotz (t ^ 4) z).re)
    (j : ℕ) :
    (1 - ‖z‖ ^ 2) *
        ‖deriv (dyadicHerglotzDiff (quadWeightNode (t ^ 4)) (2 * (n + j) + 1)) z‖ ≤
      (9 * Real.pi * t ^ 4 * t * (weightHerglotz (t ^ 4) z).re) * (4 : ℝ)⁻¹ ^ j := by
  set δ : ℝ := t ^ 4
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ht2 : t ^ 2 ≤ (1 / 32) ^ 2 := by nlinarith
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_norm
  have h1zsq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [deriv_dyadicHerglotzDiff_eq_paired (isDyadicMartingale_quadWeightNode δ) (2 * (n + j) + 1) hz]
  have hpow2 : 2 ^ (2 * (n + j) + 1) = 2 * 4 ^ (n + j) := by rw [pow_succ', pow_mul]; norm_num
  set F : ℕ → ℝ := fun k ↦
    32 * Real.pi * (4 : ℝ)⁻¹ ^ (n + j + 1) /
      (‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 * (1 - ‖z‖))
  have hsum_le : ‖∑ p ∈ Finset.range (2 ^ (2 * (n + j) + 1)), _‖ ≤ _ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦
      norm_paired_herglotzTurnDeriv_le ht0 ht1 hz hzeta j p (hpow2 ▸ Finset.mem_range.mp hp))
  have hcollapse : ∑ p ∈ Finset.range (2 ^ (2 * (n + j) + 1)),
        δ * quadWeightNode δ (2 * (n + j)) (p / 2) *
          ((4 : ℝ)⁻¹ ^ (n + j + 1) * F (p / 2 / 4 ^ j)) =
      δ * (4 : ℝ)⁻¹ ^ (n + j + 1) * (2 * (4 : ℝ) ^ j) *
        ∑ k ∈ Finset.range (4 ^ n), quadWeightNode δ (2 * n) k * F k := by
    rw [hpow2, sum_range_two_mul']
    simp_rw [show ∀ u : ℕ, (2 * u) / 2 = u by omega,
      show ∀ u : ℕ, (2 * u + 1) / 2 = u by omega, ← two_mul]
    rw [show 4 ^ (n + j) = 4 ^ n * 4 ^ j by rw [pow_add]]
    have hbij : ∑ u ∈ Finset.range (4 ^ n * 4 ^ j),
          2 * (δ * quadWeightNode δ (2 * (n + j)) u * ((4 : ℝ)⁻¹ ^ (n + j + 1) * F (u / 4 ^ j))) =
        ∑ k ∈ Finset.range (4 ^ n), ∑ q ∈ Finset.range (4 ^ j),
          2 * (δ * quadWeightNode δ (2 * (n + j)) (4 ^ j * k + q) *
            ((4 : ℝ)⁻¹ ^ (n + j + 1) * F k)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij' (fun u _ ↦ (u / 4 ^ j, u % 4 ^ j)) (fun x _ ↦ 4 ^ j * x.1 + x.2)
        ?_ ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_range] at hu
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)),
          Finset.mem_range.mpr (Nat.mod_lt u (pow_pos (by omega) j))⟩
      · rintro ⟨k, q⟩ hx; rcases Finset.mem_product.mp hx with ⟨hk, hq⟩
        rw [Finset.mem_range] at hk hq ⊢; nlinarith
      · intro u _; dsimp; exact Nat.div_add_mod u (4 ^ j)
      · rintro ⟨k, q⟩ hx; rcases Finset.mem_product.mp hx with ⟨_, hq⟩
        rw [Finset.mem_range] at hq
        have h4p : 0 < 4 ^ j := pow_pos (by omega) j
        ext <;> dsimp
        · rw [Nat.mul_add_div h4p, Nat.div_eq_of_lt hq, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
      · intro u _; dsimp
        rw [Nat.div_add_mod]
    rw [hbij]
    have hinner : ∀ k ∈ Finset.range (4 ^ n),
        ∑ q ∈ Finset.range (4 ^ j),
          2 * (δ * quadWeightNode δ (2 * (n + j)) (4 ^ j * k + q) *
            ((4 : ℝ)⁻¹ ^ (n + j + 1) * F k)) =
          δ * (4 : ℝ)⁻¹ ^ (n + j + 1) * (2 * (4 : ℝ) ^ j) *
            (quadWeightNode δ (2 * n) k * F k) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hfact : ∀ q ∈ Finset.range (4 ^ j),
          2 * (δ * quadWeightNode δ (2 * (n + j)) (4 ^ j * k + q) *
            ((4 : ℝ)⁻¹ ^ (n + j + 1) * F k)) =
          (2 * δ * (4 : ℝ)⁻¹ ^ (n + j + 1) * F k) *
            quadWeightNode δ (2 * (n + j)) (4 ^ j * k + q) := fun q _ ↦ by ring
      rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, sum_descendants_quadWeightNode δ n j k hk]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hpow_j : (4 : ℝ) ^ j * (4 : ℝ)⁻¹ ^ (n + j + 1) = (4 : ℝ)⁻¹ ^ (n + 1) := by
    rw [show n + j + 1 = n + (j + 1) by omega, pow_add ((4 : ℝ)⁻¹) n (j + 1),
      pow_add ((4 : ℝ)⁻¹) j 1, pow_one, pow_add ((4 : ℝ)⁻¹) n 1, pow_one]
    have h4j : (4 : ℝ) ^ j * (4 : ℝ)⁻¹ ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    calc (4 : ℝ) ^ j * ((4 : ℝ)⁻¹ ^ n * ((4 : ℝ)⁻¹ ^ j * 4⁻¹))
        = ((4 : ℝ) ^ j * (4 : ℝ)⁻¹ ^ j) * ((4 : ℝ)⁻¹ ^ n * 4⁻¹) := by ring
      _ = (4 : ℝ)⁻¹ ^ n * 4⁻¹ := by rw [h4j, one_mul]
  have hpow_j2 : (4 : ℝ)⁻¹ ^ (n + j + 1) = (4 : ℝ)⁻¹ ^ j * (4 : ℝ)⁻¹ ^ (n + 1) := by
    rw [pow_add, pow_add, pow_one]; ring
  have hterm_re : ∀ k ∈ Finset.range (4 ^ n),
      (1 - ‖z‖ ^ 2) * (quadWeightNode δ (2 * n) k * F k) ≤
        (18 * Real.pi * (4 : ℝ)⁻¹ ^ j / (1 - ‖z‖)) *
          ((4 / 9 : ℝ) * ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2) *
            quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n) := fun k _ ↦ by
    have h4n_inv : (4 : ℝ)⁻¹ ^ (n + 1) = (4 : ℝ)⁻¹ ^ n * 4⁻¹ := by rw [pow_succ]
    dsimp [F]; rw [hpow_j2, h4n_inv]
    have hpos_k : 0 < ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ :=
      norm_pos_iff.mpr (unitCircleTurn_sub_ne_zero hz _)
    have h4n_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    set Nz : ℝ := ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2
    have hle_eq : (1 - ‖z‖ ^ 2) * (quadWeightNode δ (2 * n) k *
        (32 * Real.pi * ((4 : ℝ)⁻¹ ^ j * ((4 : ℝ)⁻¹ ^ n * 4⁻¹)) /
          (Nz * (1 - ‖z‖)))) =
        (18 * Real.pi * (4 : ℝ)⁻¹ ^ j / (1 - ‖z‖)) *
          ((4 / 9 : ℝ) * ((1 - ‖z‖ ^ 2) / Nz) *
            quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n) := by
      simp_rw [inv_pow]
      field_simp [hpos_k.ne', h1z_pos.ne', h4n_ne]
      ring
    exact hle_eq.le
  have hsum_bound : (1 - ‖z‖ ^ 2) *
      (δ * (4 : ℝ)⁻¹ ^ (n + j + 1) * (2 * (4 : ℝ) ^ j) *
        ∑ k ∈ Finset.range (4 ^ n), quadWeightNode δ (2 * n) k * F k) ≤
      (9 * Real.pi * δ * t * (weightHerglotz δ z).re) * (4 : ℝ)⁻¹ ^ j := by
    have h4n1 : (4 : ℝ)⁻¹ ^ (n + 1) / (1 - ‖z‖) ≤ t / 4 := by
      rw [pow_succ, div_le_iff₀ h1z_pos]; nlinarith
    have hre_nn : 0 ≤ (weightHerglotz δ z).re := weightHerglotz_re_nonneg hδ0 hδ1 hz
    calc (1 - ‖z‖ ^ 2) * (δ * (4 : ℝ)⁻¹ ^ (n + j + 1) * (2 * (4 : ℝ) ^ j) *
            ∑ k ∈ Finset.range (4 ^ n), quadWeightNode δ (2 * n) k * F k)
        = δ * (2 * ((4 : ℝ) ^ j * (4 : ℝ)⁻¹ ^ (n + j + 1))) *
            ∑ k ∈ Finset.range (4 ^ n), (1 - ‖z‖ ^ 2) * (quadWeightNode δ (2 * n) k * F k) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ δ * (2 * (4 : ℝ)⁻¹ ^ (n + 1)) *
            ((18 * Real.pi * (4 : ℝ)⁻¹ ^ j / (1 - ‖z‖)) *
              (weightHerglotz δ z).re) := by
          rw [hpow_j]
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm_re).trans ?_) (by positivity)
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hre_sum (by positivity)
      _ = (36 * Real.pi * δ * ((4 : ℝ)⁻¹ ^ (n + 1) / (1 - ‖z‖)) *
            (weightHerglotz δ z).re) * (4 : ℝ)⁻¹ ^ j := by ring
      _ ≤ (36 * Real.pi * δ * (t / 4) * (weightHerglotz δ z).re) * (4 : ℝ)⁻¹ ^ j := by
          gcongr
      _ = (9 * Real.pi * δ * t * (weightHerglotz δ z).re) * (4 : ℝ)⁻¹ ^ j := by ring
  exact (mul_le_mul_of_nonneg_left (hsum_le.trans_eq hcollapse) h1zsq_pos.le).trans hsum_bound

private lemma norm_deriv_weightHerglotz_tail_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32)
    {n : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hstep_le : (4 : ℝ)⁻¹ ^ n ≤ t * (1 - ‖z‖))
    (hzeta : ∀ k : ℕ, k < 4 ^ n →
      ∀ θ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        (1 / 2 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ≤ ‖unitCircleTurn θ - z‖)
    (hre_sum : ∑ k ∈ Finset.range (4 ^ n),
      (4 / 9 : ℝ) * ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2) *
        quadWeightNode (t ^ 4) (2 * n) k * (4 : ℝ)⁻¹ ^ n ≤ (weightHerglotz (t ^ 4) z).re) :
    (1 - ‖z‖ ^ 2) *
        ‖deriv (weightHerglotz (t ^ 4)) z -
          deriv (dyadicHerglotzStage (quadWeightNode (t ^ 4)) (2 * n)) z‖ ≤
      40 * t ^ 2 * (weightHerglotz (t ^ 4) z).re := by
  set δ : ℝ := t ^ 4
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ht2 : t ^ 2 ≤ (1 / 32) ^ 2 := by nlinarith
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith
  have h1zsq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hhs := hasSum_deriv_tail_weightHerglotz hδ0 hδ1 (2 * n) hz
  have hnorm_sum : ∀ N : ℕ, (1 - ‖z‖ ^ 2) *
      ‖∑ j ∈ Finset.range (2 * N), deriv (dyadicHerglotzDiff (quadWeightNode δ) (2 * n + j)) z‖ ≤
      12 * Real.pi * δ * t * (weightHerglotz δ z).re := by
    intro N
    rw [sum_range_two_mul']
    have heven_zero :
        ∀ j : ℕ, deriv (dyadicHerglotzDiff (quadWeightNode δ) (2 * n + 2 * j)) z = 0 :=
      fun j ↦ by
        rw [show 2 * n + 2 * j = 2 * (n + j) by omega]
        exact deriv_dyadicHerglotzDiff_quadWeight_even δ (n + j) hz
    simp_rw [heven_zero, zero_add, show ∀ j : ℕ, 2 * n + (2 * j + 1) = 2 * (n + j) + 1 by omega]
    have hsum_j := norm_sum_le (Finset.range N)
      fun j ↦ deriv (dyadicHerglotzDiff (quadWeightNode δ) (2 * (n + j) + 1)) z
    have hgeom : ∑ j ∈ Finset.range N, (4 : ℝ)⁻¹ ^ j ≤ 4 / 3 := by
      have hts := (summable_geometric_of_lt_one (by positivity)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).sum_le_tsum (Finset.range N) (fun j _ ↦ by positivity)
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1)] at hts
      norm_num at hts; simpa [one_div] using hts
    calc (1 - ‖z‖ ^ 2) * ‖∑ j ∈ Finset.range N,
            deriv (dyadicHerglotzDiff (quadWeightNode δ) (2 * (n + j) + 1)) z‖
        ≤ ∑ j ∈ Finset.range N, (1 - ‖z‖ ^ 2) *
            ‖deriv (dyadicHerglotzDiff (quadWeightNode δ) (2 * (n + j) + 1)) z‖ :=
          (mul_le_mul_of_nonneg_left hsum_j h1zsq_pos.le).trans_eq (Finset.mul_sum ..)
      _ ≤ ∑ j ∈ Finset.range N, (9 * Real.pi * δ * t * (weightHerglotz δ z).re) * (4 : ℝ)⁻¹ ^ j :=
          Finset.sum_le_sum fun j _ ↦
            norm_deriv_weightHerglotz_tail_step_le ht0 ht1 hz hstep_le hzeta hre_sum j
      _ = (9 * Real.pi * δ * t * (weightHerglotz δ z).re) *
            ∑ j ∈ Finset.range N, (4 : ℝ)⁻¹ ^ j := by rw [← Finset.mul_sum]
      _ ≤ (9 * Real.pi * δ * t * (weightHerglotz δ z).re) * (4 / 3) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hδ0)
            ht0.le) (weightHerglotz_re_nonneg hδ0 hδ1 hz))
      _ = 12 * Real.pi * δ * t * (weightHerglotz δ z).re := by ring
  have htend : Tendsto (fun N : ℕ ↦ (1 - ‖z‖ ^ 2) *
      ‖∑ j ∈ Finset.range (2 * N), deriv (dyadicHerglotzDiff (quadWeightNode δ) (2 * n + j)) z‖)
      atTop (𝓝 ((1 - ‖z‖ ^ 2) *
        ‖deriv (weightHerglotz δ) z - deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z‖)) :=
    ((hhs.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)).norm.const_mul
      (1 - ‖z‖ ^ 2))
  have hfinal := le_of_tendsto htend (Eventually.of_forall hnorm_sum)
  have hre_nn : 0 ≤ (weightHerglotz δ z).re := weightHerglotz_re_nonneg hδ0 hδ1 hz
  have hδt : δ * t ≤ t ^ 2 := by dsimp [δ]; nlinarith [pow_nonneg ht0.le 2]
  have hpi : 12 * Real.pi ≤ 40 := by linarith [Real.pi_lt_d2]
  calc (1 - ‖z‖ ^ 2) * ‖deriv (weightHerglotz δ) z -
          deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z‖
      ≤ 12 * Real.pi * (δ * t) * (weightHerglotz δ z).re := by linarith [hfinal]
    _ ≤ 40 * (δ * t) * (weightHerglotz δ z).re := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpi (mul_nonneg hδ0 ht0.le)) hre_nn
    _ ≤ 40 * t ^ 2 * (weightHerglotz δ z).re := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδt (by norm_num)) hre_nn

private lemma quadWeightNode_center_le_re {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32)
    {n k₀ : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hk₀ : k₀ < 4 ^ n)
    (hstep_le : (4 : ℝ)⁻¹ ^ n ≤ t * (1 - ‖z‖))
    (hstep_gt : t * (1 - ‖z‖) < 4 * (4 : ℝ)⁻¹ ^ n)
    {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Icc ((k₀ : ℝ) / (4 : ℝ) ^ n) (((k₀ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n))
    (hz_eq : z = (‖z‖ : ℂ) * unitCircleTurn φ₀)
    (hre_sum : ∑ k ∈ Finset.range (4 ^ n),
      (4 / 9 : ℝ) * ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2) *
        quadWeightNode (t ^ 4) (2 * n) k * (4 : ℝ)⁻¹ ^ n ≤ (weightHerglotz (t ^ 4) z).re) :
    quadWeightNode (t ^ 4) (2 * n) k₀ ≤ (36 / t) * (weightHerglotz (t ^ 4) z).re := by
  set δ : ℝ := t ^ 4
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ht2 : t ^ 2 ≤ (1 / 32) ^ 2 := by nlinarith
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hdist_k0 : ‖unitCircleTurn ((k₀ : ℝ) / (4 : ℝ) ^ n) - z‖ ≤ 2 * (1 - ‖z‖) := by
    have h1 : ‖unitCircleTurn ((k₀ : ℝ) / (4 : ℝ) ^ n) - unitCircleTurn φ₀‖ ≤
        2 * Real.pi * (4 : ℝ)⁻¹ ^ n := by
      refine (norm_unitCircleTurn_sub_le _ _).trans ?_
      have hdiff : |(k₀ : ℝ) / (4 : ℝ) ^ n - φ₀| ≤ (4 : ℝ)⁻¹ ^ n := by
        rw [abs_le, inv_pow]; constructor <;> linarith [hφ₀.1, hφ₀.2,
          show (((k₀ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n - (k₀ : ℝ) / (4 : ℝ) ^ n = ((4 : ℝ) ^ n)⁻¹) by
            push_cast; ring]
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    have h2 : ‖unitCircleTurn φ₀ - z‖ = 1 - ‖z‖ := by
      have hfac : unitCircleTurn φ₀ - z = unitCircleTurn φ₀ * ((1 : ℂ) - (‖z‖ : ℂ)) := by
        conv_lhs => rhs; rw [hz_eq]
        ring
      rw [hfac, norm_mul, norm_unitCircleTurn, one_mul,
        show (1 : ℂ) - (‖z‖ : ℂ) = ((1 - ‖z‖ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1z_pos.le]
    have htri := norm_add_le (unitCircleTurn ((k₀ : ℝ) / (4 : ℝ) ^ n) - unitCircleTurn φ₀)
      (unitCircleTurn φ₀ - z)
    rw [sub_add_sub_cancel] at htri
    have hpi : 2 * Real.pi * (4 : ℝ)⁻¹ ^ n ≤ 1 - ‖z‖ := by
      have : 2 * Real.pi * t ≤ 1 := by nlinarith [Real.pi_lt_d2]
      nlinarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ n by positivity]
    linarith
  have hterm_single : (4 / 9 : ℝ) *
        ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k₀ : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2) *
      quadWeightNode δ (2 * n) k₀ * (4 : ℝ)⁻¹ ^ n ≤ (weightHerglotz δ z).re := by
    refine le_trans ?_ hre_sum
    exact Finset.single_le_sum (f := fun k : ℕ ↦ (4 / 9 : ℝ) *
        ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2) *
        quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n)
      (fun k _ ↦ by
        have := (quadWeightNode_pos hδ0 hδ1 (2 * n) k).le
        have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        positivity) (Finset.mem_range.mpr hk₀)
  have hk0_pos : 0 < ‖unitCircleTurn ((k₀ : ℝ) / (4 : ℝ) ^ n) - z‖ :=
    norm_pos_iff.mpr (unitCircleTurn_sub_ne_zero hz _)
  have hsq_le : ‖unitCircleTurn ((k₀ : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 ≤ 4 * (1 - ‖z‖) ^ 2 := by
    calc ‖unitCircleTurn ((k₀ : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2
        ≤ (2 * (1 - ‖z‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist_k0 2
      _ = 4 * (1 - ‖z‖) ^ 2 := by ring
  have hc0_nn : 0 ≤ quadWeightNode δ (2 * n) k₀ := (quadWeightNode_pos hδ0 hδ1 (2 * n) k₀).le
  have h1 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1sq_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have h2 : (1 - ‖z‖) / (4 * (1 - ‖z‖) ^ 2) ≤
      (1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k₀ : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 :=
    div_le_div₀ h1sq_nn h1 (pow_pos hk0_pos 2) hsq_le
  have h3 : (4 / 9 : ℝ) * ((1 - ‖z‖) / (4 * (1 - ‖z‖) ^ 2)) *
      quadWeightNode δ (2 * n) k₀ * (4 : ℝ)⁻¹ ^ n ≤ (weightHerglotz δ z).re :=
    le_trans (by gcongr) hterm_single
  have h4 : (4 / 9 : ℝ) * ((1 - ‖z‖) / (4 * (1 - ‖z‖) ^ 2)) * (4 : ℝ)⁻¹ ^ n =
      ((4 : ℝ)⁻¹ ^ n / (1 - ‖z‖)) / 9 := by field_simp [h1z_pos.ne']
  have h5 : t / 36 ≤ ((4 : ℝ)⁻¹ ^ n / (1 - ‖z‖)) / 9 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num),
      show t * 9 = (t * (1 - ‖z‖)) * 9 / (1 - ‖z‖) by field_simp [h1z_pos.ne'],
      show (4 : ℝ)⁻¹ ^ n / (1 - ‖z‖) * 36 = (36 * (4 : ℝ)⁻¹ ^ n) / (1 - ‖z‖) by ring]
    exact div_le_div_of_nonneg_right (by linarith) h1z_pos.le
  have hlb : (t / 36) * quadWeightNode δ (2 * n) k₀ ≤ (weightHerglotz δ z).re := by
    calc (t / 36) * quadWeightNode δ (2 * n) k₀
        ≤ (((4 : ℝ)⁻¹ ^ n / (1 - ‖z‖)) / 9) * quadWeightNode δ (2 * n) k₀ :=
          mul_le_mul_of_nonneg_right h5 hc0_nn
      _ = (4 / 9 : ℝ) * ((1 - ‖z‖) / (4 * (1 - ‖z‖) ^ 2)) *
            quadWeightNode δ (2 * n) k₀ * (4 : ℝ)⁻¹ ^ n := by rw [← h4]; ring
      _ ≤ (weightHerglotz δ z).re := h3
  rw [div_mul_eq_mul_div, le_div_iff₀ ht0]; nlinarith

private lemma sum_ico_dmin_le_eight (N k₀ : ℕ) (hk₀ : k₀ < N) :
    ∑ k ∈ (Finset.range N).erase k₀,
      Real.sqrt ((min ((k + N - k₀) % N) ((k₀ + N - k) % N) : ℕ) : ℝ) /
        ((min ((k + N - k₀) % N) ((k₀ + N - k) % N) : ℕ) : ℝ) ^ 2 ≤ 8 := by
  set df : ℕ → ℕ := fun k ↦ (k + N - k₀) % N
  set db : ℕ → ℕ := fun k ↦ (k₀ + N - k) % N
  have hpt : ∀ k ∈ (Finset.range N).erase k₀,
      Real.sqrt (min (df k : ℝ) (db k : ℝ)) / (min (df k : ℝ) (db k : ℝ)) ^ 2 ≤
        Real.sqrt (df k : ℝ) / (df k : ℝ) ^ 2 + Real.sqrt (db k : ℝ) / (db k : ℝ) ^ 2 := by
    intro k _
    rcases le_or_gt (df k) (db k) with h | h
    · rw [min_eq_left (by exact_mod_cast h)]
      linarith [show (0 : ℝ) ≤ Real.sqrt (db k : ℝ) / (db k : ℝ) ^ 2 by positivity]
    · rw [min_eq_right (by exact_mod_cast h.le)]
      linarith [show (0 : ℝ) ≤ Real.sqrt (df k : ℝ) / (df k : ℝ) ^ 2 by positivity]
  have hdf_sum : ∑ k ∈ (Finset.range N).erase k₀, Real.sqrt (df k : ℝ) / (df k : ℝ) ^ 2 ≤
      ∑ d ∈ Finset.Ico 1 N, Real.sqrt (d : ℝ) / (d : ℝ) ^ 2 := by
    refine Finset.sum_le_sum_of_injOn df ?_ ?_ (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hk₁ hk₂
      dsimp [df] at heq
      by_cases h1 : k₀ ≤ k₁ <;> by_cases h2 : k₀ ≤ k₂
      · rw [show k₁ + N - k₀ = (k₁ - k₀) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega),
          show k₂ + N - k₀ = (k₂ - k₀) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [show k₁ + N - k₀ = (k₁ - k₀) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show k₂ + N - k₀ = (k₂ - k₀) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rcases Finset.mem_erase.mp hk with ⟨hne, hk_rg⟩
      rw [Finset.mem_range] at hk_rg
      exact Finset.mem_Ico.mpr ⟨(circDist_pos_bounds hk_rg hk₀ hne).1, Nat.mod_lt _ (by omega)⟩
  have hdb_sum : ∑ k ∈ (Finset.range N).erase k₀, Real.sqrt (db k : ℝ) / (db k : ℝ) ^ 2 ≤
      ∑ d ∈ Finset.Ico 1 N, Real.sqrt (d : ℝ) / (d : ℝ) ^ 2 := by
    refine Finset.sum_le_sum_of_injOn db ?_ ?_ (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hk₁ hk₂
      dsimp [db] at heq
      by_cases h1 : k₁ ≤ k₀ <;> by_cases h2 : k₂ ≤ k₀
      · rw [show k₀ + N - k₁ = (k₀ - k₁) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega),
          show k₀ + N - k₂ = (k₀ - k₂) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [show k₀ + N - k₁ = (k₀ - k₁) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show k₀ + N - k₂ = (k₀ - k₂) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rcases Finset.mem_erase.mp hk with ⟨hne, hk_rg⟩
      rw [Finset.mem_range] at hk_rg
      exact Finset.mem_Ico.mpr ⟨(circDist_pos_bounds hk_rg hk₀ hne).2.1, Nat.mod_lt _ (by omega)⟩
  have hcast : ∀ k : ℕ, Real.sqrt ((min ((k + N - k₀) % N) ((k₀ + N - k) % N) : ℕ) : ℝ) /
        ((min ((k + N - k₀) % N) ((k₀ + N - k) % N) : ℕ) : ℝ) ^ 2 =
      Real.sqrt (min (df k : ℝ) (db k : ℝ)) / (min (df k : ℝ) (db k : ℝ)) ^ 2 := fun k ↦ by
    dsimp only [df, db]; rw [Nat.cast_min]
  simp_rw [hcast]
  calc ∑ k ∈ (Finset.range N).erase k₀,
          Real.sqrt (min (df k : ℝ) (db k : ℝ)) / (min (df k : ℝ) (db k : ℝ)) ^ 2
      ≤ ∑ k ∈ (Finset.range N).erase k₀,
          (Real.sqrt (df k : ℝ) / (df k : ℝ) ^ 2 + Real.sqrt (db k : ℝ) / (db k : ℝ) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = ∑ k ∈ (Finset.range N).erase k₀, Real.sqrt (df k : ℝ) / (df k : ℝ) ^ 2 +
          ∑ k ∈ (Finset.range N).erase k₀, Real.sqrt (db k : ℝ) / (db k : ℝ) ^ 2 :=
        Finset.sum_add_distrib
    _ ≤ 4 + 4 := add_le_add (hdf_sum.trans (sum_ico_sqrt_div_sq_le _))
          (hdb_sum.trans (sum_ico_sqrt_div_sq_le _))
    _ = 8 := by norm_num

private lemma deriv_stage_eq_sum_erase {δ : ℝ} (n k₀ : ℕ) (hk₀ : k₀ < 4 ^ n)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z =
      ∑ k ∈ (Finset.range (4 ^ n)).erase k₀,
        ((quadWeightNode δ (2 * n) k - quadWeightNode δ (2 * n) k₀ : ℝ) : ℂ) *
          ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
            herglotzTurnDeriv z θ := by
  set c₀ : ℝ := quadWeightNode δ (2 * n) k₀
  rw [(hasDerivAt_dyadicHerglotzStage (quadWeightNode δ) (2 * n) hz).deriv,
    show 2 ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num,
    show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num]
  have hzero : (c₀ : ℂ) * (∑ k ∈ Finset.range (4 ^ n),
      ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        herglotzTurnDeriv z θ) = 0 := by
    have hsplit : ∑ k ∈ Finset.range (4 ^ n),
        ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
          herglotzTurnDeriv z θ = ∫ θ in (0 : ℝ)..1, herglotzTurnDeriv z θ := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := fun k : ℕ ↦ (k : ℝ) / (4 : ℝ) ^ n) (f := herglotzTurnDeriv z) (n := 4 ^ n)
        fun k _ ↦ (continuous_herglotzTurnDeriv hz).intervalIntegrable _ _
      simpa [div_self (show (4 : ℝ) ^ n ≠ 0 by positivity)] using hadj
    rw [hsplit, integral_herglotzTurnDeriv_zero hz, mul_zero]
  have hsub : ∑ k ∈ Finset.range (4 ^ n), ((quadWeightNode δ (2 * n) k : ℂ) *
        ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
          herglotzTurnDeriv z θ) =
      ∑ k ∈ Finset.range (4 ^ n), ((quadWeightNode δ (2 * n) k - c₀ : ℝ) : ℂ) *
        ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
          herglotzTurnDeriv z θ := by
    have heq : ∀ k ∈ Finset.range (4 ^ n),
        ((quadWeightNode δ (2 * n) k : ℂ) *
          ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
            herglotzTurnDeriv z θ) -
        ((c₀ : ℂ) *
          ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
            herglotzTurnDeriv z θ) =
        ((quadWeightNode δ (2 * n) k - c₀ : ℝ) : ℂ) *
          ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
            herglotzTurnDeriv z θ := fun k _ ↦ by push_cast; ring
    rw [← Finset.sum_congr rfl heq, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, sub_zero]
  rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk₀)]
  simp [c₀]

private lemma norm_deriv_weightHerglotz_head_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32)
    {n : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hn : 1 ≤ n)
    (hstep_le : (4 : ℝ)⁻¹ ^ n ≤ t * (1 - ‖z‖))
    (hstep_gt : t * (1 - ‖z‖) < 4 * (4 : ℝ)⁻¹ ^ n)
    {φ₀ : ℝ} (hφ₀_Ico : φ₀ ∈ Ico (0 : ℝ) 1) (hz_eq : z = (‖z‖ : ℂ) * unitCircleTurn φ₀)
    (hre_sum : ∑ k ∈ Finset.range (4 ^ n),
      (4 / 9 : ℝ) * ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2) *
        quadWeightNode (t ^ 4) (2 * n) k * (4 : ℝ)⁻¹ ^ n ≤ (weightHerglotz (t ^ 4) z).re) :
    (1 - ‖z‖ ^ 2) * ‖deriv (dyadicHerglotzStage (quadWeightNode (t ^ 4)) (2 * n)) z‖ ≤
      1200000 * t ^ 2 * (weightHerglotz (t ^ 4) z).re := by
  set δ : ℝ := t ^ 4
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ht2 : t ^ 2 ≤ (1 / 32) ^ 2 := by nlinarith
  have hδ32 : δ ≤ 1 / 32 := by dsimp [δ]; nlinarith
  have hδ1 : δ < 1 := by linarith
  have h1zsq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  set k₀ : ℕ := ⌊φ₀ * (4 : ℝ) ^ n⌋₊
  have hk₀_lt : k₀ < 4 ^ n := by
    refine (Nat.floor_lt (mul_nonneg hφ₀_Ico.1 (by positivity))).mpr ?_
    have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    simpa [one_mul] using mul_lt_mul_of_pos_right hφ₀_Ico.2 h4n_pos
  have hφ₀_mem : φ₀ ∈ Icc ((k₀ : ℝ) / (4 : ℝ) ^ n) (((k₀ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n) := by
    have h4p : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    refine ⟨(div_le_iff₀ h4p).mpr (Nat.floor_le (mul_nonneg hφ₀_Ico.1 h4p.le)),
      (le_div_iff₀ h4p).mpr ?_⟩
    push_cast; exact (Nat.lt_floor_add_one (φ₀ * (4 : ℝ) ^ n)).le
  set c₀ : ℝ := quadWeightNode δ (2 * n) k₀
  have hc₀_le :=
    quadWeightNode_center_le_re ht0 ht1 hz hk₀_lt hstep_le hstep_gt hφ₀_mem hz_eq hre_sum
  rw [deriv_stage_eq_sum_erase n k₀ hk₀_lt hz]
  have h1r_ge : 2 * (4 : ℝ)⁻¹ ^ n ≤ 1 - ‖z‖ := by
    have : 2 * t ≤ 1 := by linarith
    nlinarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ n by positivity]
  set dmin : ℕ → ℕ := fun k ↦ min ((k + 4 ^ n - k₀) % 4 ^ n) ((k₀ + 4 ^ n - k) % 4 ^ n)
  have hterm_le : ∀ k ∈ (Finset.range (4 ^ n)).erase k₀,
      (1 - ‖z‖ ^ 2) * ‖((quadWeightNode δ (2 * n) k - c₀ : ℝ) : ℂ) *
          ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
            herglotzTurnDeriv z θ‖ ≤
        (150000 * (δ / t ^ 2) * (weightHerglotz δ z).re) *
          (Real.sqrt (dmin k : ℝ) / (dmin k : ℝ) ^ 2) := fun k hk ↦ by
    rcases Finset.mem_erase.mp hk with ⟨hne, hk_rg⟩
    rw [Finset.mem_range] at hk_rg
    obtain ⟨hdf, hdb, _⟩ := circDist_pos_bounds hk_rg hk₀_lt hne
    have hd_pos : 1 ≤ dmin k := Nat.le_min.mpr ⟨hdf, hdb⟩
    have hc_diff : |quadWeightNode δ (2 * n) k - c₀| ≤ 64 * δ * Real.sqrt (dmin k : ℝ) * c₀ := by
      have hc0_pos : 0 < c₀ := quadWeightNode_pos hδ0 hδ1 (2 * n) k₀
      have hrat := quadWeightNode_ratio_sub_one_le hδ0 hδ32 hn hk_rg hk₀_lt hne
      rw [show quadWeightNode δ (2 * n) k - c₀ =
          (quadWeightNode δ (2 * n) k / c₀ - 1) * c₀ by field_simp [hc0_pos.ne'],
        abs_mul, abs_of_pos hc0_pos]
      exact mul_le_mul_of_nonneg_right hrat hc0_pos.le
    set a0 : ℝ := (k : ℝ) / (4 : ℝ) ^ n
    set a1 : ℝ := ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n
    have ha01 : a0 ≤ a1 := by dsimp [a0, a1]; gcongr; omega
    have hlen : |a1 - a0| = (4 : ℝ)⁻¹ ^ n := by
      rw [abs_of_nonneg (sub_nonneg.mpr ha01)]; dsimp [a0, a1]; push_cast; rw [inv_pow]; ring
    have hint_le : ‖∫ θ in a0..a1, herglotzTurnDeriv z θ‖ ≤
        8 / ((dmin k : ℝ) ^ 2 * (4 : ℝ)⁻¹ ^ n) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a0) (b := a1)
        (f := herglotzTurnDeriv z)
        (C := 8 / ((dmin k : ℝ) ^ 2 * ((4 : ℝ)⁻¹ ^ n) ^ 2)) fun θ hθ ↦ by
          rw [Set.uIoc_of_le ha01] at hθ
          have hθ_cc : θ ∈ Icc a0 a1 := Set.Ioc_subset_Icc_self hθ
          have hlow := norm_unitCircleTurn_sub_ge_of_mem_block hn hz hz_eq hk_rg hk₀_lt hne
            hφ₀_mem h1r_ge hθ_cc
          have hlow' : (dmin k : ℝ) / 2 * (4 : ℝ)⁻¹ ^ n ≤ ‖unitCircleTurn θ - z‖ := hlow
          have hlow_pos : 0 < (dmin k : ℝ) / 2 * (4 : ℝ)⁻¹ ^ n := by
            have : (0 : ℝ) < (dmin k : ℝ) := by exact_mod_cast hd_pos
            positivity
          have hsq : ((dmin k : ℝ) ^ 2 / 4) * ((4 : ℝ)⁻¹ ^ n) ^ 2 ≤ ‖unitCircleTurn θ - z‖ ^ 2 := by
            have := pow_le_pow_left₀ hlow_pos.le hlow' 2; linarith
          rw [herglotzTurnDeriv_def, norm_div, norm_mul, Complex.norm_ofNat, norm_unitCircleTurn,
            mul_one, norm_pow]
          exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq).trans_eq (by ring)
      rw [hlen] at hbd
      have h4p : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n := by positivity
      exact hbd.trans_eq (by field_simp [h4p.ne'])
    have h1zsq_ub : 1 - ‖z‖ ^ 2 ≤ (8 / t) * (4 : ℝ)⁻¹ ^ n := by
      have h1z_ub : 1 - ‖z‖ < (4 / t) * (4 : ℝ)⁻¹ ^ n := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ ht0]; linarith
      have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
      calc 1 - ‖z‖ ^ 2 = (1 + ‖z‖) * (1 - ‖z‖) := by ring
        _ ≤ 2 * ((4 / t) * (4 : ℝ)⁻¹ ^ n) :=
            mul_le_mul (by linarith [norm_nonneg z, mem_ball_zero_iff.mp hz]) h1z_ub.le
              h1z_pos.le (by norm_num)
        _ = (8 / t) * (4 : ℝ)⁻¹ ^ n := by ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4p : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n := by positivity
    have hre_nn : 0 ≤ (weightHerglotz δ z).re := weightHerglotz_re_nonneg hδ0 hδ1 hz
    have hc0_nn : 0 ≤ c₀ := (quadWeightNode_pos hδ0 hδ1 (2 * n) k₀).le
    have hmul_mid : |quadWeightNode δ (2 * n) k - c₀| * ‖∫ θ in a0..a1, herglotzTurnDeriv z θ‖ ≤
        (64 * δ * Real.sqrt (dmin k : ℝ) * c₀) * (8 / ((dmin k : ℝ) ^ 2 * (4 : ℝ)⁻¹ ^ n)) :=
      mul_le_mul hc_diff hint_le (norm_nonneg _) (by positivity)
    calc (1 - ‖z‖ ^ 2) *
          (|quadWeightNode δ (2 * n) k - c₀| * ‖∫ θ in a0..a1, herglotzTurnDeriv z θ‖)
        ≤ ((8 / t) * (4 : ℝ)⁻¹ ^ n) *
            ((64 * δ * Real.sqrt (dmin k : ℝ) * c₀) *
              (8 / ((dmin k : ℝ) ^ 2 * (4 : ℝ)⁻¹ ^ n))) :=
          mul_le_mul h1zsq_ub hmul_mid (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (4096 * δ / t) * c₀ * (Real.sqrt (dmin k : ℝ) / (dmin k : ℝ) ^ 2) := by
          field_simp [h4p.ne', ht0.ne']; ring
      _ ≤ (4096 * δ / t) * ((36 / t) * (weightHerglotz δ z).re) *
            (Real.sqrt (dmin k : ℝ) / (dmin k : ℝ) ^ 2) := by
          gcongr
      _ = (147456 * (δ / t ^ 2) * (weightHerglotz δ z).re) *
            (Real.sqrt (dmin k : ℝ) / (dmin k : ℝ) ^ 2) := by ring
      _ ≤ (150000 * (δ / t ^ 2) * (weightHerglotz δ z).re) *
            (Real.sqrt (dmin k : ℝ) / (dmin k : ℝ) ^ 2) := by gcongr; norm_num
  have hsum_dmin : ∑ k ∈ (Finset.range (4 ^ n)).erase k₀,
      Real.sqrt (dmin k : ℝ) / (dmin k : ℝ) ^ 2 ≤ 8 := by
    have h8 := sum_ico_dmin_le_eight (4 ^ n) k₀ hk₀_lt
    dsimp only [dmin]; simp_rw [Nat.cast_min] at h8 ⊢; exact h8
  have hδt2 : δ / t ^ 2 = t ^ 2 := by dsimp [δ]; field_simp [ht0.ne']
  calc (1 - ‖z‖ ^ 2) * ‖∑ k ∈ (Finset.range (4 ^ n)).erase k₀, _‖
      ≤ ∑ k ∈ (Finset.range (4 ^ n)).erase k₀,
          (1 - ‖z‖ ^ 2) * ‖((quadWeightNode δ (2 * n) k - c₀ : ℝ) : ℂ) *
            ∫ θ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
              herglotzTurnDeriv z θ‖ :=
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) h1zsq_pos.le).trans_eq (Finset.mul_sum ..)
    _ ≤ ∑ k ∈ (Finset.range (4 ^ n)).erase k₀,
          (150000 * (δ / t ^ 2) * (weightHerglotz δ z).re) *
            (Real.sqrt (dmin k : ℝ) / (dmin k : ℝ) ^ 2) := Finset.sum_le_sum hterm_le
    _ = (150000 * (δ / t ^ 2) * (weightHerglotz δ z).re) *
          ∑ k ∈ (Finset.range (4 ^ n)).erase k₀, Real.sqrt (dmin k : ℝ) / (dmin k : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (150000 * (δ / t ^ 2) * (weightHerglotz δ z).re) * 8 :=
        mul_le_mul_of_nonneg_left hsum_dmin
          (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hδ0 (sq_nonneg t)))
            (weightHerglotz_re_nonneg hδ0 hδ1 hz))
    _ = 1200000 * t ^ 2 * (weightHerglotz δ z).re := by rw [hδt2]; ring

/-- Sharp Bloch-to-real-part inequality for `Complex.weightHerglotz (t ^ 4)`: for $0 < t \le 1/32$
and $z \in B(0, 1)$, $(1 - \|z\|^2) \|H'_{t^4}(z)\| \le 2^{21} t^2 \mathrm{Re}\, H_{t^4}(z)$. -/
theorem norm_deriv_weightHerglotz_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (weightHerglotz (t ^ 4)) z‖ ≤
      2 ^ 21 * t ^ 2 * (weightHerglotz (t ^ 4) z).re := by
  classical
  set δ : ℝ := t ^ 4
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ht2 : t ^ 2 ≤ (1 / 32) ^ 2 := by nlinarith
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith
  have h1zsq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hex : ∃ n : ℕ, (4 : ℝ)⁻¹ ^ n ≤ t * (1 - ‖z‖) := by
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos ht0 h1z_pos) (by norm_num : (4 : ℝ)⁻¹ < 1)
    exact ⟨n, hn.le⟩
  set n : ℕ := Nat.find hex
  have hstep_le : (4 : ℝ)⁻¹ ^ n ≤ t * (1 - ‖z‖) := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, pow_zero] at hstep_le
    nlinarith [norm_nonneg z]
  have hstep_gt : t * (1 - ‖z‖) < 4 * (4 : ℝ)⁻¹ ^ n := by
    have hprev : ¬ (4 : ℝ)⁻¹ ^ (n - 1) ≤ t * (1 - ‖z‖) := Nat.find_min hex (by omega)
    rw [not_le] at hprev
    have h4 : (4 : ℝ)⁻¹ ^ (n - 1) = 4 * (4 : ℝ)⁻¹ ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      ring
    linarith
  obtain ⟨φ₀, hφ₀_Ico, hz_eq⟩ := exists_norm_mul_unitCircleTurn z
  have hzeta : ∀ k : ℕ, k < 4 ^ n →
      ∀ θ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        (1 / 2 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ≤ ‖unitCircleTurn θ - z‖ ∧
          ‖unitCircleTurn θ - z‖ ≤ (3 / 2 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ := by
    intro k _ θ hθ
    have hdiff_le : ‖unitCircleTurn θ - unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n)‖ ≤
        (1 / 2 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ := by
      have h1 : ‖unitCircleTurn θ - unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n)‖ ≤
          2 * Real.pi * (4 : ℝ)⁻¹ ^ n := by
        refine (norm_unitCircleTurn_sub_le _ _).trans ?_
        have hdiff : |θ - (k : ℝ) / (4 : ℝ) ^ n| ≤ (4 : ℝ)⁻¹ ^ n := by
          rw [abs_le, inv_pow]; constructor <;> linarith [hθ.1, hθ.2,
            show (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n - (k : ℝ) / (4 : ℝ) ^ n = ((4 : ℝ) ^ n)⁻¹) by
              push_cast; ring]
        exact mul_le_mul_of_nonneg_left hdiff (by positivity)
      have h2 : 2 * Real.pi * (4 : ℝ)⁻¹ ^ n ≤ (1 / 2 : ℝ) * (1 - ‖z‖) := by
        have : 2 * Real.pi * t ≤ 1 / 2 := by nlinarith [Real.pi_lt_d2]
        nlinarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ n by positivity]
      have h3 := one_sub_norm_le_norm_unitCircleTurn_sub z ((k : ℝ) / (4 : ℝ) ^ n)
      linarith
    have htri1 := norm_add_le (unitCircleTurn θ - unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n))
      (unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z)
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_add_le (unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - unitCircleTurn θ)
      (unitCircleTurn θ - z)
    rw [sub_add_sub_cancel,
      norm_sub_rev (unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n)) (unitCircleTurn θ)] at htri2
    constructor <;> linarith
  set L : ℕ → ℝ := fun k ↦
    (4 / 9 : ℝ) * ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2)
  have hre_sum : ∑ k ∈ Finset.range (4 ^ n), L k * quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n ≤
      (weightHerglotz δ z).re := by
    refine sum_mul_quadWeightNode_le_re_weightHerglotz hδ0 hδ1 hz hz_eq fun k hk θ hθ ↦ ?_
    have hturn : ‖unitCircleTurn θ - z‖ = ‖unitCircleTurn (θ - φ₀) - (‖z‖ : ℂ)‖ := by
      have hfac : unitCircleTurn θ - z =
          unitCircleTurn φ₀ * (unitCircleTurn (θ - φ₀) - (‖z‖ : ℂ)) := by
        conv_lhs => rhs; rw [hz_eq]
        rw [unitCircleTurn_def, unitCircleTurn_def, unitCircleTurn_def,
          show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
            2 * Real.pi * Complex.I * φ₀ + 2 * Real.pi * Complex.I * ((θ - φ₀ : ℝ) : ℂ) by
            push_cast; ring, Complex.exp_add]
        ring
      rw [hfac, norm_mul, norm_unitCircleTurn, one_mul]
    rw [poissonTurn_def, ← hturn]
    have hsq : ‖unitCircleTurn θ - z‖ ^ 2 ≤
        (9 / 4 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hzeta k hk θ hθ).2 2; linarith
    have hpos_th : 0 < ‖unitCircleTurn θ - z‖ := norm_pos_iff.mpr (unitCircleTurn_sub_ne_zero hz θ)
    have hpos_k : 0 < ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ :=
      norm_pos_iff.mpr (unitCircleTurn_sub_ne_zero hz _)
    dsimp [L]
    calc (4 / 9 : ℝ) * ((1 - ‖z‖ ^ 2) / ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2)
        = (1 - ‖z‖ ^ 2) / ((9 / 4 : ℝ) * ‖unitCircleTurn ((k : ℝ) / (4 : ℝ) ^ n) - z‖ ^ 2) := by
          ring
      _ ≤ (1 - ‖z‖ ^ 2) / ‖unitCircleTurn θ - z‖ ^ 2 :=
          div_le_div_of_nonneg_left h1zsq_pos.le (by positivity) hsq
  have htail := norm_deriv_weightHerglotz_tail_le ht0 ht1 hz hstep_le (fun k hk θ hθ ↦
    (hzeta k hk θ hθ).1) hre_sum
  have hhead := norm_deriv_weightHerglotz_head_le ht0 ht1 hz hn_pos hstep_le hstep_gt hφ₀_Ico hz_eq
    hre_sum
  have htri : ‖deriv (weightHerglotz δ) z‖ ≤
      ‖deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z‖ +
        ‖deriv (weightHerglotz δ) z -
          deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z‖ := by
    have := norm_add_le (deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z)
      (deriv (weightHerglotz δ) z - deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z)
    simpa [add_sub_cancel] using this
  have hre_nn : 0 ≤ (weightHerglotz δ z).re := weightHerglotz_re_nonneg hδ0 hδ1 hz
  calc (1 - ‖z‖ ^ 2) * ‖deriv (weightHerglotz δ) z‖
      ≤ (1 - ‖z‖ ^ 2) * ‖deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z‖ +
          (1 - ‖z‖ ^ 2) * ‖deriv (weightHerglotz δ) z -
            deriv (dyadicHerglotzStage (quadWeightNode δ) (2 * n)) z‖ := by nlinarith
    _ ≤ (1200000 + 40) * t ^ 2 * (weightHerglotz δ z).re := by linarith
    _ ≤ 2 ^ 21 * t ^ 2 * (weightHerglotz δ z).re := by gcongr; norm_num

end BlochBound

end Complex
