/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalExtension

import PaperLib.Analysis.Sobolev.FractionalCompactness
import PaperLib.Analysis.Sobolev.FractionalDirichlet
import PaperLib.Analysis.Sobolev.RieszConvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Critical Fractional Sobolev Embedding, Rellich--Kondrachov, and `s = 1/2` Sharpness

For bounded Lipschitz domains $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) and fractional order
$s \in (0, 1)$, this module establishes under standard Lean axioms:

1. **Critical fractional Sobolev inequality (`W^{s,2}(\Omega) \hookrightarrow L^{2^*_s}(\Omega)`)**:
   `MeasureTheory.exists_eLpNorm_sobolevCrit_le_wspNorm` establishes the critical embedding for
   $0 < s < 1$ with $2 s < n$ and $2^*_s = 2 n / (n - 2 s)$, proved via dyadic truncation
   $v_k = \min(\max(|w| - 2^k, 0), 2^k)$, ball-complement volume estimates on $\mathbb{R}^n$, and
   the bounded extension $Eu$.
2. **Subcritical Rellich--Kondrachov compactness (`W^{s,2}(\Omega) \hookrightarrow L^q(\Omega)`)**:
   `MeasureTheory.exists_subseq_tendsto_eLpNorm_of_bounded_wspNorm` proves that every sequence
   bounded in $W^{s,2}(\Omega)$ admits a subsequence converging strongly in $L^q(\Omega)$ for all
   $1 \le q < 2 n / (n - 2 s)$, combining bounded-support $L^2$ total boundedness with Hölder
   interpolation between $L^2(\Omega)$ and $L^{2^*_s}(\Omega)$.
3. **Sharpness at $s = 1/2$ for indicator functions of Euclidean balls**:
   `MeasureTheory.gagliardoEnergy_indicator_ball_eq_top_of_half_le` and
   `MeasureTheory.gagliardoEnergy_indicator_ball_lt_top_of_lt_half` prove that
   $\mathbf{1}_{B(0, R)}$ has infinite $W^{s,2}(\mathbb{R}^n)$ Gagliardo energy for all $s \ge 1/2$
   and finite energy for all $0 < s < 1/2$.

## Main declarations

* `MeasureTheory.exists_eLpNorm_sobolevCrit_le_wspNorm`
* `MeasureTheory.exists_subseq_tendsto_eLpNorm_of_bounded_wspNorm`
* `MeasureTheory.gagliardoEnergy_indicator_ball_eq_top_of_half_le`
* `MeasureTheory.gagliardoEnergy_indicator_ball_lt_top_of_lt_half`

## References

* Joshua M. Siktar, *Existence of Solutions for Fractional Optimal Control Problems with
  Superlinear-subcritical Controls*, arXiv:2408.09586 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

section CriticalSobolev

private def dyadicSlice (k : ℤ) (t : ℝ) : ℝ :=
  max (min |t| ((2 : ℝ) ^ (k + 1)) - (2 : ℝ) ^ k) 0

private lemma dyadicSlice_nonneg (k : ℤ) (t : ℝ) : 0 ≤ dyadicSlice k t := le_max_right _ _

private lemma dyadicSlice_le_zpow (k : ℤ) (t : ℝ) : dyadicSlice k t ≤ (2 : ℝ) ^ k := by
  have h1 : min |t| ((2 : ℝ) ^ (k + 1)) - (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k := by
    have h2 : min |t| ((2 : ℝ) ^ (k + 1)) ≤ (2 : ℝ) ^ (k + 1) := min_le_right _ _
    have h3 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := zpow_add_one₀ two_ne_zero k
    linarith
  exact max_le h1 (by positivity)

private lemma dyadicSlice_eq_zero_of_le (k : ℤ) {t : ℝ} (ht : |t| ≤ (2 : ℝ) ^ k) :
    dyadicSlice k t = 0 :=
  max_eq_right (by linarith [min_le_left |t| ((2 : ℝ) ^ (k + 1))])

private lemma dyadicSlice_eq_zpow_of_ge (k : ℤ) {t : ℝ} (ht : (2 : ℝ) ^ (k + 1) ≤ |t|) :
    dyadicSlice k t = (2 : ℝ) ^ k := by
  rw [dyadicSlice, min_eq_right ht, zpow_add_one₀ two_ne_zero]
  have hsub : (2 : ℝ) ^ k * 2 - (2 : ℝ) ^ k = (2 : ℝ) ^ k := by ring
  rw [hsub]
  exact max_eq_left (by positivity)

private lemma abs_dyadicSlice_sub_le (k : ℤ) (a b : ℝ) :
    |dyadicSlice k a - dyadicSlice k b| ≤ |a - b| := by
  have h1 : -|a - b| ≤ |a| - |b| := by
    have := abs_abs_sub_abs_le a b; exact (abs_le.mp this).1
  have h2 : |a| - |b| ≤ |a - b| := by
    have := abs_abs_sub_abs_le a b; exact (abs_le.mp this).2
  have hmin : |min |a| ((2 : ℝ) ^ (k + 1)) - min |b| ((2 : ℝ) ^ (k + 1))| ≤ |a - b| := by
    rw [abs_le]
    rcases le_total |a| ((2 : ℝ) ^ (k + 1)) with ha | ha <;>
      rcases le_total |b| ((2 : ℝ) ^ (k + 1)) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]; exact ⟨h1, h2⟩
    · rw [min_eq_left ha, min_eq_right hb]; exact ⟨by linarith, by linarith [abs_nonneg (a - b)]⟩
    · rw [min_eq_right ha, min_eq_left hb]; exact ⟨by linarith [abs_nonneg (a - b)], by linarith⟩
    · rw [min_eq_right ha, min_eq_right hb, sub_self]
      exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩
  have hm1 : -|a - b| ≤ min |a| ((2 : ℝ) ^ (k + 1)) - min |b| ((2 : ℝ) ^ (k + 1)) :=
    (abs_le.mp hmin).1
  have hm2 : min |a| ((2 : ℝ) ^ (k + 1)) - min |b| ((2 : ℝ) ^ (k + 1)) ≤ |a - b| :=
    (abs_le.mp hmin).2
  dsimp only [dyadicSlice]
  rw [abs_le]
  rcases le_total (min |a| ((2 : ℝ) ^ (k + 1)) - (2 : ℝ) ^ k) 0 with ha | ha <;>
    rcases le_total (min |b| ((2 : ℝ) ^ (k + 1)) - (2 : ℝ) ^ k) 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self]
    exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩
  · rw [max_eq_right ha, max_eq_left hb]; exact ⟨by linarith, by linarith [abs_nonneg (a - b)]⟩
  · rw [max_eq_left ha, max_eq_right hb]; exact ⟨by linarith [abs_nonneg (a - b)], by linarith⟩
  · rw [max_eq_left ha, max_eq_left hb]; exact ⟨by linarith, by linarith⟩

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_dyadicSlice_sub_sq_le (S : Finset ℤ) (a b : ℝ) :
    ∑ k ∈ S, (dyadicSlice k a - dyadicSlice k b) ^ 2 ≤ 3 * (a - b) ^ 2 := by
  suffices h : ∀ x y : ℝ, |y| ≤ |x| →
      ∑ k ∈ S, (dyadicSlice k x - dyadicSlice k y) ^ 2 ≤ 3 * (x - y) ^ 2 by
    rcases le_total |b| |a| with hba | hab
    · exact h a b hba
    · simpa only [sub_sq_comm] using h b a hab
  intro x y hyx
  rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hxpos
  · simp [abs_eq_zero.mp hx0.symm, abs_eq_zero.mp (le_antisymm (hx0 ▸ hyx) (abs_nonneg y))]
  let k₀ : ℤ := Int.log 2 |x|
  have hk₀_le : (2 : ℝ) ^ k₀ ≤ |x| := Int.zpow_log_le_self (by norm_num) hxpos
  have hk₀_lt : |x| < (2 : ℝ) ^ (k₀ + 1) := Int.lt_zpow_succ_log_self (by norm_num) |x|
  let N : ℕ := S.sup fun k ↦ Int.toNat (k₀ - k)
  have hS_sub : S.filter (· ≤ k₀) ⊆ Finset.Icc (k₀ - (N : ℤ) - 2) k₀ := fun k hk ↦ by
    rw [Finset.mem_filter] at hk; rw [Finset.mem_Icc]
    have hle : Int.toNat (k₀ - k) ≤ N := Finset.le_sup (f := fun j ↦ Int.toNat (k₀ - j)) hk.1
    exact ⟨by omega, hk.2⟩
  have hfilter : ∑ k ∈ S, (dyadicSlice k x - dyadicSlice k y) ^ 2 =
      ∑ k ∈ S.filter (· ≤ k₀), (dyadicSlice k x - dyadicSlice k y) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ k₀), add_eq_left]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter, not_le] at hk
    have hpow : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
    rw [dyadicSlice_eq_zero_of_le k (hk₀_lt.le.trans hpow),
      dyadicSlice_eq_zero_of_le k (hyx.trans (hk₀_lt.le.trans hpow)), sub_self, sq, mul_zero]
  have hsplit : Finset.Icc (k₀ - (N : ℤ) - 2) k₀ =
      insert k₀ (insert (k₀ - 1) (Finset.Icc (k₀ - (N : ℤ) - 2) (k₀ - 2))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have htail : ∑ k ∈ Finset.Icc (k₀ - (N : ℤ) - 2) (k₀ - 2),
      (dyadicSlice k x - dyadicSlice k y) ^ 2 ≤ (x - y) ^ 2 := by
    rcases le_total ((2 : ℝ) ^ (k₀ - 1)) |y| with hy_big | hy_small
    · refine (Finset.sum_eq_zero fun k hk ↦ ?_).trans_le (sq_nonneg _)
      rw [Finset.mem_Icc] at hk
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k₀ - 1) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      rw [dyadicSlice_eq_zpow_of_ge k (hpow.trans (hy_big.trans hyx)),
        dyadicSlice_eq_zpow_of_ge k (hpow.trans hy_big), sub_self, sq, mul_zero]
    · have hgap : (2 : ℝ) ^ (k₀ - 1) ≤ |x - y| := by
        have h2 : (2 : ℝ) ^ k₀ = 2 * (2 : ℝ) ^ (k₀ - 1) := by
          conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by ring, zpow_add_one₀ two_ne_zero]
          ring
        have hab : |x| - |y| ≤ |x - y| := (le_abs_self _).trans (abs_abs_sub_abs_le x y)
        linarith
      have himg : Finset.Icc (k₀ - (N : ℤ) - 2) (k₀ - 2) =
          (Finset.range (N + 1)).image (fun j : ℕ ↦ k₀ - 2 - (j : ℤ)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Int.toNat (k₀ - 2 - k), by omega, by omega⟩,
          fun ⟨j, hj, hk⟩ ↦ by omega⟩
      have hgeom : ∑ j ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ (j + 1) ≤ 1 := by
        induction N with
        | zero => simp; norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ']
          have hsh : ∑ j ∈ Finset.range (m + 1), (1 / 4 : ℝ) ^ (j + 1 + 1) =
              (1 / 4 : ℝ) * ∑ j ∈ Finset.range (m + 1), (1 / 4 : ℝ) ^ (j + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      calc ∑ j ∈ Finset.range (N + 1),
              (dyadicSlice (k₀ - 2 - (j : ℤ)) x - dyadicSlice (k₀ - 2 - (j : ℤ)) y) ^ 2
          ≤ ∑ j ∈ Finset.range (N + 1), ((2 : ℝ) ^ (k₀ - 2 - (j : ℤ))) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hdiff : |dyadicSlice (k₀ - 2 - (j : ℤ)) x - dyadicSlice (k₀ - 2 - (j : ℤ)) y| ≤
                (2 : ℝ) ^ (k₀ - 2 - (j : ℤ)) := by
              rw [abs_le]; refine ⟨?_, ?_⟩
              · linarith [dyadicSlice_nonneg (k₀ - 2 - (j : ℤ)) x,
                  dyadicSlice_le_zpow (k₀ - 2 - (j : ℤ)) y]
              · linarith [dyadicSlice_nonneg (k₀ - 2 - (j : ℤ)) y,
                  dyadicSlice_le_zpow (k₀ - 2 - (j : ℤ)) x]
            exact sq_le_sq.mpr (hdiff.trans_eq (abs_of_nonneg (by positivity)).symm)
        _ = ((2 : ℝ) ^ (k₀ - 1)) ^ 2 * ∑ j ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ (j + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hexp : (2 : ℝ) ^ (k₀ - 2 - (j : ℤ)) =
                (2 : ℝ) ^ (k₀ - 1) * (1 / 2 : ℝ) ^ (j + 1) := by
              rw [show k₀ - 2 - (j : ℤ) = (k₀ - 1) + -((j + 1 : ℕ) : ℤ) by push_cast; ring,
                zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
            rw [hexp, mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]; norm_num
        _ ≤ (x - y) ^ 2 * 1 :=
            mul_le_mul (sq_le_sq.mpr ((abs_of_pos (by positivity)).trans_le hgap))
              hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _)
        _ = (x - y) ^ 2 := mul_one _
  calc ∑ k ∈ S, (dyadicSlice k x - dyadicSlice k y) ^ 2
      = ∑ k ∈ S.filter (· ≤ k₀), (dyadicSlice k x - dyadicSlice k y) ^ 2 := hfilter
    _ ≤ ∑ k ∈ Finset.Icc (k₀ - (N : ℤ) - 2) k₀, (dyadicSlice k x - dyadicSlice k y) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _
    _ = (dyadicSlice k₀ x - dyadicSlice k₀ y) ^ 2 +
          ((dyadicSlice (k₀ - 1) x - dyadicSlice (k₀ - 1) y) ^ 2 +
            ∑ k ∈ Finset.Icc (k₀ - (N : ℤ) - 2) (k₀ - 2),
              (dyadicSlice k x - dyadicSlice k y) ^ 2) := by
        rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    _ ≤ (x - y) ^ 2 + ((x - y) ^ 2 + (x - y) ^ 2) :=
        add_le_add (sq_le_sq.mpr (abs_dyadicSlice_sub_le k₀ x y))
          (add_le_add (sq_le_sq.mpr (abs_dyadicSlice_sub_le (k₀ - 1) x y)) htail)
    _ = 3 * (x - y) ^ 2 := by ring

private lemma lintegral_rpow_sobolevCrit_le_of_univ {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs2 : 2 * s < (n : ℝ)) :
    ∃ C_glob > 0, ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable w →
      ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ →
      TauCeti.gagliardoEnergy 2 s Set.univ w < ⊤ →
      ∫⁻ x, ‖w x‖ₑ ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * s)) ∂volume ≤
        ENNReal.ofReal (C_glob *
          ((∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w).toReal ^
            ((2 * (n : ℝ) / ((n : ℝ) - 2 * s)) / 2))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hd : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [hd] using hn)
  let p_star : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2 * s)
  have hp_gt2 : 2 < p_star := by dsimp only [p_star]; rw [lt_div_iff₀ (by linarith)]; linarith
  let ω_n : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let c₀ : ℝ := (ω_n / 2) ^ (1 + 2 * s / (n : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let C₁ : ℝ := (2 : ℝ) ^ p_star / c₀
  have hC₁_pos : 0 < C₁ := by positivity
  let C_glob : ℝ := (2 : ℝ) ^ p_star * (2 * C₁ * 3) ^ (p_star / 2) + 1
  refine ⟨C_glob, by positivity, fun w hw_m hw_l2 hw_g ↦ ?_⟩
  let J : ℝ := (∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w).toReal
  have hJ_nn : 0 ≤ J := ENNReal.toReal_nonneg
  have hJ_lt : ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hw_l2, hw_g⟩
  let A : ℤ → Set E := fun k ↦ {x | (2 : ℝ) ^ k ≤ |w x|}
  have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k ↦ measurableSet_le measurable_const hw_m.norm
  have hA_sub : ∀ k : ℤ, A (k + 1) ⊆ A k := fun k x hx ↦ by
    dsimp only [A, Set.mem_ofPred_eq] at hx ⊢
    exact ((zpow_le_zpow_iff_right₀ (a := (2 : ℝ)) one_lt_two).mpr (Int.le_add_one le_rfl)).trans hx
  let a : ℤ → ℝ := fun k ↦ (volume : Measure E).real (A k)
  have ha_nn : ∀ k : ℤ, 0 ≤ a k := fun _ ↦ measureReal_nonneg
  have hmarkov : ∀ k : ℤ, volume (A k) < ⊤ ∧ (2 : ℝ) ^ (2 * k) * a k ≤ J := by
    intro k
    have hsub : A k ⊆ {x | ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) ≤ ‖w x‖ₑ ^ (2 : ℝ)} := by
      intro x hx
      dsimp only [A, Set.mem_ofPred_eq] at hx
      rw [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity),
        mul_comm (2 : ℤ) k, zpow_mul, zpow_two, ← sq]
      exact pow_le_pow_left₀ (by positivity) hx 2
    have hm_le : ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * volume (A k) ≤
        ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume :=
      (mul_le_mul_right (measure_mono hsub) _).trans (mul_meas_ge_le_lintegral
        (f := fun x ↦ ‖w x‖ₑ ^ (2 : ℝ)) (hw_m.eNorm.pow_const 2) _)
    have hm_lt : volume (A k) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hm_le
      exact hw_l2.ne (top_le_iff.mp hm_le)
    refine ⟨hm_lt, ?_⟩
    have hm_real := ENNReal.toReal_mono hJ_lt.ne (hm_le.trans le_self_add)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hm_real
    exact hm_real
  let β : ℤ → ℝ := fun k ↦
    (TauCeti.gagliardoEnergy 2 s Set.univ (fun x ↦ dyadicSlice k (w x))).toReal
  have hβ_nn : ∀ k : ℤ, 0 ≤ β k := fun _ ↦ ENNReal.toReal_nonneg
  have hterm_lt : ∀ k : ℤ,
      TauCeti.gagliardoEnergy 2 s Set.univ (fun x ↦ dyadicSlice k (w x)) < ⊤ := by
    intro k; refine lt_of_le_of_lt ?_ hw_g
    rw [TauCeti.gagliardoEnergy_def, TauCeti.gagliardoEnergy_def]
    refine setLIntegral_mono' MeasurableSet.univ fun x _ ↦
      setLIntegral_mono' MeasurableSet.univ fun y _ ↦
      ENNReal.div_le_div_right (ENNReal.rpow_le_rpow ?_ zero_le_two) _
    simpa only [Real.eNorm_eq_ofReal_abs] using
      ENNReal.ofReal_le_ofReal (abs_dyadicSlice_sub_le k _ _)
  have hβ_sum : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) N, β k ≤ 3 * J := by
    intro N
    have hslice_m : ∀ k : ℤ, Measurable fun x ↦ dyadicSlice k (w x) := fun k ↦
      ((hw_m.norm.min measurable_const).sub measurable_const).max measurable_const
    have hk_y : ∀ (k : ℤ) (x : E), Measurable fun y : E ↦
        ‖dyadicSlice k (w x) - dyadicSlice k (w y)‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) :=
      fun k x ↦ (((hslice_m k).const_sub _).eNorm.pow_const _).div
        ((continuous_const.sub continuous_id).eNorm.measurable.pow_const _)
    have hk_x : ∀ k : ℤ, Measurable fun x : E ↦
        ∫⁻ y, ‖dyadicSlice k (w x) - dyadicSlice k (w y)‖ₑ ^ (2 : ℝ) /
          ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume := fun k ↦
      ((((hslice_m k).comp measurable_fst).sub
        ((hslice_m k).comp measurable_snd)).eNorm.pow_const _ |>.div
        ((continuous_fst.sub continuous_snd).eNorm.measurable.pow_const _)).lintegral_prod_right
    rw [← ENNReal.toReal_sum (fun k _ ↦ (hterm_lt k).ne)]
    have hsum_le : ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        TauCeti.gagliardoEnergy 2 s Set.univ (fun x ↦ dyadicSlice k (w x)) ≤
        ENNReal.ofReal 3 * TauCeti.gagliardoEnergy 2 s Set.univ w := by
      simp_rw [TauCeti.gagliardoEnergy_def]
      simp only [Measure.restrict_univ, finrank_euclideanSpace_fin]
      rw [← lintegral_sum_finset _ _ _ (fun k _ ↦ hk_x k),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [← lintegral_sum_finset _ _ _ (fun k _ ↦ hk_y k x),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
      have hpt : ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ‖dyadicSlice k (w x) - dyadicSlice k (w y)‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal 3 * ‖w x - w y‖ₑ ^ (2 : ℝ) := by
        simp_rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        exact ENNReal.ofReal_le_ofReal (sum_dyadicSlice_sub_sq_le _ (w x) (w y))
      exact mul_le_mul_of_nonneg_right hpt zero_le
    have hreal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_g).ne hsum_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hJ_lt.ne le_add_self) (by norm_num))
  let α : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ (p_star * (k : ℝ)) * a k
  have hα_nn : ∀ k : ℤ, 0 ≤ α k := fun k ↦ mul_nonneg (by positivity) (ha_nn k)
  let q₂ : ℝ := (n : ℝ) / (2 * s)
  have hq₂_gt1 : 1 < q₂ := by dsimp only [q₂]; rw [one_lt_div (by positivity)]; exact hs2
  have hstep : ∀ k : ℤ, α (k + 1) ≤ C₁ * β k * (α k) ^ (1 / q₂) := by
    intro k
    rcases eq_or_lt_of_le (ha_nn (k + 1)) with ha0 | hak1
    · simp only [α, ← ha0, mul_zero]; positivity
    have hak : 0 < a k := hak1.trans_le (measureReal_mono (hA_sub k) (hmarkov k).1.ne)
    let r : ℝ := (2 * a k / ω_n) ^ ((1 : ℝ) / (n : ℝ))
    have hr_pos : 0 < r := by positivity
    have hball_vol : ∀ x : E, (volume : Measure E).real (Metric.closedBall x r) = 2 * a k := by
      intro x
      rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, ← Measure.real,
        Measure.addHaar_real_ball_of_pos volume x hr_pos, hd, ← Real.rpow_natCast]
      dsimp only [r]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : (n : ℝ) ≠ 0),
        Real.rpow_one, div_mul_cancel₀ _ hω_pos.ne']
    have hdiff_lt : ∀ x : E, volume (Metric.closedBall x r \ A k) < ⊤ := fun _ ↦
      (measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top
    have hdiff_vol : ∀ x : E, a k ≤ (volume : Measure E).real (Metric.closedBall x r \ A k) := by
      intro x
      have hunion : Metric.closedBall x r ⊆ (Metric.closedBall x r \ A k) ∪ A k := fun y hy ↦ by
        by_cases hyA : y ∈ A k
        · exact Or.inr hyA
        · exact Or.inl ⟨hy, hyA⟩
      have h1 : (volume : Measure E).real (Metric.closedBall x r) ≤
          (volume : Measure E).real (Metric.closedBall x r \ A k) +
            (volume : Measure E).real (A k) := by
        rw [← measureReal_union Set.disjoint_sdiff_left (hA_meas k)
          (hdiff_lt x).ne (hmarkov k).1.ne]
        exact measureReal_mono hunion (measure_union_lt_top (hdiff_lt x) (hmarkov k).1).ne
      linarith [hball_vol x]
    let c_pt : ℝ := (2 : ℝ) ^ (2 * k) / r ^ ((n : ℝ) + 2 * s)
    have hc_pt_pos : 0 < c_pt := by positivity
    have hβ_low : a (k + 1) * (a k * c_pt) ≤ β k := by
      have hinner : ∀ x ∈ A (k + 1), ENNReal.ofReal (a k * c_pt) ≤
          ∫⁻ y, ‖dyadicSlice k (w x) - dyadicSlice k (w y)‖ₑ ^ (2 : ℝ) /
            ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume := by
        intro x hxA
        refine (le_trans ?_ (setLIntegral_le_lintegral (Metric.closedBall x r \ A k) _))
        have hsub_pt : ∀ y ∈ Metric.closedBall x r \ A k, ENNReal.ofReal c_pt ≤
            ‖dyadicSlice k (w x) - dyadicSlice k (w y)‖ₑ ^ (2 : ℝ) /
              ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) := by
          intro y hy
          have hnum : ‖dyadicSlice k (w x) - dyadicSlice k (w y)‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) := by
            rw [dyadicSlice_eq_zpow_of_ge k hxA, dyadicSlice_eq_zero_of_le k (not_le.mp hy.2).le,
              sub_zero, Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity),
              ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
            congr 1; rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
          have hdist_le : ‖x - y‖ ≤ r := by
            simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hy.1
          have hden : ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ≤ ENNReal.ofReal (r ^ ((n : ℝ) + 2 * s)) := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (x - y)) (by positivity)]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (norm_nonneg _) hdist_le (by positivity))
          rw [hnum]; refine (ENNReal.div_le_div_left hden _).trans_eq' ?_
          rw [ENNReal.ofReal_div_of_pos (by positivity)]
        calc ENNReal.ofReal (a k * c_pt)
            ≤ ENNReal.ofReal ((volume : Measure E).real (Metric.closedBall x r \ A k) * c_pt) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hdiff_vol x) hc_pt_pos.le)
          _ = volume (Metric.closedBall x r \ A k) * ENNReal.ofReal c_pt := by
              rw [ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
                ENNReal.ofReal_toReal (hdiff_lt x).ne]
          _ ≤ ∫⁻ _ in Metric.closedBall x r \ A k, ENNReal.ofReal c_pt ∂volume := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ _ := setLIntegral_mono' (isClosed_closedBall.measurableSet.diff (hA_meas k)) hsub_pt
      have houter : ENNReal.ofReal (a (k + 1) * (a k * c_pt)) ≤
          TauCeti.gagliardoEnergy 2 s Set.univ (fun x ↦ dyadicSlice k (w x)) := by
        rw [TauCeti.gagliardoEnergy_def, Measure.restrict_univ, hd]
        refine le_trans ?_ (setLIntegral_le_lintegral (A (k + 1)) _)
        calc ENNReal.ofReal (a (k + 1) * (a k * c_pt))
            = volume (A (k + 1)) * ENNReal.ofReal (a k * c_pt) := by
              rw [ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
                ENNReal.ofReal_toReal (hmarkov (k + 1)).1.ne]
          _ ≤ ∫⁻ _ in A (k + 1), ENNReal.ofReal (a k * c_pt) ∂volume := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ _ := setLIntegral_mono' (hA_meas (k + 1)) hinner
      have hm := ENNReal.toReal_mono (hterm_lt k).ne houter
      rwa [ENNReal.toReal_ofReal (by positivity)] at hm
    have hr_pow : r ^ ((n : ℝ) + 2 * s) = (a k / c₀) * (a k) ^ (2 * s / (n : ℝ)) := by
      dsimp only [r, c₀]
      rw [← Real.rpow_mul (by positivity),
        show (1 / (n : ℝ)) * ((n : ℝ) + 2 * s) = 1 + 2 * s / (n : ℝ) by field_simp,
        Real.div_rpow (by positivity) hω_pos.le, Real.div_rpow (by positivity) zero_le_two,
        Real.mul_rpow zero_le_two (ha_nn k), Real.rpow_add hak, Real.rpow_one]
      field_simp
    have h_alg : α (k + 1) = C₁ * (a (k + 1) * (a k * c_pt)) * (α k) ^ (1 / q₂) := by
      dsimp only [α, c_pt, C₁, q₂]
      rw [one_div_div, Real.mul_rpow (by positivity) (ha_nn k), hr_pow]
      have hexp1 : (2 : ℝ) ^ (p_star * ((k + 1 : ℤ) : ℝ)) = (2 : ℝ) ^ p_star *
          ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (p_star * (k : ℝ))) ^ (2 * s / (n : ℝ))) := by
        rw [← Real.rpow_intCast (2 : ℝ) (2 * k), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; dsimp only [p_star]; push_cast
        field_simp [show (n : ℝ) - 2 * s ≠ 0 by linarith]; ring
      rw [hexp1]
      field_simp [hc₀_pos.ne', hak.ne', (show (0 : ℝ) < (a k) ^ (2 * s / (n : ℝ)) by
        positivity).ne']
    rw [h_alg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_low hC₁_pos.le) (by positivity)
  let q₁ : ℝ := p_star / 2
  have hq₁_gt1 : 1 < q₁ := by dsimp only [q₁]; linarith
  have hconj : Real.HolderConjugate q₁ q₂ := by
    rw [Real.holderConjugate_iff]; refine ⟨hq₁_gt1, ?_⟩
    dsimp only [q₁, q₂, p_star]; field_simp [show (n : ℝ) - 2 * s ≠ 0 by linarith]; ring
  have hSN_bound : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) N, α k ≤
      2 * α (-(N : ℤ)) + (2 * C₁ * (3 * J)) ^ q₁ := by
    intro N
    set S_N : ℝ := ∑ k ∈ Finset.Icc (-(N : ℤ)) N, α k
    have hSN_nn : 0 ≤ S_N := Finset.sum_nonneg fun k _ ↦ hα_nn k
    rcases lt_or_ge (2 * α (-(N : ℤ))) S_N with hgt2 | hle2
    · have hSN_pos : 0 < S_N := by linarith [hα_nn (-(N : ℤ)), hgt2]
      have hshift : S_N - α (-(N : ℤ)) = ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), α (k + 1) := by
        have h1 : Finset.Icc (-(N : ℤ)) N = insert (-(N : ℤ)) (Finset.Icc (-(N : ℤ) + 1) N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h2 : Finset.Icc (-(N : ℤ) + 1) N =
            (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image (· + 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_image]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
            fun ⟨m, ⟨h1, h2⟩, hm⟩ ↦ ⟨by omega, by omega⟩⟩
        dsimp only [S_N]
        rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]; ring
      have hsub_ic : Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) ⊆ Finset.Icc (-(N : ℤ)) N :=
        Finset.Icc_subset_Icc_right (by omega)
      have hβ_q1 : (∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), β k ^ q₁) ^ (1 / q₁) ≤ 3 * J := by
        have hsum_le : ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), β k ^ q₁ ≤ (3 * J) ^ q₁ := by
          calc ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), β k ^ q₁
              ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), β k * (3 * J) ^ (q₁ - 1) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hbk : β k ≤ 3 * J :=
                  (Finset.single_le_sum (fun i _ ↦ hβ_nn i) (hsub_ic hk)).trans (hβ_sum N)
                have hβ_pow : β k ^ q₁ = β k * β k ^ (q₁ - 1) := by
                  conv_lhs => rw [show q₁ = 1 + (q₁ - 1) by ring,
                    Real.rpow_add_of_nonneg (hβ_nn k) zero_le_one (by linarith), Real.rpow_one]
                rw [hβ_pow]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (hβ_nn k) hbk (by linarith)) (hβ_nn k)
            _ = (∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), β k) * (3 * J) ^ (q₁ - 1) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ (3 * J) * (3 * J) ^ (q₁ - 1) :=
                mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hsub_ic
                  fun _ _ _ ↦ hβ_nn _).trans (hβ_sum N)) (by positivity)
            _ = (3 * J) ^ q₁ := by
                conv_rhs => rw [show q₁ = 1 + (q₁ - 1) by ring,
                  Real.rpow_add_of_nonneg (by positivity) zero_le_one (by linarith), Real.rpow_one]
        exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le
          (by positivity)).trans_eq (by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one])
      have hα_q2 : (∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), ((α k) ^ (1 / q₂)) ^ q₂) ^ (1 / q₂) ≤
          S_N ^ (1 / q₂) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)
        have heq : ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), ((α k) ^ (1 / q₂)) ^ q₂ =
            ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), α k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← Real.rpow_mul (hα_nn k), one_div_mul_cancel (by positivity), Real.rpow_one]
        rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ic fun _ _ _ ↦ hα_nn _
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1))
        (f := β) (g := fun k ↦ (α k) ^ (1 / q₂))
        hconj (fun k _ ↦ hβ_nn k) (fun k _ ↦ Real.rpow_nonneg (hα_nn k) _)
      have hmid : (1 / 2) * S_N ≤ C₁ * (3 * J) * S_N ^ (1 / q₂) := by
        calc (1 / 2) * S_N ≤ S_N - α (-(N : ℤ)) := by linarith
          _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), α (k + 1) := hshift
          _ ≤ C₁ * ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), β k * (α k) ^ (1 / q₂) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun k _ ↦ (hstep k).trans_eq (mul_assoc _ _ _)
          _ ≤ C₁ * ((∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), β k ^ q₁) ^ (1 / q₁) *
                (∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), ((α k) ^ (1 / q₂)) ^ q₂) ^ (1 / q₂)) :=
              mul_le_mul_of_nonneg_left hholder hC₁_pos.le
          _ ≤ C₁ * ((3 * J) * S_N ^ (1 / q₂)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hβ_q1 hα_q2 (by positivity) (by positivity))
                hC₁_pos.le
          _ = C₁ * (3 * J) * S_N ^ (1 / q₂) := by ring
      have hpow_q1 : S_N ^ (1 / q₁) ≤ 2 * C₁ * (3 * J) := by
        have hsplit_sn : S_N = S_N ^ (1 / q₁) * S_N ^ (1 / q₂) := by
          simp only [one_div]
          rw [← Real.rpow_add hSN_pos, hconj.inv_add_inv_eq_one, Real.rpow_one]
        conv_lhs at hmid => rw [hsplit_sn]
        have hpos2 : 0 < S_N ^ (1 / q₂) := by positivity
        nlinarith
      have hsn_le : S_N ≤ (2 * C₁ * (3 * J)) ^ q₁ :=
        (Real.rpow_le_rpow (by positivity) hpow_q1 (by positivity)).trans_eq' (by
          rw [← Real.rpow_mul hSN_pos.le, one_div_mul_cancel (by positivity), Real.rpow_one])
      linarith [hα_nn (-(N : ℤ))]
    · linarith [show (0 : ℝ) ≤ (2 * C₁ * (3 * J)) ^ q₁ by positivity]
  let G : ℕ → E → ℝ≥0∞ := fun N x ↦ (Finset.Icc (-(N : ℤ)) N).sum fun k ↦
    (A k \ A (k + 1)).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (p_star * ((k + 1 : ℤ) : ℝ)))) x
  have hG_mono : Monotone G := fun N M hNM x ↦
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) (by omega))
  have hG_meas : ∀ N : ℕ, Measurable (G N) := fun N ↦
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.indicator ((hA_meas k).diff (hA_meas (k + 1)))
  have hp_pos : 0 < p_star := by dsimp only [p_star]; positivity
  have hpt_sup : ∀ x : E, ‖w x‖ₑ ^ p_star ≤ ⨆ N : ℕ, G N x := by
    intro x
    rcases eq_or_lt_of_le (abs_nonneg (w x)) with hx0 | hxpos
    · simp [abs_eq_zero.mp hx0.symm, ENNReal.zero_rpow_of_pos hp_pos]
    let k : ℤ := Int.log 2 |w x|
    have hk_le : (2 : ℝ) ^ k ≤ |w x| := Int.zpow_log_le_self (by norm_num) hxpos
    have hk_lt : |w x| < (2 : ℝ) ^ (k + 1) := Int.lt_zpow_succ_log_self (by norm_num) |w x|
    let N : ℕ := k.natAbs
    have hk_in : k ∈ Finset.Icc (-(N : ℤ)) N := by rw [Finset.mem_Icc]; dsimp only [N]; omega
    have hx_mem : x ∈ A k \ A (k + 1) :=
      ⟨by dsimp only [A, Set.mem_ofPred_eq]; exact hk_le,
       by dsimp only [A, Set.mem_ofPred_eq]; exact not_le.mpr hk_lt⟩
    have h1 : ‖w x‖ₑ ^ p_star ≤ G N x := by
      calc ‖w x‖ₑ ^ p_star
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (p_star * ((k + 1 : ℤ) : ℝ))) := by
            rw [Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (w x)) hp_pos.le,
              ENNReal.ofReal_le_ofReal_iff (by positivity)]
            have hrw : (2 : ℝ) ^ (p_star * ((k + 1 : ℤ) : ℝ)) = ((2 : ℝ) ^ (k + 1)) ^ p_star := by
              rw [← Real.rpow_intCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two, mul_comm]
            rw [hrw]; exact Real.rpow_le_rpow (abs_nonneg _) hk_lt.le hp_pos.le
        _ = (A k \ A (k + 1)).indicator
              (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (p_star * ((k + 1 : ℤ) : ℝ)))) x := by
            rw [indicator_of_mem hx_mem]
        _ ≤ G N x := Finset.single_le_sum
            (f := fun j ↦ (A j \ A (j + 1)).indicator
              (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (p_star * ((j + 1 : ℤ) : ℝ)))) x)
            (fun _ _ ↦ bot_le) hk_in
    exact h1.trans (le_iSup (fun m ↦ G m x) N)
  have hG_int : ∀ N : ℕ, ∫⁻ x, G N x ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ p_star * (2 * α (-(N : ℤ)) + (2 * C₁ * (3 * J)) ^ q₁)) := by
    intro N; dsimp only [G]
    rw [lintegral_sum_finset _ _ _ (fun k _ ↦
      measurable_const.indicator ((hA_meas k).diff (hA_meas (k + 1))))]
    have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
        ∫⁻ x, (A k \ A (k + 1)).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (p_star * ((k + 1 : ℤ) : ℝ)))) x ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ p_star * α k) := by
      intro k _
      rw [lintegral_indicator ((hA_meas k).diff (hA_meas (k + 1)))
        (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (p_star * ((k + 1 : ℤ) : ℝ)))), setLIntegral_const]
      refine (mul_le_mul_right (measure_mono Set.sdiff_subset) _).trans ?_
      rw [mul_comm, ← ENNReal.ofReal_toReal (hmarkov k).1.ne, ← Measure.real,
        ← ENNReal.ofReal_mul measureReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_; dsimp only [α, a]
      have hexp : (2 : ℝ) ^ (p_star * ((k + 1 : ℤ) : ℝ)) =
          (2 : ℝ) ^ p_star * (2 : ℝ) ^ (p_star * (k : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      rw [hexp]; ring_nf; exact le_rfl
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hSN_bound N) (by positivity))
  have hα_lim : Filter.Tendsto (fun N : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ p_star * (2 * α (-(N : ℤ)) + (2 * C₁ * (3 * J)) ^ q₁)))
      Filter.atTop (nhds (ENNReal.ofReal ((2 : ℝ) ^ p_star * (2 * C₁ * (3 * J)) ^ q₁))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    suffices h0 : Filter.Tendsto (fun N : ℕ ↦ α (-(N : ℤ))) Filter.atTop (nhds 0) by
      simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul h0).add tendsto_const_nhds))
    refine squeeze_zero (g := fun N : ℕ ↦ J * ((1 / 2 : ℝ) ^ (p_star - 2)) ^ N)
      (fun N ↦ hα_nn _) (fun N ↦ ?_) ?_
    · show α (-(N : ℤ)) ≤ J * ((1 / 2 : ℝ) ^ (p_star - 2)) ^ N; dsimp only [α]
      have hmk := (hmarkov (-(N : ℤ))).2
      have hpow_eq : (2 : ℝ) ^ (p_star * ((-(N : ℤ) : ℤ) : ℝ)) =
          ((1 / 2 : ℝ) ^ (p_star - 2)) ^ N * (2 : ℝ) ^ (2 * (-(N : ℤ))) := by
        rw [← Real.rpow_intCast (2 : ℝ) (2 * (-(N : ℤ))), ← Real.rpow_natCast _ N,
          one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      rw [hpow_eq]; nlinarith [show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (p_star - 2)) ^ N by positivity]
    · simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)))
  have hsup_le : ⨆ N : ℕ, ∫⁻ x, G N x ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ p_star * (2 * C₁ * (3 * J)) ^ q₁) := by
    refine iSup_le fun N ↦ ge_of_tendsto hα_lim ?_
    filter_upwards [eventually_ge_atTop N] with M hNM
    exact (lintegral_mono (hG_mono hNM)).trans (hG_int M)
  have hlim_le : ∫⁻ x, ‖w x‖ₑ ^ p_star ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ p_star * (2 * C₁ * (3 * J)) ^ q₁) :=
    (lintegral_mono hpt_sup).trans ((lintegral_iSup hG_meas hG_mono).le.trans hsup_le)
  refine hlim_le.trans (ENNReal.ofReal_le_ofReal ?_)
  change (2 : ℝ) ^ p_star * (2 * C₁ * (3 * J)) ^ q₁ ≤ C_glob * J ^ (p_star / 2)
  dsimp only [C_glob, q₁]
  rw [show 2 * C₁ * (3 * J) = (2 * C₁ * 3) * J by ring,
    Real.mul_rpow (x := 2 * C₁ * 3) (y := J) (by positivity) hJ_nn]
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ p_star * (2 * C₁ * 3) ^ (p_star / 2) by positivity,
    show (0 : ℝ) ≤ J ^ (p_star / 2) by positivity]

/-- **Critical fractional Sobolev inequality on bounded Lipschitz domains**: for `0 < s < 1`
with `2 * s < n` and critical exponent `2^*_s = 2 n / (n - 2 s)`, every `u ∈ W^{s,2}(Ω)` satisfies
`‖u‖_{L^{2^*_s}(Ω)} ≤ C_S ‖u‖_{W^{s,2}(Ω)}`. -/
theorem exists_eLpNorm_sobolevCrit_le_wspNorm {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs2 : 2 * s < (n : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C_S > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, TauCeti.MemWsp 2 s Ω u →
      eLpNorm u (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2 * s))) (volume.restrict Ω) ≤
        ENNReal.ofReal (C_S * TauCeti.wspNorm 2 s Ω u) := by
  obtain ⟨_, hR₀, C_ext, hCext, hext⟩ :=
    exists_fractional_extension_of_isBoundedLipschitzDomain hn hs0 hs1 hΩ
  obtain ⟨C_glob, hCglob, hglob⟩ := lintegral_rpow_sobolevCrit_le_of_univ hn hs0 hs1 hs2
  let p_star : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2 * s)
  have hp_pos : 0 < p_star := by dsimp only [p_star]; positivity
  let C_S : ℝ := C_glob ^ (1 / p_star) * C_ext
  refine ⟨C_S, by positivity, fun u hu ↦ ?_⟩
  obtain ⟨Eu, hEu_ae, _, hEu_mem, hEu_norm⟩ := hext u hu
  rw [TauCeti.memWsp_def] at hEu_mem
  let w : EuclideanSpace ℝ (Fin n) → ℝ := hEu_mem.1.aestronglyMeasurable.mk Eu
  have hw_ae : Eu =ᵐ[volume.restrict Set.univ] w := hEu_mem.1.aestronglyMeasurable.ae_eq_mk
  have hw_m : Measurable w := hEu_mem.1.aestronglyMeasurable.measurable_mk
  have hw_ae_univ : Eu =ᵐ[volume] w := by rwa [Measure.restrict_univ] at hw_ae
  have hw_l2 : ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have he := hEu_mem.1.eLpNorm_lt_top
    rw [eLpNorm_congr_ae hw_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
      ENNReal.ofReal_ne_top hw_m.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two,
      Measure.restrict_univ] at he
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at he; exact lt_irrefl ⊤ he
  have hw_g : TauCeti.gagliardoEnergy 2 s Set.univ w < ⊤ := by
    rw [← TauCeti.gagliardoEnergy_congr_ae hw_ae]; exact hEu_mem.2.lt_top
  have hJ_le : (∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w).toReal ≤
      (TauCeti.wspNorm 2 s Set.univ Eu) ^ (2 : ℝ) := by
    rw [TauCeti.wspNorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel (by norm_num), Real.rpow_one, Measure.restrict_univ,
      TauCeti.gagliardoEnergy_congr_ae hw_ae]
    refine le_of_eq (congrArg ENNReal.toReal (congrArg (· + _) ?_))
    exact lintegral_congr_ae (hw_ae_univ.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hcrit_w := hglob w hw_m hw_l2 hw_g
  rw [eLpNorm_congr_ae hEu_ae.symm]
  calc eLpNorm Eu (ENNReal.ofReal p_star) (volume.restrict Ω)
      ≤ eLpNorm Eu (ENNReal.ofReal p_star) volume := eLpNorm_restrict_le _ _ _ _
    _ = eLpNorm w (ENNReal.ofReal p_star) volume := eLpNorm_congr_ae hw_ae_univ
    _ = (∫⁻ x, ‖w x‖ₑ ^ p_star ∂volume) ^ (1 / p_star) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hw_m.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
    _ ≤ (ENNReal.ofReal (C_glob *
          ((∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w).toReal ^
            (p_star / 2)))) ^ (1 / p_star) :=
        ENNReal.rpow_le_rpow hcrit_w (by positivity)
    _ ≤ ENNReal.ofReal (C_S * TauCeti.wspNorm 2 s Ω u) := by
        have hnn1 : 0 ≤ C_glob *
            ((∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w).toReal ^
              (p_star / 2)) := by positivity
        have hnn2 : 0 ≤ 1 / p_star := by positivity
        have hEq : (ENNReal.ofReal (C_glob *
            ((∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w).toReal ^
              (p_star / 2)))) ^ (1 / p_star) =
            ENNReal.ofReal ((C_glob *
              ((∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w).toReal ^
                (p_star / 2))) ^ (1 / p_star)) :=
          ENNReal.ofReal_rpow_of_nonneg hnn1 hnn2
        rw [hEq]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (C_glob *
              ((∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂volume + TauCeti.gagliardoEnergy 2 s Set.univ w).toReal ^
                (p_star / 2))) ^ (1 / p_star)
            ≤ (C_glob * ((TauCeti.wspNorm 2 s Set.univ Eu) ^ (2 : ℝ)) ^ (p_star / 2)) ^
                (1 / p_star) :=
              Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow ENNReal.toReal_nonneg hJ_le (by positivity)) hCglob.le)
                (by positivity)
          _ = C_glob ^ (1 / p_star) * TauCeti.wspNorm 2 s Set.univ Eu := by
              rw [← Real.rpow_mul (TauCeti.wspNorm_nonneg _ _ _ _),
                show (2 : ℝ) * (p_star / 2) = p_star by ring,
                Real.mul_rpow hCglob.le (Real.rpow_nonneg (TauCeti.wspNorm_nonneg _ _ _ _) _),
                ← Real.rpow_mul (TauCeti.wspNorm_nonneg _ _ _ _),
                mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ C_S * TauCeti.wspNorm 2 s Ω u := by
              dsimp only [C_S]; rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hEu_norm (by positivity)

end CriticalSobolev

section RellichKondrachov

/-- **Fractional Rellich–Kondrachov compactness on bounded Lipschitz domains**: for `0 < s < 1`
with `2 * s < n` and every subcritical exponent `1 ≤ q < 2^*_s`, any sequence bounded in
`W^{s,2}(Ω)` admits a subsequence converging in `L^q(Ω)`. -/
theorem exists_subseq_tendsto_eLpNorm_of_bounded_wspNorm {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs2 : 2 * s < (n : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ k, TauCeti.MemWsp 2 s Ω (u k))
    {M : ℝ} (hM : ∀ k, TauCeti.wspNorm 2 s Ω (u k) ≤ M)
    {q : ℝ} (hq1 : 1 ≤ q) (hqq : q < 2 * (n : ℝ) / ((n : ℝ) - 2 * s)) :
    ∃ (u_lim : EuclideanSpace ℝ (Fin n) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto
        (fun j ↦ eLpNorm (u (φ j) - u_lim) (ENNReal.ofReal q) (volume.restrict Ω))
        Filter.atTop (nhds 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hd : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [hd] using hn)
  obtain ⟨R₀, hR₀, C_ext, hCext, hext⟩ :=
    exists_fractional_extension_of_isBoundedLipschitzDomain hn hs0 hs1 hΩ
  choose Eu hEu_ae hEu_supp hEu_mem hEu_norm using fun k ↦ hext (u k) (hu k)
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hEu_wsp : ∀ k : ℕ, TauCeti.wspNorm 2 s Set.univ (Eu k) ≤ C_ext * M' := fun k ↦
    (hEu_norm k).trans (mul_le_mul_of_nonneg_left ((hM k).trans (le_max_left M 0)) hCext.le)
  have hEu_lp : ∀ k : ℕ, MemLp (Eu k) 2 volume := fun k ↦ by
    have h1 := ((TauCeti.memWsp_def 2 s Set.univ (Eu k)).mp (hEu_mem k)).1
    rwa [ENNReal.ofReal_ofNat, Measure.restrict_univ] at h1
  let M_dir : ℝ := (1 + (1 / 2) * fractionalKernelConst n (2 * s)) * (C_ext * M') ^ 2
  have hMdir_nn : 0 ≤ M_dir := by
    have := fractionalKernelConst_pos n (mul_pos two_pos hs0) (by linarith); positivity
  have hEu_dir : ∀ k : ℕ, MemFractionalDirichletDomain volume (2 * s) (Eu k) ∧
      ∫ x, (Eu k x) ^ 2 ∂volume + fractionalDirichletForm volume (2 * s) (Eu k) (Eu k) ≤ M_dir := by
    intro k
    have hmem := ((TauCeti.memWsp_def 2 s Set.univ (Eu k)).mp (hEu_mem k)).2
    rw [TauCeti.gagliardoEnergy_def, Measure.restrict_univ, hd] at hmem
    have hae := (hEu_lp k).aestronglyMeasurable
    have hdiff_m : AEStronglyMeasurable (fun z : E × E ↦ Eu k z.1 - Eu k z.2)
        (volume.prod volume) :=
      (hae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hden_m : Measurable (fun z : E × E ↦ (‖z.1 - z.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _).inv
    have hprod_m : AEStronglyMeasurable (fun z : E × E ↦
        (Eu k z.1 - Eu k z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((n : ℝ) + 2 * s)) (volume.prod volume) := by
      simp_rw [sq, div_eq_mul_inv]
      exact (hdiff_m.mul hdiff_m).mul hden_m.aestronglyMeasurable
    have hpt_enorm (x y : E) :
        ‖(Eu k x - Eu k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)‖ₑ =
          ‖Eu k x - Eu k y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) := by
      by_cases hxy : x = y
      · subst hxy; simp [ENNReal.zero_rpow_of_pos two_pos]
      · rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _),
          ← sq_abs (Eu k x - Eu k y), ENNReal.ofReal_pow (abs_nonneg _),
          ← Real.eNorm_eq_ofReal_abs, ← ofReal_norm (x - y),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ENNReal.rpow_two]
    have hlin_prod : ∫⁻ z : E × E,
        ‖(Eu k z.1 - Eu k z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((n : ℝ) + 2 * s)‖ₑ
        ∂(volume.prod volume) < ⊤ := by
      rw [lintegral_prod _ hprod_m.eNorm]; simp_rw [hpt_enorm]; exact hmem.lt_top
    refine ⟨⟨hae, ?_⟩, ?_⟩
    · rw [hd]; exact ⟨hprod_m, hlin_prod⟩
    have hwsp_sq : (∫⁻ x, ‖Eu k x‖ₑ ^ (2 : ℝ) ∂volume +
        TauCeti.gagliardoEnergy 2 s Set.univ (Eu k)).toReal ≤ (C_ext * M') ^ 2 := by
      have h1 := pow_le_pow_left₀ (TauCeti.wspNorm_nonneg _ _ _ _) (hEu_wsp k) 2
      rw [TauCeti.wspNorm_def, Measure.restrict_univ, ← Real.rpow_natCast,
        ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_ofNat,
        one_div_mul_cancel (by norm_num), Real.rpow_one] at h1
      exact h1
    have hl2_eq : ∫ x, (Eu k x) ^ 2 ∂volume = (∫⁻ x, ‖Eu k x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
      have hsq_nn : ∀ x : E, 0 ≤ (Eu k x) ^ 2 := fun _ ↦ sq_nonneg _
      have heq_ofReal : (fun x : E ↦ ENNReal.ofReal ((Eu k x) ^ 2)) =
          fun x : E ↦ ‖Eu k x‖ₑ ^ (2 : ℝ) := by
        ext x; rw [← ofReal_norm (Eu k x), Real.norm_eq_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hsq_nn)
        ((hEu_lp k).integrable_sq.aestronglyMeasurable), heq_ofReal]
    have hdir_eq : fractionalDirichletForm volume (2 * s) (Eu k) (Eu k) =
        (1 / 2) * fractionalKernelConst n (2 * s) *
          (TauCeti.gagliardoEnergy 2 s Set.univ (Eu k)).toReal := by
      rw [fractionalDirichletForm_self_eq, hd, TauCeti.gagliardoEnergy_def,
        Measure.restrict_univ, hd]
      congr 1
      have hpt_ofReal (x y : E) :
          ENNReal.ofReal ((Eu k x - Eu k y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) =
            ‖Eu k x - Eu k y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) := by
        rw [← abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
          ← Real.eNorm_eq_ofReal_abs, hpt_enorm]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ div_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (norm_nonneg _) _)) hprod_m, lintegral_prod _ (by fun_prop)]
      simp_rw [hpt_ofReal]; rfl
    have hlt_tot : ∫⁻ x, ‖Eu k x‖ₑ ^ (2 : ℝ) ∂volume +
        TauCeti.gagliardoEnergy 2 s Set.univ (Eu k) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨by
        have he := (hEu_lp k).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hae,
          ENNReal.toReal_ofNat] at he
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at he; exact lt_irrefl ⊤ he,
        ((TauCeti.memWsp_def 2 s Set.univ (Eu k)).mp (hEu_mem k)).2.lt_top⟩
    rw [ENNReal.toReal_add (lt_of_le_of_lt le_self_add hlt_tot).ne
      (lt_of_le_of_lt le_add_self hlt_tot).ne] at hwsp_sq
    rw [hl2_eq, hdir_eq]
    have hc_pos := fractionalKernelConst_pos n (mul_pos two_pos hs0) (by linarith)
    dsimp only [M_dir]
    nlinarith [hc_pos.le, ENNReal.toReal_nonneg (a := ∫⁻ x, ‖Eu k x‖ₑ ^ (2 : ℝ) ∂volume),
      ENNReal.toReal_nonneg (a := TauCeti.gagliardoEnergy 2 s Set.univ (Eu k))]
  let S : Set (Lp ℝ 2 (volume : Measure E)) :=
    {g | ∃ f, MemFractionalDirichletDomain volume (2 * s) f ∧
      (∀ x ∉ Metric.ball (0 : E) R₀, f x = 0) ∧
      ∃ hf : MemLp f 2 volume, hf.toLp f = g ∧
        ∫ x, f x ^ 2 ∂volume + fractionalDirichletForm volume (2 * s) f f ≤ M_dir}
  have htb : TotallyBounded S :=
    totallyBounded_lp_two_of_fractionalDirichlet_bounded_support
      (mul_pos two_pos hs0) (by linarith) R₀ hMdir_nn
  obtain ⟨g_lp, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_iff_totallyBounded_isComplete.mpr
      ⟨htb.closure, isClosed_closure.isComplete⟩).tendsto_subseq
      fun k ↦ subset_closure ⟨Eu k, (hEu_dir k).1, hEu_supp k, hEu_lp k, rfl, (hEu_dir k).2⟩
  let u_lim : E → ℝ := (g_lp : E → ℝ)
  have hL2_conv : Filter.Tendsto
      (fun j ↦ eLpNorm (u (φ j) - u_lim) 2 (volume.restrict Ω)) Filter.atTop (nhds 0) := by
    have hdist_tend : Filter.Tendsto
        (fun j ↦ ENNReal.ofReal (dist ((hEu_lp (φ j)).toLp (Eu (φ j))) g_lp))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_iff_dist_tendsto_zero.mp hφ_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tend
      (fun _ ↦ bot_le) fun j ↦ ?_
    have hae_sub : u (φ j) - u_lim =ᵐ[volume.restrict Ω] Eu (φ j) - (g_lp : E → ℝ) := by
      filter_upwards [hEu_ae (φ j)] with x hx; simp [hx, u_lim]
    rw [eLpNorm_congr_ae hae_sub]
    refine (eLpNorm_restrict_le _ _ _ _).trans ?_
    have hsub_ae : Eu (φ j) - (g_lp : E → ℝ) =ᵐ[volume]
        ⇑((hEu_lp (φ j)).toLp (Eu (φ j))) - (g_lp : E → ℝ) :=
      (hEu_lp (φ j)).coeFn_toLp.symm.sub Filter.EventuallyEq.rfl
    have hfin_diff : eLpNorm (⇑((hEu_lp (φ j)).toLp (Eu (φ j))) - (g_lp : E → ℝ)) 2 volume ≠ ⊤ :=
      ((Lp.memLp ((hEu_lp (φ j)).toLp (Eu (φ j)))).sub (Lp.memLp g_lp)).eLpNorm_lt_top.ne
    rw [eLpNorm_congr_ae hsub_ae, Lp.dist_def, ENNReal.ofReal_toReal hfin_diff]
  refine ⟨u_lim, φ, hφ_mono, ?_⟩
  let p_star : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2 * s)
  have hp_pos : 0 < p_star := by dsimp only [p_star]; positivity
  obtain ⟨C_S, hCS_pos, hsob⟩ := exists_eLpNorm_sobolevCrit_le_wspNorm hn hs0 hs1 hs2 hΩ
  have htim : TendstoInMeasure (volume.restrict Ω) (fun j ↦ u (φ j)) Filter.atTop u_lim :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top two_ne_zero ENNReal.ofNat_ne_top hL2_conv
  have hseq_m (j : ℕ) : AEStronglyMeasurable (u (φ j)) (volume.restrict Ω) :=
    ((TauCeti.memWsp_def 2 s Ω (u (φ j))).mp (hu (φ j))).1.aestronglyMeasurable
  have hulim_m : AEStronglyMeasurable u_lim (volume.restrict Ω) := htim.aestronglyMeasurable hseq_m
  have hsob_seq : ∀ j : ℕ,
      eLpNorm (u (φ j)) (ENNReal.ofReal p_star) (volume.restrict Ω) ≤
        ENNReal.ofReal (C_S * M') := fun j ↦
    (hsob (u (φ j)) (hu (φ j))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((hM (φ j)).trans (le_max_left M 0)) hCS_pos.le))
  have hsob_lim : eLpNorm u_lim (ENNReal.ofReal p_star) (volume.restrict Ω) ≤
      ENNReal.ofReal (C_S * M') :=
    eLpNorm_le_of_tendstoInMeasure (Filter.Eventually.of_forall hsob_seq) htim hseq_m
  rcases le_or_gt q 2 with hq2 | hq2
  · obtain ⟨_, _, hbdd⟩ :=
      TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hn
    obtain ⟨C_b, hCb⟩ := hbdd.subset_closedBall (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    have hΩ_sub : Ω ⊆ Metric.closedBall (0 : E) C_b := fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hCb ⟨x, hx, rfl⟩
    have hΩ_fin : (volume.restrict Ω) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hΩ_sub).trans_lt measure_closedBall_lt_top
    have hq_pos : 0 < q := by linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun j ↦ eLpNorm (u (φ j) - u_lim) 2 (volume.restrict Ω) *
        ((volume.restrict Ω) Set.univ) ^ (1 / q - 1 / 2))
      tendsto_const_nhds ?_ (fun _ ↦ bot_le) fun j ↦ ?_
    · simpa using ENNReal.Tendsto.mul_const hL2_conv (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by
        rw [sub_nonneg]; simpa only [one_div] using one_div_le_one_div_of_le hq_pos hq2) hΩ_fin.ne))
    · have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (ENNReal.ofReal_le_ofReal hq2) ((hseq_m j).sub hulim_m)
      rwa [ENNReal.ofReal_ofNat, ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofNat] at hle
  · have hq_pos : 0 < q := by linarith
    let θ : ℝ := (1 / q - 1 / p_star) / (1 / 2 - 1 / p_star)
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hq_pos hqq))
      (sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two (hq2.trans hqq)))
    have hθ_lt1 : θ < 1 := by
      have hq_inv : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hq2
      dsimp only [θ, p_star]
      rw [div_lt_one (sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two (hq2.trans hqq)))]
      linarith
    have hht : Real.HolderTriple (2 / θ) (p_star / (1 - θ)) q := by
      rw [Real.holderTriple_iff]
      refine ⟨?_, by positivity, by positivity⟩
      have hden : 1 / 2 - 1 / p_star ≠ 0 :=
        (sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two (hq2.trans hqq))).ne'
      have hθ_mul : θ * (1 / 2 - 1 / p_star) = 1 / q - 1 / p_star :=
        div_mul_cancel₀ _ hden
      calc (2 / θ)⁻¹ + (p_star / (1 - θ))⁻¹
          = θ * (1 / 2 - 1 / p_star) + 1 / p_star := by
            simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
        _ = 1 / q := by linarith
        _ = q⁻¹ := one_div q
    have : ENNReal.HolderTriple (ENNReal.ofReal (2 / θ)) (ENNReal.ofReal (p_star / (1 - θ)))
        (ENNReal.ofReal q) := hht.ennrealOfReal
    let B_crit : ℝ≥0∞ := ENNReal.ofReal (C_S * M') + ENNReal.ofReal (C_S * M')
    have hB_ne_top : B_crit ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hbound_j : ∀ j : ℕ, eLpNorm (u (φ j) - u_lim) (ENNReal.ofReal q) (volume.restrict Ω) ≤
        (eLpNorm (u (φ j) - u_lim) 2 (volume.restrict Ω)) ^ θ * B_crit ^ (1 - θ) := by
      intro j
      have hdiff_meas := (hseq_m j).sub hulim_m
      have hsplit_fn : (fun x ↦ ‖(u (φ j) - u_lim) x‖ₑ) =
          (fun x ↦ ‖(u (φ j) - u_lim) x‖ₑ ^ θ) * (fun x ↦ ‖(u (φ j) - u_lim) x‖ₑ ^ (1 - θ)) := by
        ext x; dsimp only [Pi.mul_apply]
        rw [← ENNReal.rpow_add_of_nonneg θ (1 - θ) hθ_pos.le (by linarith),
          add_sub_cancel, ENNReal.rpow_one]
      rw [← eLpNorm_eNorm]; swap; · exact hdiff_meas
      rw [hsplit_fn]
      refine (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos
        (p := ENNReal.ofReal (2 / θ)) (q := ENNReal.ofReal (p_star / (1 - θ)))
        (ENNReal.ofReal_pos.mpr hq_pos)).trans (mul_le_mul' ?_ ?_)
      · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top (hdiff_meas.eNorm.pow_const θ).aestronglyMeasurable,
          ENNReal.toReal_ofReal (by positivity),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdiff_meas,
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
        have hrw : (∫⁻ x, ‖‖(u (φ j) - u_lim) x‖ₑ ^ θ‖ₑ ^ (2 / θ) ∂volume.restrict Ω) =
            ∫⁻ x, ‖(u (φ j) - u_lim) x‖ₑ ^ (2 : ℝ) ∂volume.restrict Ω := lintegral_congr fun x ↦ by
          simp [← ENNReal.rpow_mul, mul_div_cancel₀ _ hθ_pos.ne']
        rw [hrw, one_div_div, mul_comm, one_div, ← div_eq_mul_inv]
      · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top (hdiff_meas.eNorm.pow_const (1 - θ)).aestronglyMeasurable,
          ENNReal.toReal_ofReal (by positivity), ← ENNReal.rpow_le_rpow_iff
          (show 0 < p_star / (1 - θ) by positivity), ← ENNReal.rpow_mul,
          one_div_mul_cancel (by positivity), ENNReal.rpow_one, ← ENNReal.rpow_mul,
          mul_div_cancel₀ _ (by linarith : 1 - θ ≠ 0)]
        have hrw : (∫⁻ x, ‖‖(u (φ j) - u_lim) x‖ₑ ^ (1 - θ)‖ₑ ^ (p_star / (1 - θ))
            ∂volume.restrict Ω) = ∫⁻ x, ‖(u (φ j) - u_lim) x‖ₑ ^ p_star ∂volume.restrict Ω :=
          lintegral_congr fun x ↦ by
            simp [← ENNReal.rpow_mul, mul_div_cancel₀ _ (by linarith : 1 - θ ≠ 0)]
        have heq_p := eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hdiff_meas
        have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p_star := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
        rw [ENNReal.toReal_ofReal hp_pos.le] at heq_p
        rw [hrw, ← ENNReal.rpow_le_rpow_iff (show 0 < 1 / p_star by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ← heq_p]
        exact (eLpNorm_sub_le hp1).trans (add_le_add (hsob_seq j) hsob_lim)
    have h0 : Filter.Tendsto (fun j ↦ (eLpNorm (u (φ j) - u_lim) 2 (volume.restrict Ω)) ^ θ)
        Filter.atTop (nhds 0) := by
      simpa [ENNReal.zero_rpow_of_pos hθ_pos] using hL2_conv.ennrpow_const θ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ bot_le) hbound_j
    simpa using ENNReal.Tendsto.mul_const h0
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB_ne_top))

end RellichKondrachov

section IndicatorBallSharpness

private lemma setLIntegral_compl_ball_enorm_rpow_lt_top {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F]
    [BorelSpace F] {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    ∫⁻ h in (Metric.ball (0 : F) R)ᶜ, ‖h‖ₑ ^ (-((Module.finrank ℝ F : ℝ) + α)) ∂volume < ⊤ := by
  have hint : IntegrableOn (fun h : F ↦ ‖h‖ ^ (-((Module.finrank ℝ F : ℝ) + α)))
      (Metric.closedBall (0 : F) (R / 2))ᶜ (volume : Measure F) :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := F) (mu := volume)
      (half_pos hR)).mpr (by linarith)
  have hlt : ∫⁻ h in (Metric.closedBall (0 : F) (R / 2))ᶜ,
      ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ F : ℝ) + α))) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_mono_set (Set.compl_subset_compl.mpr
    (Metric.closedBall_subset_ball (half_lt_self hR)))).trans_lt
      ((lintegral_congr_ae ?_).trans_lt hlt)
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
  have hh0 : 0 < ‖h‖ :=
    (half_pos hR).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hh)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh0]

private lemma lintegral_indicator_ball_in (n : ℕ) (R s : ℝ) :
    let χ : EuclideanSpace ℝ (Fin n) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator 1
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ∫⁻ y, ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ∂volume =
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
          ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume ∂volume := by
  intro χ
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R
  have hB : MeasurableSet B := measurableSet_ball
  have hχ_m : Measurable χ := measurable_const.indicator hB
  have hk_y : ∀ x : EuclideanSpace ℝ (Fin n), Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s)) := fun x ↦
    ((measurable_const.sub hχ_m).eNorm.pow_const _).div
      ((continuous_const.sub continuous_id).eNorm.measurable.pow_const _)
  refine setLIntegral_congr_fun hB fun x hx ↦ ?_
  rw [← lintegral_add_compl _ hB]
  have h1 : ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume = 0 := by
    refine (lintegral_eq_zero_iff (hk_y x)).mpr ?_
    filter_upwards [ae_restrict_mem hB] with y hy
    simp [χ, indicator_of_mem hx, indicator_of_mem hy, ENNReal.zero_rpow_of_pos two_pos]
  have h2 : ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume =
      ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
        ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume :=
    setLIntegral_congr_fun hB.compl fun y hy ↦ by
      simp only [χ, indicator_of_mem hx, indicator_of_notMem hy, Pi.one_apply, sub_zero,
        eNorm_one, ENNReal.one_rpow, one_div, ← ENNReal.rpow_neg]
  rw [h1, h2, zero_add]

private lemma lintegral_indicator_ball_out (n : ℕ) (R s : ℝ) :
    let χ : EuclideanSpace ℝ (Fin n) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator 1
    ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      ∫⁻ y, ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ∂volume =
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
          ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume ∂volume := by
  intro χ
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R
  have hB : MeasurableSet B := measurableSet_ball
  have hχ_m : Measurable χ := measurable_const.indicator hB
  have hk_y : ∀ x : EuclideanSpace ℝ (Fin n), Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s)) := fun x ↦
    ((measurable_const.sub hχ_m).eNorm.pow_const _).div
      ((continuous_const.sub continuous_id).eNorm.measurable.pow_const _)
  have h1 : ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      ∫⁻ y, ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume ∂volume =
      ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume ∂volume := by
    refine setLIntegral_congr_fun hB.compl fun x hx ↦ ?_
    rw [← lintegral_add_compl _ hB]
    have ha : ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume =
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume :=
      setLIntegral_congr_fun hB fun y hy ↦ by
        simp only [χ, indicator_of_notMem hx, indicator_of_mem hy, Pi.one_apply, zero_sub,
          eNorm_neg, eNorm_one, ENNReal.one_rpow, one_div, ← ENNReal.rpow_neg]
    have hb : ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
        ‖χ x - χ y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((n : ℝ) + 2 * s) ∂volume = 0 := by
      refine (lintegral_eq_zero_iff (hk_y x)).mpr ?_
      filter_upwards [ae_restrict_mem hB.compl] with y hy
      simp [χ, indicator_of_notMem hx, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos two_pos]
    rw [ha, hb, add_zero]
  have hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ₑ ^ (-((n : ℝ) + 2 * s))) :=
    ((continuous_fst.sub continuous_snd).eNorm.measurable).pow_const _
  have hind_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator
        (fun x ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
          (fun y ↦ ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s))) p.2) p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator
          (fun x ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
            (fun y ↦ ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s))) p.2) p.1) =
        fun p ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
            ‖p.1 - p.2‖ₑ ^ (-((n : ℝ) + 2 * s))) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R <;>
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R <;>
        simp [hx, hy, Set.mem_compl_iff]
    rw [heq]
    exact ((measurable_const.indicator hB.compl).comp measurable_fst).mul
      (((measurable_const.indicator hB).comp measurable_snd).mul hK_meas)
  rw [h1, ← lintegral_indicator hB.compl]
  have hpush1 : (∫⁻ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator
      (fun x ↦ ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume) x ∂volume) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator
          (fun x ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
            (fun y ↦ ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s))) y) x ∂volume ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
    · simp [hx]
    · simp only [hx, not_false_eq_true, indicator_of_mem, Set.mem_compl_iff]
      rw [← lintegral_indicator hB]
  rw [hpush1, lintegral_lintegral_swap hind_meas.aemeasurable]
  conv_rhs => rw [← lintegral_indicator hB]
  dsimp only [B]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
  · simp only [hy, indicator_of_mem]
    rw [← lintegral_indicator hB.compl]
    dsimp only [B]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R <;>
      simp [hx, Set.mem_compl_iff, eNorm_sub_rev x y]
  · simp [hy]

private lemma gagliardoEnergy_indicator_ball_eq (n : ℕ) (R s : ℝ) :
    TauCeti.gagliardoEnergy 2 s Set.univ
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ)) =
      2 * ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
          ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume ∂volume := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R
  have hB : MeasurableSet B := measurableSet_ball
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := B.indicator 1
  change TauCeti.gagliardoEnergy 2 s Set.univ χ = _
  rw [TauCeti.gagliardoEnergy_def, Measure.restrict_univ, finrank_euclideanSpace_fin,
    ← lintegral_add_compl _ hB,
    lintegral_indicator_ball_in n R s, lintegral_indicator_ball_out n R s, ← two_mul]

/-- **Sharpness of the trace / extension threshold `s = 1/2` (supercritical regime)**: for `0 < n`,
`0 < R`, and `1/2 ≤ s`, the indicator of the ball `B_R(0) ⊆ ℝ^n` has infinite `W^{s,2}`
Gagliardo energy. -/
theorem gagliardoEnergy_indicator_ball_eq_top_of_half_le {n : ℕ} (hn : 0 < n) {R s : ℝ}
    (hR : 0 < R) (hs : 1 / 2 ≤ s) :
    TauCeti.gagliardoEnergy 2 s Set.univ
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ)) = ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hd : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [hd] using hn)
  rw [gagliardoEnergy_indicator_ball_eq n R s]
  let ω_n : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let c_low : ℝ := ((1 / 2 : ℝ) ^ n * ω_n) * (2 : ℝ) ^ (-((n : ℝ) + 2 * s))
  have hclow_pos : 0 < c_low := by positivity
  let S_ann : Set E := {x | R / 2 < ‖x‖ ∧ ‖x‖ < R}
  have hS_sub : S_ann ⊆ Metric.ball (0 : E) R := fun _ hx ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have hS_meas : MeasurableSet S_ann :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hinner_low : ∀ x ∈ S_ann, ENNReal.ofReal (c_low * (R - ‖x‖) ^ (-2 * s)) ≤
      ∫⁻ y in (Metric.ball (0 : E) R)ᶜ, ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume := by
    intro x hx
    let δ : ℝ := R - ‖x‖
    have hδ_pos : 0 < δ := sub_pos.mpr hx.2
    have hx_pos : 0 < ‖x‖ := lt_trans (half_pos hR) hx.1
    let c : E := x + ((3 * δ) / (2 * ‖x‖)) • x
    have hball_sub : Metric.ball c (δ / 2) ⊆ (Metric.ball (0 : E) R)ᶜ := by
      intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
      have hc_norm : ‖c‖ = R + δ / 2 := by
        have hc_eq : c = (1 + (3 * δ) / (2 * ‖x‖)) • x := by rw [add_smul, one_smul]
        rw [hc_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hx_pos.ne']; dsimp only [δ]; ring
      linarith [norm_sub_norm_le c y, norm_sub_rev y c]
    refine (lintegral_mono_set hball_sub).trans' ?_
    have hpt : ∀ y ∈ Metric.ball c (δ / 2),
        ENNReal.ofReal ((2 * δ) ^ (-((n : ℝ) + 2 * s))) ≤ ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) := by
      intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy
      have hxy : ‖x - y‖ ≤ 2 * δ := by
        have hxc : ‖x - c‖ = 3 * δ / 2 := by
          have : x - c = -(((3 * δ) / (2 * ‖x‖)) • x) := by dsimp only [c]; abel
          rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp [hx_pos.ne']
        have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by
          simpa only [← dist_eq_norm, dist_comm y c] using dist_triangle x c y
        rw [hxc] at htri; linarith
      have hxy_ne : x - y ≠ 0 := by
        intro h0; have : x = y := sub_eq_zero.mp h0; subst this
        have : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hball_sub hy
        linarith [hx.2]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hxy_ne)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hxy_ne) hxy (by linarith))
    refine (setLIntegral_mono' measurableSet_ball hpt).trans' ?_
    rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume c (half_pos hδ_pos), hd,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); dsimp only [c_low, ω_n]
    rw [show R - ‖x‖ = δ from rfl, div_pow, one_pow,
      Real.mul_rpow (by norm_num) hδ_pos.le,
      show -((n : ℝ) + 2 * s) = -(n : ℝ) + -(2 * s) by ring, Real.rpow_add hδ_pos,
      Real.rpow_neg hδ_pos.le, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
    have hδn : (0 : ℝ) < δ ^ n := pow_pos hδ_pos n
    have h1 : δ ^ (-(s * 2)) * δ ^ (s * 2) = 1 := by
      rw [← Real.rpow_add hδ_pos, neg_add_cancel, Real.rpow_zero]
    have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
      rw [← mul_pow, one_div_mul_cancel two_ne_zero, one_pow]
    have h2' : δ ^ n * (volume (Metric.ball (0 : E) 1)).toReal * 1 =
        δ ^ n * (volume (Metric.ball (0 : E) 1)).toReal * ((1 / 2 : ℝ) ^ n * 2 ^ n) := by
      rw [h2]
    field_simp [hδn.ne']; ring_nf
    simp only [Measure.real]
    calc (volume (Metric.ball (0 : E) 1)).toReal * δ ^ (-(s * 2)) * δ ^ n * δ ^ (s * 2)
        = (volume (Metric.ball (0 : E) 1)).toReal * δ ^ n * (δ ^ (-(s * 2)) * δ ^ (s * 2)) := by
            ring
      _ = δ ^ n * (volume (Metric.ball (0 : E) 1)).toReal * 1 := by rw [h1]; ring
      _ = δ ^ n * (volume (Metric.ball (0 : E) 1)).toReal * ((1 / 2 : ℝ) ^ n * 2 ^ n) := h2'
      _ = δ ^ n * (volume (Metric.ball (0 : E) 1)).toReal * (1 / 2) ^ n * 2 ^ n := by ring
  by_contra hne_top
  have hfin_int : ∫⁻ x in Metric.ball (0 : E) R,
      ∫⁻ y in (Metric.ball (0 : E) R)ᶜ, ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume < ⊤ :=
    (le_mul_of_one_le_left' one_le_two).trans_lt (lt_top_iff_ne_top.mpr hne_top)
  have hlt : ∫⁻ x in S_ann, ENNReal.ofReal (c_low * (R - ‖x‖) ^ (-2 * s)) ∂volume < ⊤ :=
    (setLIntegral_mono' hS_meas hinner_low).trans_lt ((lintegral_mono_set hS_sub).trans_lt hfin_int)
  have hint_ann : IntegrableOn (fun x : E ↦ c_low * (R - ‖x‖) ^ (-2 * s)) S_ann volume := by
    refine ⟨(((measurable_const.sub continuous_norm.measurable).pow_const (-2 * s)).const_mul
      c_low).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (setLIntegral_mono' hS_meas fun x hx ↦ ?_) hlt
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hclow_pos.le
      (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))]
  have hint_rad : IntegrableOn (fun r : ℝ ↦ (R - r) ^ (-2 * s)) (Set.Ioo (R / 2) R) volume := by
    have h1 : IntegrableOn (fun x : E ↦
        (Set.Ioo (R / 2) R).indicator (fun r ↦ c_low * (R - r) ^ (-2 * s)) ‖x‖)
        (Metric.ball (0 : E) R) volume := by
      refine (hint_ann.integrable_indicator hS_meas).integrableOn.congr_fun (fun x hx ↦ ?_)
        measurableSet_ball
      have hxr : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      by_cases hx2 : R / 2 < ‖x‖
      · have hxS : x ∈ S_ann := ⟨hx2, hxr⟩; simp [hxS, hx2, hxr]
      · have hxS : x ∉ S_ann := fun h ↦ hx2 h.1; simp [hxS, hx2]
    have h1_rad := (integrableOn_fun_norm_addHaar (E := E) (μ := volume)
      (f := (Set.Ioo (R / 2) R).indicator (fun r ↦ c_low * (R - r) ^ (-2 * s))) (r := R)).mp h1
    have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * (c_low * (R - r) ^ (-2 * s)))
        (Set.Ioo (R / 2) R) volume := by
      refine (h1_rad.mono_set (Set.Ioo_subset_Ioo_left (half_pos hR).le)).congr_fun (fun r hr ↦ ?_)
        measurableSet_Ioo
      simp [hd, hr, smul_eq_mul]
    refine (h2.const_mul (((R / 2) ^ (n - 1) * c_low)⁻¹)).mono'
      ((measurable_const.sub measurable_id).pow_const (-2 * s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)]
    have hpow : (R / 2) ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (half_pos hR).le hr.1.le _
    calc (R - r) ^ (-2 * s)
        = ((R / 2) ^ (n - 1) * c_low)⁻¹ * ((R / 2) ^ (n - 1) * (c_low * (R - r) ^ (-2 * s))) := by
          field_simp [(by positivity : (0 : ℝ) < (R / 2) ^ (n - 1) * c_low).ne']
      _ ≤ ((R / 2) ^ (n - 1) * c_low)⁻¹ * (r ^ (n - 1) * (c_low * (R - r) ^ (-2 * s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
            (mul_nonneg hclow_pos.le (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _))) (by positivity)
  have hrefl : IntegrableOn (fun u : ℝ ↦ u ^ (-2 * s)) (Set.Ioo 0 (R / 2)) volume := by
    have hmp := Measure.measurePreserving_sub_left volume R
    have hpre : (fun u : ℝ ↦ R - u) ⁻¹' Set.Ioo (R / 2) R = Set.Ioo 0 (R / 2) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    have hcomp := (hmp.integrableOn_comp_preimage
      (Homeomorph.subLeft R).toMeasurableEquiv.measurableEmbedding
      (s := Set.Ioo (R / 2) R)).mpr hint_rad
    refine hcomp.congr_fun (fun u _ ↦ ?_) (hpre ▸ measurableSet_Ioo)
    dsimp only [Function.comp_apply, Homeomorph.subLeft_apply]
    congr 1; ring
  have hiff : -1 < -2 * s := (intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hR)).mp hrefl
  linarith

/-- **Sharpness of the trace / extension threshold `s = 1/2` (subcritical regime)**: for `0 < n`,
`0 < R`, and `0 < s < 1/2`, the indicator of the ball `B_R(0) ⊆ ℝ^n` has finite `W^{s,2}`
Gagliardo energy. -/
theorem gagliardoEnergy_indicator_ball_lt_top_of_lt_half {n : ℕ} (hn : 0 < n) {R s : ℝ}
    (hR : 0 < R) (hs0 : 0 < s) (hs : s < 1 / 2) :
    TauCeti.gagliardoEnergy 2 s Set.univ
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ)) < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hd : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [hd] using hn)
  rw [gagliardoEnergy_indicator_ball_eq n R s]
  refine ENNReal.mul_lt_top (by norm_num) ?_
  let ω_n : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let C_comp : ℝ := (n : ℝ) * ω_n / (2 * s) * (2 : ℝ) ^ (2 * s)
  have hCcomp_pos : 0 < C_comp := by positivity
  have hinner_up : ∀ x ∈ Metric.ball (0 : E) R,
      ∫⁻ y in (Metric.ball (0 : E) R)ᶜ, ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume ≤
        ENNReal.ofReal (C_comp * (R - ‖x‖) ^ (-2 * s)) := by
    intro x hx
    have hxr : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    let δ : ℝ := (R - ‖x‖) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hxr)
    have htrans : ∫⁻ y in (Metric.ball (0 : E) R)ᶜ, ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume =
        ∫⁻ h in (Homeomorph.subLeft x) '' (Metric.ball (0 : E) R)ᶜ,
          ‖h‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume := by
      have hpre_sub : (fun y : E ↦ x - y) ⁻¹' ((Homeomorph.subLeft x) '' (Metric.ball (0 : E) R)ᶜ) =
          (Metric.ball (0 : E) R)ᶜ := by ext y; simp [Homeomorph.subLeft]
      conv_lhs => rw [← hpre_sub]
      exact (Measure.measurePreserving_sub_left volume x).setLIntegral_comp_preimage_emb
        (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding
        (fun h : E ↦ ‖h‖ₑ ^ (-((n : ℝ) + 2 * s)))
        ((Homeomorph.subLeft x) '' (Metric.ball (0 : E) R)ᶜ)
    have hsub_compl : (Homeomorph.subLeft x) '' (Metric.ball (0 : E) R)ᶜ ⊆
        (Metric.closedBall (0 : E) δ)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      have hyR : R ≤ ‖y‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
      have htri : R ≤ ‖x‖ + ‖x - y‖ := by
        have h1 := norm_add_le x (y - x)
        rw [add_sub_cancel, norm_sub_rev] at h1
        exact hyR.trans h1
      change δ < ‖x - y‖; dsimp only [δ]; linarith
    have hint_ext := integral_norm_rpow_compl_closedBall (ν := volume) (E := E)
      (s := -((n : ℝ) + 2 * s)) (R := δ) (by rw [hd]; linarith) hδ_pos
    rw [htrans]; refine (lintegral_mono_set hsub_compl).trans ?_
    have hm_ext : Measurable (fun h : E ↦ ‖h‖ ^ (-((n : ℝ) + 2 * s))) := by fun_prop
    have hpt_ext (h : E) (hh : h ≠ 0) : ‖h‖ₑ ^ (-((n : ℝ) + 2 * s)) =
        ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + 2 * s))) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh)]
    have heq_lin : ∫⁻ h in (Metric.closedBall (0 : E) δ)ᶜ,
        ‖h‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume =
        ENNReal.ofReal (∫ h in (Metric.closedBall (0 : E) δ)ᶜ,
          ‖h‖ ^ (-((n : ℝ) + 2 * s)) ∂volume) := by
      have hcongr : ∫⁻ h in (Metric.closedBall (0 : E) δ)ᶜ,
          ‖h‖ₑ ^ (-((n : ℝ) + 2 * s)) ∂volume =
          ∫⁻ h in (Metric.closedBall (0 : E) δ)ᶜ,
            ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + 2 * s))) ∂volume :=
        setLIntegral_congr_fun measurableSet_closedBall.compl fun h hh ↦
          hpt_ext h (by rintro rfl; simp [Metric.mem_closedBall, hδ_pos.le] at hh)
      have hfi_ext : HasFiniteIntegral (fun h : E ↦ ‖h‖ ^ (-((n : ℝ) + 2 * s)))
          (volume.restrict (Metric.closedBall (0 : E) δ)ᶜ) := by
        have hfin := setLIntegral_compl_ball_enorm_rpow_lt_top (F := E) (mul_pos two_pos hs0) hδ_pos
        rw [hd] at hfin
        rw [HasFiniteIntegral]
        have hball_c : MeasurableSet (Metric.ball (0 : E) δ)ᶜ := measurableSet_ball.compl
        refine lt_of_le_of_lt (lintegral_mono_set (Set.compl_subset_compl.mpr
          Metric.ball_subset_closedBall)) ?_
        refine lt_of_le_of_lt (setLIntegral_mono' hball_c fun h hh ↦ ?_) hfin
        have hh0 : h ≠ 0 := by rintro rfl; simp [Metric.mem_ball, hδ_pos] at hh
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← hpt_ext h hh0]
      rw [hcongr, ofReal_integral_eq_lintegral_ofReal ⟨hm_ext.aestronglyMeasurable, hfi_ext⟩
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    rw [heq_lin, hint_ext, hd]; refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [C_comp, δ, ω_n]
    have hexp : (n : ℝ) + -((n : ℝ) + 2 * s) = -2 * s := by ring
    rw [hexp, Real.div_rpow (sub_nonneg.mpr hxr.le) zero_le_two,
      show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg zero_le_two]
    field_simp [(by positivity : (0 : ℝ) < 2 * s).ne']; ring_nf; exact le_rfl
  refine (setLIntegral_mono' measurableSet_ball hinner_up).trans_lt ?_
  have hint_rad : IntegrableOn (fun x : E ↦ C_comp * (R - ‖x‖) ^ (-2 * s))
      (Metric.ball (0 : E) R) volume := by
    have hrefl : IntegrableOn (fun r : ℝ ↦ (R - r) ^ (-2 * s)) (Set.Ioo 0 R) volume := by
      have hbase : IntegrableOn (fun r : ℝ ↦ r ^ (-2 * s)) (Set.Ioo 0 R) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
      have hmp := Measure.measurePreserving_sub_left volume R
      have hpre : (fun r : ℝ ↦ R - r) ⁻¹' Set.Ioo 0 R = Set.Ioo 0 R := by
        ext r; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage
        (Homeomorph.subLeft R).toMeasurableEquiv.measurableEmbedding
        (s := Set.Ioo 0 R)).mpr hbase
    refine (integrableOn_fun_norm_addHaar (E := E) (μ := volume)
      (f := fun r ↦ C_comp * (R - r) ^ (-2 * s)) (r := R)).mpr ?_
    refine (hrefl.const_mul (R ^ (n - 1) * C_comp)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [hd, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _)
      (mul_nonneg hCcomp_pos.le (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _))), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.1.le hr.2.le _) hCcomp_pos.le)
      (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)
  let g_ind : E → ℝ := (Metric.ball (0 : E) R).indicator fun x ↦ C_comp * (R - ‖x‖) ^ (-2 * s)
  have hg_nn : ∀ x : E, 0 ≤ g_ind x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : E) R
    · have hxr : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [g_ind, hx, mul_nonneg hCcomp_pos.le (Real.rpow_nonneg (sub_nonneg.mpr hxr.le) _)]
    · simp [g_ind, hx]
  have heq_out : ∫⁻ x in Metric.ball (0 : E) R,
      ENNReal.ofReal (C_comp * (R - ‖x‖) ^ (-2 * s)) ∂volume =
      ENNReal.ofReal (∫ x, g_ind x ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((integrable_indicator_iff measurableSet_ball).mpr hint_rad)
      (ae_of_all _ hg_nn), ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : E) R
    · simp [hx]
    · simp [hx]
  rw [heq_out]; exact ENNReal.ofReal_lt_top

end IndicatorBallSharpness

end MeasureTheory
