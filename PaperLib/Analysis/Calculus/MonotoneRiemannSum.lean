/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Dirac

/-!
# Midpoint Riemann Sums for Monotone Functions on `(0, 1)` and Quantile Approximations

This module defines the `K`-point midpoint Riemann sum `midpointRiemannSum f K` on `(0, 1)` and
proves that it converges to `∫ u in Set.Ioo 0 1, f u` as `K → ∞` for every monotone or antitone
integrable function `f` on `(0, 1)`, without requiring boundedness near the endpoints `0` and `1`.

As a probabilistic consequence via inverse transform sampling (`Measure.map_quantile_volume_Ioo`),
the midpoint Riemann sum of the quantile function `μ.quantile` of any integrable real probability
measure `μ` converges to the mean `∫ x, x ∂μ`.

## Main definitions

* `MeasureTheory.midpointRiemannSum`: the `K`-point midpoint Riemann sum on `(0, 1)`.

## Main theorems

* `MeasureTheory.tendsto_midpointRiemannSum_Ioo`: convergence of midpoint Riemann sums for
  monotone integrable functions on `(0, 1)`.
* `MeasureTheory.tendsto_midpointRiemannSum_antitone_Ioo`: convergence of midpoint Riemann sums
  for antitone integrable functions on `(0, 1)`.
* `MeasureTheory.tendsto_midpointRiemannSum_quantile`: convergence of midpoint quantile sums to
  the mean for integrable real probability measures.
* `MeasureTheory.midpointRiemannSum_id_Ioo_tendsto`,
  `MeasureTheory.midpointRiemannSum_dirac_quantile`: concrete non-degenerate witnesses.

## References

* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace MeasureTheory

/-- The `K`-point midpoint Riemann sum of `f : ℝ → ℝ` on `(0, 1)`:
`(1 / K) * ∑ k : Fin K, f ((k + 1 / 2) / K)`. -/
def midpointRiemannSum (f : ℝ → ℝ) (K : ℕ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, f (((k.val : ℝ) + 1 / 2) / (K : ℝ))

/-- Definitional unfolding of `midpointRiemannSum`. -/
theorem midpointRiemannSum_def (f : ℝ → ℝ) (K : ℕ) :
    midpointRiemannSum f K =
      (1 / (K : ℝ)) * ∑ k : Fin K, f (((k.val : ℝ) + 1 / 2) / (K : ℝ)) := rfl

/-- The `0`-point midpoint Riemann sum vanishes. -/
@[simp]
theorem midpointRiemannSum_zero (f : ℝ → ℝ) : midpointRiemannSum f 0 = 0 := by
  simp [midpointRiemannSum_def]

/-! ### 1. Monotone Integral Sandwich and Endpoint Tail Estimates -/

private theorem midpointRiemannSum_neg (f : ℝ → ℝ) (K : ℕ) :
    midpointRiemannSum (-f) K = -midpointRiemannSum f K := by
  simp [midpointRiemannSum_def, Finset.sum_neg_distrib]

private theorem integral_Ioo_bounds_of_monotoneOn {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1))
    {K : ℕ} (hK : 2 ≤ K) :
    midpointRiemannSum f K - (1 / (K : ℝ)) * f (1 - 1 / (2 * (K : ℝ))) ≤
      ∫ u in Ioo (1 / (2 * (K : ℝ))) (1 - 1 / (2 * (K : ℝ))), f u ∧
    ∫ u in Ioo (1 / (2 * (K : ℝ))) (1 - 1 / (2 * (K : ℝ))), f u ≤
      midpointRiemannSum f K - (1 / (K : ℝ)) * f (1 / (2 * (K : ℝ))) := by
  let x : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) / (K : ℝ)
  have hK_pos : (0 : ℝ) < K := by positivity
  have hx0 : x 0 = 1 / (2 * (K : ℝ)) := by
    simp only [x, Nat.cast_zero, zero_add]
    ring
  have hxK1 : x (K - 1) = 1 - 1 / (2 * (K : ℝ)) := by
    simp only [x]
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    field_simp
    ring
  have hx_mem : ∀ k < K, x k ∈ Ioo (0 : ℝ) 1 := by
    intro k hk
    have hk_le : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
    refine ⟨div_pos (by positivity) hK_pos, ?_⟩
    rw [div_lt_one hK_pos]
    linarith
  have hx_le : ∀ k : ℕ, x k ≤ x (k + 1) := by
    intro k
    refine div_le_div_of_nonneg_right ?_ hK_pos.le
    push_cast
    linarith
  have hx_diff : ∀ k : ℕ, x (k + 1) - x k = 1 / (K : ℝ) := by
    intro k
    simp only [x]
    push_cast
    field_simp
    ring
  have h_iv_int : ∀ k < K - 1, IntervalIntegrable f volume (x k) (x (k + 1)) := by
    intro k hk
    have hk0 : x k ∈ Ioo (0 : ℝ) 1 := hx_mem k (by omega)
    have hk1 : x (k + 1) ∈ Ioo (0 : ℝ) 1 := hx_mem (k + 1) (by omega)
    have hsub : Ioc (x k) (x (k + 1)) ⊆ Ioo (0 : ℝ) 1 :=
      fun u hu ↦ ⟨hk0.1.trans hu.1, hu.2.trans_lt hk1.2⟩
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hx_le k)).mpr (hf_int.mono_set hsub)
  have h_low_each : ∀ k < K - 1,
      (1 / (K : ℝ)) * f (x k) ≤ ∫ u in x k..x (k + 1), f u := by
    intro k hk
    have hk0 : x k ∈ Ioo (0 : ℝ) 1 := hx_mem k (by omega)
    have hk1 : x (k + 1) ∈ Ioo (0 : ℝ) 1 := hx_mem (k + 1) (by omega)
    have hle : ∫ u in x k..x (k + 1), f (x k) ≤ ∫ u in x k..x (k + 1), f u := by
      refine intervalIntegral.integral_mono_on (hx_le k) intervalIntegrable_const
        (h_iv_int k hk) fun u hu ↦ ?_
      exact hf_mono hk0 ⟨hk0.1.trans_le hu.1, hu.2.trans_lt hk1.2⟩ hu.1
    rw [intervalIntegral.integral_const, smul_eq_mul, hx_diff k] at hle
    exact hle
  have h_hi_each : ∀ k < K - 1,
      ∫ u in x k..x (k + 1), f u ≤ (1 / (K : ℝ)) * f (x (k + 1)) := by
    intro k hk
    have hk0 : x k ∈ Ioo (0 : ℝ) 1 := hx_mem k (by omega)
    have hk1 : x (k + 1) ∈ Ioo (0 : ℝ) 1 := hx_mem (k + 1) (by omega)
    have hle : ∫ u in x k..x (k + 1), f u ≤ ∫ u in x k..x (k + 1), f (x (k + 1)) := by
      refine intervalIntegral.integral_mono_on (hx_le k) (h_iv_int k hk)
        intervalIntegrable_const fun u hu ↦ ?_
      exact hf_mono ⟨hk0.1.trans_le hu.1, hu.2.trans_lt hk1.2⟩ hk1 hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul, hx_diff k] at hle
    exact hle
  have h_sum_iv :
      ∑ k ∈ Finset.range (K - 1), ∫ u in x k..x (k + 1), f u =
        ∫ u in Ioo (1 / (2 * (K : ℝ))) (1 - 1 / (2 * (K : ℝ))), f u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals h_iv_int]
    have h0K : x 0 ≤ x (K - 1) := by
      refine div_le_div_of_nonneg_right ?_ hK_pos.le
      have : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    rw [intervalIntegral.integral_of_le h0K, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      hx0, hxK1]
  have h_full_sum :
      midpointRiemannSum f K = (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, f (x k) := by
    rw [midpointRiemannSum_def, Fin.sum_univ_eq_sum_range (fun k ↦ f (x k)) K]
  have h_split_hi :
      ∑ k ∈ Finset.range K, f (x k) =
        (∑ k ∈ Finset.range (K - 1), f (x k)) + f (x (K - 1)) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
  have h_split_lo :
      ∑ k ∈ Finset.range K, f (x k) =
        f (x 0) + ∑ k ∈ Finset.range (K - 1), f (x (k + 1)) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ']
    ring
  have h_low_sum :
      ∑ k ∈ Finset.range (K - 1), (1 / (K : ℝ)) * f (x k) =
        midpointRiemannSum f K - (1 / (K : ℝ)) * f (1 - 1 / (2 * (K : ℝ))) := by
    rw [← Finset.mul_sum, h_full_sum, h_split_hi, hxK1]
    ring
  have h_hi_sum :
      ∑ k ∈ Finset.range (K - 1), (1 / (K : ℝ)) * f (x (k + 1)) =
        midpointRiemannSum f K - (1 / (K : ℝ)) * f (1 / (2 * (K : ℝ))) := by
    rw [← Finset.mul_sum, h_full_sum, h_split_lo, hx0]
    ring
  refine ⟨?_, ?_⟩
  · rw [← h_low_sum, ← h_sum_iv]
    exact Finset.sum_le_sum fun k hk ↦ h_low_each k (Finset.mem_range.mp hk)
  · rw [← h_hi_sum, ← h_sum_iv]
    exact Finset.sum_le_sum fun k hk ↦ h_hi_each k (Finset.mem_range.mp hk)

private theorem tendsto_half_inv (c : ℝ) :
    Tendsto (fun K : ℕ ↦ c / (2 * (K : ℝ))) atTop (nhds 0) := by
  have h : (fun K : ℕ ↦ c / (2 * (K : ℝ))) = fun K : ℕ ↦ (c / 2) * (K : ℝ)⁻¹ := by
    ext K
    ring
  rw [h, ← mul_zero (c / 2)]
  exact tendsto_const_nhds.mul tendsto_natCast_atTop_atTop.inv_tendsto_atTop

private theorem tendsto_setIntegral_Ioo_shrink {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    Tendsto
      (fun K : ℕ ↦ ∫ u in Ioo (1 / (2 * (K : ℝ))) (1 - 1 / (2 * (K : ℝ))), f u)
      atTop (nhds (∫ u in Ioo (0 : ℝ) 1, f u)) := by
  let a : ℕ → ℝ := fun K ↦ 1 / (2 * (K : ℝ))
  let b : ℕ → ℝ := fun K ↦ 1 - 1 / (2 * (K : ℝ))
  have ha : Tendsto a atTop (nhds 0) := tendsto_half_inv 1
  have hb : Tendsto b atTop (nhds 1) := by
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_half_inv 1)
  have h_eq : ∀ᶠ K : ℕ in atTop,
      ∫ u in Ioo (a K) (b K), f u =
        ∫ u in Ioo (0 : ℝ) 1, (Ioo (a K) (b K)).indicator f u := by
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hK_pos : (0 : ℝ) < K := by positivity
    have ha_pos : 0 < a K := div_pos zero_lt_one (by positivity)
    have hb_lt : b K < 1 := by
      simp only [b, sub_lt_self_iff]
      positivity
    have hsub : Ioo (a K) (b K) ⊆ Ioo (0 : ℝ) 1 :=
      fun u hu ↦ ⟨ha_pos.trans hu.1, hu.2.trans hb_lt⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖f u‖)
    (Eventually.of_forall fun K ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioo)
    (Eventually.of_forall fun K ↦ Eventually.of_forall fun u ↦ ?_)
    hf_int.norm ?_
  · by_cases hu : u ∈ Ioo (a K) (b K)
    · simp [hu]
    · simp [hu]
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    have h1 : ∀ᶠ K : ℕ in atTop, a K < u := ha.eventually (eventually_lt_nhds hu.1)
    have h2 : ∀ᶠ K : ℕ in atTop, u < b K := hb.eventually (eventually_gt_nhds hu.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1, h2] with K hK1 hK2
    simp [Set.mem_Ioo.mpr ⟨hK1, hK2⟩]

private theorem tendsto_setIntegral_Ioo_left_tail {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo (0 : ℝ) 1)) :
    Tendsto (fun K : ℕ ↦ ∫ u in Ioo (0 : ℝ) (1 / (2 * (K : ℝ))), g u) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun K ↦ 1 / (2 * (K : ℝ))
  have ha : Tendsto a atTop (nhds 0) := tendsto_half_inv 1
  have h_eq : ∀ᶠ K : ℕ in atTop,
      ∫ u in Ioo (0 : ℝ) (a K), g u =
        ∫ u in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (a K)).indicator g u := by
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hK_ge : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have ha_lt : a K < 1 := by
      simp only [a]
      rw [div_lt_one (by positivity)]
      linarith
    have hsub : Ioo (0 : ℝ) (a K) ⊆ Ioo (0 : ℝ) 1 :=
      fun u hu ↦ ⟨hu.1, hu.2.trans ha_lt⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  suffices Tendsto (fun K : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (a K)).indicator g u)
      atTop (nhds (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) by
    simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖)
    (Eventually.of_forall fun K ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioo)
    (Eventually.of_forall fun K ↦ Eventually.of_forall fun u ↦ ?_)
    hg_int.norm ?_
  · by_cases hu : u ∈ Ioo (0 : ℝ) (a K)
    · simp [hu]
    · simp [hu]
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    have h1 : ∀ᶠ K : ℕ in atTop, a K < u := ha.eventually (eventually_lt_nhds hu.1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with K hK
    have hnot : u ∉ Ioo (0 : ℝ) (a K) := fun hmem ↦ (not_lt_of_ge hK.le) hmem.2
    simp [hnot]

private theorem tendsto_setIntegral_Ioo_right_tail {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo (0 : ℝ) 1)) :
    Tendsto (fun K : ℕ ↦ ∫ u in Ioo (1 - 1 / (2 * (K : ℝ))) (1 : ℝ), g u) atTop (nhds 0) := by
  let b : ℕ → ℝ := fun K ↦ 1 - 1 / (2 * (K : ℝ))
  have hb : Tendsto b atTop (nhds 1) := by
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_half_inv 1)
  have h_eq : ∀ᶠ K : ℕ in atTop,
      ∫ u in Ioo (b K) (1 : ℝ), g u =
        ∫ u in Ioo (0 : ℝ) 1, (Ioo (b K) (1 : ℝ)).indicator g u := by
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hK_ge : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hb_pos : 0 < b K := by
      simp only [b, sub_pos]
      rw [div_lt_one (by positivity)]
      linarith
    have hsub : Ioo (b K) (1 : ℝ) ⊆ Ioo (0 : ℝ) 1 :=
      fun u hu ↦ ⟨hb_pos.trans hu.1, hu.2⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  suffices Tendsto (fun K : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, (Ioo (b K) (1 : ℝ)).indicator g u)
      atTop (nhds (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) by
    simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖)
    (Eventually.of_forall fun K ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioo)
    (Eventually.of_forall fun K ↦ Eventually.of_forall fun u ↦ ?_)
    hg_int.norm ?_
  · by_cases hu : u ∈ Ioo (b K) (1 : ℝ)
    · simp [hu]
    · simp [hu]
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    have h1 : ∀ᶠ K : ℕ in atTop, u < b K := hb.eventually (eventually_gt_nhds hu.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with K hK
    have hnot : u ∉ Ioo (b K) (1 : ℝ) := fun hmem ↦ (not_lt_of_ge hK.le) hmem.1
    simp [hnot]

private theorem tendsto_left_endpoint_term {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) * f (1 / (2 * (K : ℝ)))) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun K ↦ 1 / (2 * (K : ℝ))
  have h_half_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h_bound : ∀ᶠ K : ℕ in atTop,
      ‖(1 / (2 * (K : ℝ))) * f (a K)‖ ≤
        (1 / (2 * (K : ℝ))) * |f (1 / 2)| + ∫ u in Ioo (0 : ℝ) (a K), ‖f u‖ := by
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hK_ge : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK_pos : (0 : ℝ) < K := by positivity
    have ha_pos : 0 < a K := div_pos zero_lt_one (by positivity)
    have ha_le_half : a K ≤ 1 / 2 := by
      simp only [a]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have ha_mem : a K ∈ Ioo (0 : ℝ) 1 := ⟨ha_pos, ha_le_half.trans_lt (by norm_num)⟩
    have h_int_nonneg : 0 ≤ ∫ u in Ioo (0 : ℝ) (a K), ‖f u‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    rcases le_or_gt 0 (f (a K)) with hfa | hfa
    · have hle : |f (a K)| ≤ |f (1 / 2)| := by
        rw [abs_of_nonneg hfa]
        exact (hf_mono ha_mem h_half_mem ha_le_half).trans (le_abs_self _)
      calc (1 / (2 * (K : ℝ))) * |f (a K)|
          ≤ (1 / (2 * (K : ℝ))) * |f (1 / 2)| :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (1 / (2 * (K : ℝ))) * |f (1 / 2)| + ∫ u in Ioo (0 : ℝ) (a K), ‖f u‖ :=
            le_add_of_nonneg_right h_int_nonneg
    · have hsub : Ioo (0 : ℝ) (a K) ⊆ Ioo (0 : ℝ) 1 :=
        fun u hu ↦ ⟨hu.1, hu.2.trans ha_mem.2⟩
      have hint_sub : IntegrableOn (fun u ↦ ‖f u‖) (Ioo (0 : ℝ) (a K)) :=
        IntegrableOn.mono_set hf_int.norm hsub
      have h_const_int : IntegrableOn (fun _ : ℝ ↦ |f (a K)|) (Ioo (0 : ℝ) (a K)) := by
        refine integrableOn_const (hs := ?_)
        exact measure_Ioo_lt_top.ne
      have h_mono_int :
          ∫ _ in Ioo (0 : ℝ) (a K), |f (a K)| ≤ ∫ u in Ioo (0 : ℝ) (a K), ‖f u‖ := by
        refine setIntegral_mono_on h_const_int hint_sub measurableSet_Ioo fun u hu ↦ ?_
        have hu_mem : u ∈ Ioo (0 : ℝ) 1 := hsub hu
        have hfu : f u ≤ f (a K) := hf_mono hu_mem ha_mem hu.2.le
        rw [abs_of_neg hfa, Real.norm_eq_abs]
        exact (neg_le_neg hfu).trans (neg_le_abs _)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ha_pos.le] at h_mono_int
      rw [sub_zero] at h_mono_int
      calc (1 / (2 * (K : ℝ))) * |f (a K)|
          = a K * |f (a K)| := rfl
        _ ≤ ∫ u in Ioo (0 : ℝ) (a K), ‖f u‖ := h_mono_int
        _ ≤ (1 / (2 * (K : ℝ))) * |f (1 / 2)| + ∫ u in Ioo (0 : ℝ) (a K), ‖f u‖ :=
            le_add_of_nonneg_left (by positivity)
  have h_rhs :
      Tendsto (fun K : ℕ ↦ (1 / (2 * (K : ℝ))) * |f (1 / 2)| + ∫ u in Ioo (0 : ℝ) (a K), ‖f u‖)
        atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ (1 / (2 * (K : ℝ))) * |f (1 / 2)|) atTop (nhds 0) := by
      simpa using (tendsto_half_inv 1).mul_const |f (1 / 2)|
    have h2 : Tendsto (fun K : ℕ ↦ ∫ u in Ioo (0 : ℝ) (a K), ‖f u‖) atTop (nhds 0) :=
      tendsto_setIntegral_Ioo_left_tail hf_int.norm
    simpa using h1.add h2
  have h_half : Tendsto (fun K : ℕ ↦ (1 / (2 * (K : ℝ))) * f (a K)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_bound h_rhs)
  have h_eq : (fun K : ℕ ↦ (1 / (K : ℝ)) * f (a K)) =
      fun K : ℕ ↦ 2 * ((1 / (2 * (K : ℝ))) * f (a K)) := by
    ext K
    ring
  change Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) * f (a K)) atTop (nhds 0)
  rw [h_eq]
  simpa using h_half.const_mul 2

private theorem tendsto_right_endpoint_term {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) * f (1 - 1 / (2 * (K : ℝ)))) atTop (nhds 0) := by
  let b : ℕ → ℝ := fun K ↦ 1 - 1 / (2 * (K : ℝ))
  have h_half_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h_bound : ∀ᶠ K : ℕ in atTop,
      ‖(1 / (2 * (K : ℝ))) * f (b K)‖ ≤
        (1 / (2 * (K : ℝ))) * |f (1 / 2)| + ∫ u in Ioo (b K) (1 : ℝ), ‖f u‖ := by
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hK_ge : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK_pos : (0 : ℝ) < K := by positivity
    have h_inv_le : 1 / (2 * (K : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hb_lt_one : b K < 1 := by
      simp only [b, sub_lt_self_iff]
      positivity
    have h_half_le_b : (1 / 2 : ℝ) ≤ b K := by
      simp only [b]
      linarith
    have hb_mem : b K ∈ Ioo (0 : ℝ) 1 :=
      ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le h_half_le_b, hb_lt_one⟩
    have h_int_nonneg : 0 ≤ ∫ u in Ioo (b K) (1 : ℝ), ‖f u‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    rcases le_or_gt (f (b K)) 0 with hfb | hfb
    · have hle : |f (b K)| ≤ |f (1 / 2)| := by
        rw [abs_of_nonpos hfb]
        exact (neg_le_neg (hf_mono h_half_mem hb_mem h_half_le_b)).trans (neg_le_abs _)
      calc (1 / (2 * (K : ℝ))) * |f (b K)|
          ≤ (1 / (2 * (K : ℝ))) * |f (1 / 2)| :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (1 / (2 * (K : ℝ))) * |f (1 / 2)| + ∫ u in Ioo (b K) (1 : ℝ), ‖f u‖ :=
            le_add_of_nonneg_right h_int_nonneg
    · have hsub : Ioo (b K) (1 : ℝ) ⊆ Ioo (0 : ℝ) 1 :=
        fun u hu ↦ ⟨hb_mem.1.trans hu.1, hu.2⟩
      have hint_sub : IntegrableOn (fun u ↦ ‖f u‖) (Ioo (b K) (1 : ℝ)) :=
        IntegrableOn.mono_set hf_int.norm hsub
      have h_const_int : IntegrableOn (fun _ : ℝ ↦ |f (b K)|) (Ioo (b K) (1 : ℝ)) := by
        refine integrableOn_const (hs := ?_)
        exact measure_Ioo_lt_top.ne
      have h_mono_int :
          ∫ _ in Ioo (b K) (1 : ℝ), |f (b K)| ≤ ∫ u in Ioo (b K) (1 : ℝ), ‖f u‖ := by
        refine setIntegral_mono_on h_const_int hint_sub measurableSet_Ioo fun u hu ↦ ?_
        have hu_mem : u ∈ Ioo (0 : ℝ) 1 := hsub hu
        have hfu : f (b K) ≤ f u := hf_mono hb_mem hu_mem hu.1.le
        rw [abs_of_pos hfb, Real.norm_eq_abs]
        exact hfu.trans (le_abs_self _)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hb_lt_one.le] at h_mono_int
      have h_len : (1 : ℝ) - b K = 1 / (2 * (K : ℝ)) := by
        simp only [b]
        ring
      rw [h_len] at h_mono_int
      calc (1 / (2 * (K : ℝ))) * |f (b K)|
          ≤ ∫ u in Ioo (b K) (1 : ℝ), ‖f u‖ := h_mono_int
        _ ≤ (1 / (2 * (K : ℝ))) * |f (1 / 2)| + ∫ u in Ioo (b K) (1 : ℝ), ‖f u‖ :=
            le_add_of_nonneg_left (by positivity)
  have h_rhs :
      Tendsto (fun K : ℕ ↦ (1 / (2 * (K : ℝ))) * |f (1 / 2)| + ∫ u in Ioo (b K) (1 : ℝ), ‖f u‖)
        atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ (1 / (2 * (K : ℝ))) * |f (1 / 2)|) atTop (nhds 0) := by
      simpa using (tendsto_half_inv 1).mul_const |f (1 / 2)|
    have h2 : Tendsto (fun K : ℕ ↦ ∫ u in Ioo (b K) (1 : ℝ), ‖f u‖) atTop (nhds 0) :=
      tendsto_setIntegral_Ioo_right_tail hf_int.norm
    simpa using h1.add h2
  have h_half : Tendsto (fun K : ℕ ↦ (1 / (2 * (K : ℝ))) * f (b K)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_bound h_rhs)
  have h_eq : (fun K : ℕ ↦ (1 / (K : ℝ)) * f (b K)) =
      fun K : ℕ ↦ 2 * ((1 / (2 * (K : ℝ))) * f (b K)) := by
    ext K
    ring
  change Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) * f (b K)) atTop (nhds 0)
  rw [h_eq]
  simpa using h_half.const_mul 2

/-! ### 2. Convergence of Midpoint Riemann Sums for Monotone and Antitone Functions -/

/-- **Midpoint Riemann sum convergence for monotone functions.** If `f : ℝ → ℝ` is monotone and
integrable on `(0, 1)`, then its `K`-point midpoint Riemann sums converge to
`∫ u in Set.Ioo 0 1, f u` as `K → ∞`. -/
theorem tendsto_midpointRiemannSum_Ioo {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    Tendsto (midpointRiemannSum f) atTop (nhds (∫ u in Ioo (0 : ℝ) 1, f u)) := by
  let a : ℕ → ℝ := fun K ↦ 1 / (2 * (K : ℝ))
  let b : ℕ → ℝ := fun K ↦ 1 - 1 / (2 * (K : ℝ))
  let L : ℕ → ℝ := fun K ↦ (∫ u in Ioo (a K) (b K), f u) + (1 / (K : ℝ)) * f (a K)
  let U : ℕ → ℝ := fun K ↦ (∫ u in Ioo (a K) (b K), f u) + (1 / (K : ℝ)) * f (b K)
  have hL : Tendsto L atTop (nhds (∫ u in Ioo (0 : ℝ) 1, f u)) := by
    simpa [L, a, b] using (tendsto_setIntegral_Ioo_shrink hf_int).add
      (tendsto_left_endpoint_term hf_mono hf_int)
  have hU : Tendsto U atTop (nhds (∫ u in Ioo (0 : ℝ) 1, f u)) := by
    simpa [U, a, b] using (tendsto_setIntegral_Ioo_shrink hf_int).add
      (tendsto_right_endpoint_term hf_mono hf_int)
  have h_le_L : ∀ᶠ K : ℕ in atTop, L K ≤ midpointRiemannSum f K := by
    filter_upwards [eventually_ge_atTop 2] with K hK
    have h2 := (integral_Ioo_bounds_of_monotoneOn hf_mono hf_int hK).2
    dsimp only [L, a, b]
    linarith
  have h_U_ge : ∀ᶠ K : ℕ in atTop, midpointRiemannSum f K ≤ U K := by
    filter_upwards [eventually_ge_atTop 2] with K hK
    have h1 := (integral_Ioo_bounds_of_monotoneOn hf_mono hf_int hK).1
    dsimp only [U, a, b]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU h_le_L h_U_ge

/-- **Midpoint Riemann sum convergence for antitone functions.** If `f : ℝ → ℝ` is antitone and
integrable on `(0, 1)`, then its `K`-point midpoint Riemann sums converge to
`∫ u in Set.Ioo 0 1, f u` as `K → ∞`. -/
theorem tendsto_midpointRiemannSum_antitone_Ioo {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioo (0 : ℝ) 1)) (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    Tendsto (midpointRiemannSum f) atTop (nhds (∫ u in Ioo (0 : ℝ) 1, f u)) := by
  have h_neg := tendsto_midpointRiemannSum_Ioo hf_anti.neg hf_int.neg
  have h_fun : midpointRiemannSum f = fun K ↦ -midpointRiemannSum (-f) K := by
    ext K
    rw [midpointRiemannSum_neg, neg_neg]
  have h_int : ∫ u in Ioo (0 : ℝ) 1, f u = -(∫ u in Ioo (0 : ℝ) 1, (-f) u) := by
    change ∫ u in Ioo (0 : ℝ) 1, f u = -(∫ u in Ioo (0 : ℝ) 1, -f u)
    rw [integral_neg, neg_neg]
  rw [h_fun, h_int]
  exact h_neg.neg

/-! ### 3. Quantile Midpoint Riemann Sums and Witnesses -/

/-- **Quantile midpoint approximation to the mean.** For any integrable probability measure `μ` on
`ℝ`, the midpoint Riemann sums of its quantile function `μ.quantile` on `(0, 1)` converge to
the mean `∫ x, x ∂μ`. -/
theorem tendsto_midpointRiemannSum_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Tendsto
      (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k : Fin K, μ.quantile (((k.val : ℝ) + 1 / 2) / (K : ℝ)))
      atTop (nhds (∫ x : ℝ, x ∂μ)) := by
  have h_int : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hμ
  have h_lim := tendsto_midpointRiemannSum_Ioo (Measure.monotoneOn_quantile μ) h_int
  have h_eq : ∫ u in Ioo (0 : ℝ) 1, μ.quantile u = ∫ x : ℝ, x ∂μ := by
    conv_rhs => rw [← Measure.map_quantile_volume_Ioo μ]
    rw [integral_map (f := fun x : ℝ ↦ x) (Measure.measurable_quantile μ).aemeasurable
      aestronglyMeasurable_id]
  rwa [h_eq] at h_lim

/-- Non-degenerate witness: midpoint Riemann sums of `id` on `(0, 1)` converge to `1 / 2`. -/
theorem midpointRiemannSum_id_Ioo_tendsto :
    Tendsto (midpointRiemannSum id) atTop (nhds ((1 : ℝ) / 2)) := by
  have h_int : IntegrableOn (id : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    (continuousOn_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h_lim := tendsto_midpointRiemannSum_Ioo monotoneOn_id h_int
  have h_val : ∫ u in Ioo (0 : ℝ) 1, (id u) = 1 / 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    change ∫ x in (0 : ℝ)..1, x = 1 / 2
    rw [integral_id]
    norm_num
  rwa [h_val] at h_lim

/-- Non-degenerate witness: quantile midpoint Riemann sums of `Measure.dirac c` converge to `c`. -/
theorem midpointRiemannSum_dirac_quantile (c : ℝ) :
    Tendsto
      (fun K : ℕ ↦
        (1 / (K : ℝ)) * ∑ k : Fin K, (Measure.dirac c).quantile (((k.val : ℝ) + 1 / 2) / (K : ℝ)))
      atTop (nhds c) := by
  have h_lim := tendsto_midpointRiemannSum_quantile (Measure.dirac c) (integrable_dirac (by simp))
  simpa using h_lim

end MeasureTheory
