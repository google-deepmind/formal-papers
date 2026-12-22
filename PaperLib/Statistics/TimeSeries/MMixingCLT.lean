/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.TimeSeries.MMixing
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Statistics.TimeSeries.MMixingBlocks
import PaperLib.Statistics.TimeSeries.MMixingMoments

/-!
# Berkes–Hörmann–Schauer Stationary $M_p$-Mixing Central Limit Theorem

This module proves the Berkes–Hörmann–Schauer stationary $M_p$-mixing Central Limit Theorem via
Bernstein's big-block/small-block decomposition and Lyapunov's triangular-array criterion for
two-sided strictly stationary real-valued time series $X : \mathbb{Z} \to \Omega \to \mathbb{R}$
with $p > 2$ and polynomial rate $\varrho_m = O(m^{-A})$ ($A > 1$), together with a `Finset.range`
counterpart, an $\eta$-parameterized corollary, and a concrete causal AR(1) example.

## Main results

* `ProbabilityTheory.IsIntStationary.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith`:
  stationary $M_p$-mixing CLT
  $\sqrt{n}\bigl(\frac{1}{n}\sum_{t = 1}^{n} X_t - \mathbb{E}[X_0]\bigr)
  \Rightarrow \mathcal{N}(0, \nu^2)$ ($\nu^2 = \mathrm{longRunVariance}\; X\; \mu$, $p > 2$,
  $A > 1$).
* `ProbabilityTheory.IsIntStationary.tendstoInDistribution_inv_sqrt_mul_sum_range_sub`:
  `Finset.range n` counterpart
  $(1 / \sqrt{n}) \sum_{k = 0}^{n - 1} (X_{k + 1} - \mathbb{E}[X_0])
  \Rightarrow \mathcal{N}(0, \nu^2)$.
* `ProbabilityTheory.IsIntStationary.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith_eta`:
  convenience corollary under a stronger $\eta$-dependent lower bound on $A$ (which implies
  $1 < A$).
* `ProbabilityTheory.exists_nontrivial_mMixing_clt_witness`: concrete causal AR(1) example
  satisfying the $M_p$-mixing CLT with strictly positive `longRunVariance` ($\nu^2 = 4 > 0$).

## References

* I. Berkes, S. Hörmann, and J. Schauer (2011), *Split invariance principles for stationary
  processes*, The Annals of Probability **39**, no. 6, 2441–2473, doi:10.1214/10-aop603.
* P. Billingsley (1999), *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons,
  New York, ISBN 0-471-19745-9, doi:10.1002/9780470316962.
* J. Davidson (1994), *Stochastic Limit Theory: An Introduction for Econometricians*,
  Oxford University Press, Oxford, doi:10.1093/0198774036.001.0001.
* E. Rio (2017), *Asymptotic Theory of Weakly Dependent Random Processes*, Springer, Berlin,
  doi:10.1007/978-3-662-54323-8.
* Nadezhda Gribkova, Mengqi Wang, Ričardas Zitikis, *Fundamentals of non-parametric statistical
  inference for integrated quantiles*, arXiv:2501.17722 (2025) (source licensed under CC BY
  4.0).

## Tags

m-mixing, central limit theorem, stationary process, Bernstein blocks, Lyapunov condition
-/

public section

open Filter Finset Function MeasureTheory Real Set
open scoped Asymptotics BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Bernstein Big-Block / Small-Block Scales and Triangular-Array Helpers -/

section BernsteinBlocks

private lemma one_le_ofReal_of_gt_two {q : ℝ} (hq : 2 < q) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma two_le_ofReal_of_gt_two {q : ℝ} (hq : 2 < q) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal hq.le

private lemma eLpNorm_inv_sqrt_mul_toReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) (p : ℝ≥0∞) (f : Ω → ℝ) :
    (eLpNorm (fun ω ↦ (√(n : ℝ))⁻¹ * f ω) p μ).toReal =
      (√(n : ℝ))⁻¹ * (eLpNorm f p μ).toReal := by
  change (eLpNorm ((√(n : ℝ))⁻¹ • f) p μ).toReal = _
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma tendstoInMeasure_zero_of_tendsto_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (Y : ℕ → Ω → ℝ) (hLp : ∀ n, MemLp (Y n) 2 μ)
    (htend : Tendsto (fun n ↦ (eLpNorm (Y n) 2 μ).toReal) atTop (𝓝 0)) :
    TendstoInMeasure μ Y atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by simp) ?_
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (eLpNorm (Y n) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
  exact hlim.congr fun n ↦ by rw [sub_zero, ENNReal.ofReal_toReal (hLp n).eLpNorm_ne_top]

private noncomputable def bhsBigLen (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ (7 / 8 : ℝ))

private noncomputable def bhsGapLen (θ : ℝ) (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ θ)

private noncomputable def bhsBlockCount (θ : ℝ) (n : ℕ) : ℕ := n / (bhsBigLen n + bhsGapLen θ n)

private noncomputable def bhsBlockInterval (θ : ℝ) (n j : ℕ) : Finset ℤ :=
  Finset.Icc ((j : ℤ) * ((bhsBigLen n + bhsGapLen θ n : ℕ) : ℤ) + 1)
    ((j : ℤ) * ((bhsBigLen n + bhsGapLen θ n : ℕ) : ℤ) + (bhsBigLen n : ℤ))

private lemma card_bhsBlockInterval (θ : ℝ) (n j : ℕ) :
    (bhsBlockInterval θ n j).card = bhsBigLen n := by
  dsimp only [bhsBlockInterval]; rw [Int.card_Icc,
    show (j : ℤ) * ((bhsBigLen n + bhsGapLen θ n : ℕ) : ℤ) + (bhsBigLen n : ℤ) + 1 -
      ((j : ℤ) * ((bhsBigLen n + bhsGapLen θ n : ℕ) : ℤ) + 1) = (bhsBigLen n : ℤ) by ring,
    Int.toNat_natCast]

private lemma bhsBigLen_div_le {n : ℕ} (hn : 0 < n) :
    (bhsBigLen n : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hn0.le _)) hn0.le).trans_eq ?_
  nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn0]; congr 1; norm_num

private lemma bhsBlockCount_le_div (θ : ℝ) {n : ℕ} (hp1 : 1 ≤ bhsBigLen n) :
    (bhsBlockCount θ n : ℝ) ≤ (n : ℝ) / (bhsBigLen n : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hp1)]
  exact_mod_cast (Nat.mul_le_mul_left (bhsBlockCount θ n)
    (Nat.le_add_right (bhsBigLen n) (bhsGapLen θ n))).trans (Nat.div_mul_le_self n _)

private noncomputable def bhsBigBlockArr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ψ : ℕ → ℤ → Ω → ℝ) (θ : ℝ) (n j : ℕ) (ω : Ω) : ℝ :=
  if 2 ≤ bhsGapLen θ n ∧ j < bhsBlockCount θ n then
    (√(n : ℝ))⁻¹ * ∑ t ∈ bhsBlockInterval θ n j,
      (Ψ (max 1 (bhsGapLen θ n - 1)) t ω - ∫ ω', Ψ (max 1 (bhsGapLen θ n - 1)) t ω' ∂μ)
  else 0

private lemma bhs_scale_eventually_and_rem {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) :
    (∀ᶠ n in atTop, 1 ≤ bhsBigLen n ∧ 2 ≤ bhsGapLen θ n ∧ 1 ≤ bhsBlockCount θ n) ∧
      Tendsto (fun n : ℕ ↦ ((bhsBlockCount θ n : ℝ) * (bhsGapLen θ n : ℝ) +
        (bhsBigLen n : ℝ) + (bhsGapLen θ n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  -- Step 1: establish `(bhsBigLen n + bhsGapLen θ n) / n → 0`.
  have hfloor_atTop : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    Nat.floor_mono.tendsto_atTop_atTop fun b ↦ ⟨b, by rw [Nat.floor_natCast]⟩
  have hpq_div_n : Tendsto (fun n : ℕ ↦ ((bhsBigLen n : ℝ) + (bhsGapLen θ n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 8 : ℝ)) + (n : ℝ) ^ (-(1 - θ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
          tendsto_natCast_atTop_atTop).add
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - θ)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ by positivity) ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; rw [add_div]
    refine add_le_add (bhsBigLen_div_le hn) ((div_le_div_of_nonneg_right
      (Nat.floor_le (Real.rpow_nonneg hn0.le _)) hn0.le).trans_eq ?_)
    nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn0]; congr 1; ring
  -- Step 2: deduce eventual positivity of all three block scales.
  have hev_pos : ∀ᶠ n in atTop, 1 ≤ bhsBigLen n ∧ 2 ≤ bhsGapLen θ n ∧ 1 ≤ bhsBlockCount θ n := by
    filter_upwards [(hfloor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
        tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1,
      (hfloor_atTop.comp ((tendsto_rpow_atTop hθ_pos).comp
        tendsto_natCast_atTop_atTop)).eventually_ge_atTop 2,
      hpq_div_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_gt_atTop 0] with n hp1 hq2 hlt hn
    have hp1' : 1 ≤ bhsBigLen n := hp1; have hq2' : 2 ≤ bhsGapLen θ n := hq2
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)] at hlt
    have hle : ((bhsBigLen n + bhsGapLen θ n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact ⟨hp1', hq2', Nat.div_pos (by exact_mod_cast hle.le) (by omega)⟩
  refine ⟨hev_pos, ?_⟩
  have hq_div_p : Tendsto (fun n : ℕ ↦ (bhsGapLen θ n : ℝ) / (bhsBigLen n : ℝ)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (θ - 7 / 8)) atTop (𝓝 0) := by
      have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < 7 / 8 - θ)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
      rw [mul_zero] at ht; exact ht.congr fun _ ↦ by dsimp only [Function.comp_apply]; rw [neg_sub]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ by positivity)
      ((hev_pos.and ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
        tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 2)).mono fun n ⟨⟨hp1, _, _⟩, hn2⟩ ↦ ?_)
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : n = 0 := by exact_mod_cast (le_antisymm hle (Nat.cast_nonneg n))
      subst h0; simp at hn2; linarith
    have hp_ge : (n : ℝ) ^ (7 / 8 : ℝ) / 2 ≤ (bhsBigLen n : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ (7 / 8 : ℝ))
      have : (1 : ℝ) ≤ (bhsBigLen n : ℝ) := by exact_mod_cast hp1
      dsimp only [bhsBigLen] at *; linarith
    calc (bhsGapLen θ n : ℝ) / (bhsBigLen n : ℝ)
        ≤ (n : ℝ) ^ θ / ((n : ℝ) ^ (7 / 8 : ℝ) / 2) :=
          div_le_div₀ (Real.rpow_nonneg hn0.le _) (Nat.floor_le (Real.rpow_nonneg hn0.le _))
            (by positivity) hp_ge
      _ = 2 * (n : ℝ) ^ (θ - 7 / 8) := by
          rw [div_div_eq_mul_div, mul_comm, Real.rpow_sub hn0, div_eq_mul_inv]; ring
  have hkq_div_n : Tendsto (fun n : ℕ ↦ ((bhsBlockCount θ n : ℝ) * (bhsGapLen θ n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_div_p
      (.of_forall fun _ ↦ by positivity)
      ((hev_pos.and (eventually_gt_atTop 0)).mono fun n ⟨⟨hp1, _, _⟩, hn⟩ ↦ ?_)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hp1)]
    calc (bhsBlockCount θ n : ℝ) * (bhsGapLen θ n : ℝ) * (bhsBigLen n : ℝ)
        ≤ ((n : ℝ) / (bhsBigLen n : ℝ)) * (bhsGapLen θ n : ℝ) * (bhsBigLen n : ℝ) := by
          gcongr; exact bhsBlockCount_le_div θ hp1
      _ = (bhsGapLen θ n : ℝ) * (n : ℝ) := by
          rw [mul_right_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]; ring
  have hsum := hkq_div_n.add hpq_div_n; rw [add_zero] at hsum; exact hsum.congr fun _ ↦ by ring

private lemma bhs_params_asymptotics {A q : ℝ} (hA : 1 < A) (hq : 2 < q) :
    let θ := (1 + A) / (4 * A)
    (∀ᶠ n in atTop, 1 ≤ bhsBigLen n ∧ 2 ≤ bhsGapLen θ n ∧ 1 ≤ bhsBlockCount θ n) ∧
      Tendsto (fun n : ℕ ↦ ((bhsBlockCount θ n : ℝ) * (bhsGapLen θ n : ℝ) +
        (bhsBigLen n : ℝ) + (bhsGapLen θ n : ℝ)) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) *
        ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (bhsBlockCount θ n : ℝ) * ((bhsBigLen n : ℝ) / (n : ℝ)) ^ (q / 2))
        atTop (𝓝 0) := by
  intro θ; have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt_half : θ < 1 / 2 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hθA_gt_half : 1 / 2 < θ * A := by
    dsimp only [θ]
    have : (1 + A) / (4 * A) * A = (1 + A) / 4 := by field_simp [show A ≠ 0 by linarith]
    linarith
  obtain ⟨hev_pos, hkq_rem_div⟩ := bhs_scale_eventually_and_rem hθ_pos hθ_lt_half
  have hsqrt_n_err : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))
      atTop (𝓝 0) := by
    have hgap_rpow_le : ∀ᶠ n in atTop,
        ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A) ≤ (4 : ℝ) ^ A * (n : ℝ) ^ (-(θ * A)) := by
      filter_upwards [hev_pos, (tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop
        |>.eventually_ge_atTop 4] with n ⟨_, hq2, _⟩ hn4
      dsimp only [Function.comp_apply] at hn4
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        by_contra hle; push Not at hle
        have h0 : n = 0 := by exact_mod_cast (le_antisymm hle (Nat.cast_nonneg n))
        subst h0; simp [Real.zero_rpow hθ_pos.ne'] at hn4; linarith
      have hq_ge : (n : ℝ) ^ θ / 4 ≤ ((bhsGapLen θ n - 1 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ θ)
        rw [Nat.cast_sub (by omega : 1 ≤ bhsGapLen θ n), Nat.cast_one]
        dsimp only [bhsGapLen]; linarith
      refine (?_ : ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A) ≤ ((n : ℝ) ^ θ / 4) ^ (-A)).trans_eq ?_
      · rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) A)
          (Real.rpow_le_rpow (by positivity) hq_ge (by linarith))
      · rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv,
          ← Real.rpow_mul hnpos.le, mul_neg, mul_comm]
    have hdom : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ A * (n : ℝ) ^ (-(θ * A - 1 / 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < θ * A - 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul ((4 : ℝ) ^ A)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ by positivity)
      ((hgap_rpow_le.and (eventually_gt_atTop 0)).mono fun n ⟨hgap, hn⟩ ↦ ?_)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc √(n : ℝ) * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A)
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * ((4 : ℝ) ^ A * (n : ℝ) ^ (-(θ * A))) := by
          rw [← Real.sqrt_eq_rpow]; exact mul_le_mul_of_nonneg_left hgap (Real.sqrt_nonneg _)
      _ = (4 : ℝ) ^ A * (n : ℝ) ^ (-(θ * A - 1 / 2)) := by
          rw [mul_left_comm, ← Real.rpow_add hn0]; congr 2; ring
  have hp_div_sqrt_err : Tendsto (fun n : ℕ ↦ (bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) *
      ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_n_err
      (.of_forall fun _ ↦ by positivity)
      ((hev_pos.and (eventually_gt_atTop 0)).mono fun n ⟨⟨hp1, _, _⟩, hn⟩ ↦ ?_)
    have hp_le_n : bhsBigLen n ≤ n := by
      have h78 : (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
      exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans
        (h78.trans_eq (Real.rpow_one _))
    have hp0 : 0 < (bhsBigLen n : ℝ) := Nat.cast_pos.mpr hp1
    rw [show (bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) = √(bhsBigLen n : ℝ) by
      rw [div_eq_iff (Real.sqrt_pos.mpr hp0).ne', Real.mul_self_sqrt hp0.le]]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hp_le_n)) (by positivity)
  have hlyap_scale : Tendsto (fun n : ℕ ↦
      (bhsBlockCount θ n : ℝ) * ((bhsBigLen n : ℝ) / (n : ℝ)) ^ (q / 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (q - 2) / 16)).comp tendsto_natCast_atTop_atTop)
      (.of_forall fun _ ↦ by positivity)
      ((hev_pos.and (eventually_gt_atTop 0)).mono fun n ⟨⟨hp1, _, _⟩, hn⟩ ↦ ?_)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hratio_pos : 0 < (bhsBigLen n : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hp1) hn0
    calc (bhsBlockCount θ n : ℝ) * ((bhsBigLen n : ℝ) / (n : ℝ)) ^ (q / 2)
        ≤ ((bhsBigLen n : ℝ) / (n : ℝ))⁻¹ * ((bhsBigLen n : ℝ) / (n : ℝ)) ^ (q / 2) := by
          rw [inv_div]
          exact mul_le_mul_of_nonneg_right (bhsBlockCount_le_div θ hp1) (by positivity)
      _ = ((bhsBigLen n : ℝ) / (n : ℝ)) ^ (q / 2 - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hratio_pos]; congr 1; ring
      _ ≤ ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ (q / 2 - 1) :=
          Real.rpow_le_rpow hratio_pos.le (bhsBigLen_div_le hn) (by linarith)
      _ = (n : ℝ) ^ (-((q - 2) / 16)) := by rw [← Real.rpow_mul hn0.le]; congr 1; ring
  exact ⟨hev_pos, hkq_rem_div, hsqrt_n_err, hp_div_sqrt_err, hlyap_scale⟩

private lemma bhsBigBlockArr_indep_and_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q θ : ℝ} {Y : ℤ → Ω → ℝ} {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ}
    (hfam_q : IsMMixingFamily q Y μ Ψ ϱ) (hq_gt2 : 2 < q) :
    (∀ n j : ℕ, MemLp (bhsBigBlockArr μ Ψ θ n j) (ENNReal.ofReal q) μ) ∧
      (∀ n : ℕ, ∀ j < bhsBlockCount θ n, ∫ ω, bhsBigBlockArr μ Ψ θ n j ω ∂μ = 0) ∧
      (∀ n : ℕ, iIndepFun ((Finset.range (bhsBlockCount θ n)).restrict
        (bhsBigBlockArr μ Ψ θ n)) μ) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := one_le_ofReal_of_gt_two hq_gt2
  let m_n (n : ℕ) := max 1 (bhsGapLen θ n - 1)
  have hmn_ge1 : ∀ n : ℕ, 1 ≤ m_n n := fun _ ↦ le_max_left 1 _
  have hLp : ∀ n j : ℕ, MemLp (bhsBigBlockArr μ Ψ θ n j) (ENNReal.ofReal q) μ := fun n j ↦ by
    by_cases hc : 2 ≤ bhsGapLen θ n ∧ j < bhsBlockCount θ n
    · rw [show bhsBigBlockArr μ Ψ θ n j = fun ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ bhsBlockInterval θ n j,
          (Ψ (m_n n) t ω - ∫ ω', Ψ (m_n n) t ω' ∂μ) by
        ext ω; exact ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
      exact (memLp_finsetSum (bhsBlockInterval θ n j) fun t _ ↦
        (hfam_q.memLp_approx (hmn_ge1 n) t).sub (memLp_const _)).const_mul _
    · rw [show bhsBigBlockArr μ Ψ θ n j = 0 by
        ext ω; exact ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
      exact memLp_const 0
  have hmean : ∀ n : ℕ, ∀ j < bhsBlockCount θ n,
      ∫ ω, bhsBigBlockArr μ Ψ θ n j ω ∂μ = 0 := fun n j _ ↦ by
    dsimp only [bhsBigBlockArr]; split_ifs
    · rw [integral_const_mul, integral_finsetSum (bhsBlockInterval θ n j)
        (f := fun t ω ↦ Ψ (m_n n) t ω - ∫ ω', Ψ (m_n n) t ω' ∂μ) fun t _ ↦
          ((hfam_q.memLp_approx (hmn_ge1 n) t).sub (memLp_const _)).integrable hq1,
        Finset.sum_eq_zero fun t _ ↦ by
          rw [integral_sub ((hfam_q.memLp_approx (hmn_ge1 n) t).integrable hq1)
            (integrable_const _), integral_const, probReal_univ, one_smul, sub_self], mul_zero]
    · simp
  refine ⟨hLp, hmean, fun n ↦ ?_⟩
  by_cases hq2 : 2 ≤ bhsGapLen θ n
  · have hmn_eq : m_n n = bhsGapLen θ n - 1 := max_eq_right (by omega)
    let I_set (j : Fin (bhsBlockCount θ n)) :=
      Set.Icc ((j.val : ℤ) * ((bhsBigLen n + bhsGapLen θ n : ℕ) : ℤ) + 1)
        ((j.val : ℤ) * ((bhsBigLen n + bhsGapLen θ n : ℕ) : ℤ) + (bhsBigLen n : ℤ))
    have hsep : Pairwise (fun i j : Fin (bhsBlockCount θ n) ↦
        ((max (m_n n) (m_n n) : ℕ) : ℕ∞) < intSetDist (I_set i) (I_set j)) := by
      intro i j hij; rw [coe_lt_intSetDist_iff, max_self, hmn_eq]
      intro a ha b hb; simp only [I_set, Set.mem_Icc] at ha hb
      have hqn_pos : 1 ≤ bhsGapLen θ n := by omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : ((i.val : ℤ) + 1) ≤
          (j.val : ℤ))
          (Nat.cast_nonneg (bhsBigLen n + bhsGapLen θ n))
        have hdiff : ((bhsGapLen θ n - 1 : ℕ) : ℤ) < b - a := by
          push_cast [Nat.cast_sub hqn_pos] at h1 ha hb ⊢; linarith
        rw [← Int.natAbs_neg, neg_sub]; omega
      · have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hgt : ((j.val : ℤ) + 1) ≤
          (i.val : ℤ))
          (Nat.cast_nonneg (bhsBigLen n + bhsGapLen θ n))
        have hdiff : ((bhsGapLen θ n - 1 : ℕ) : ℤ) < a - b := by
          push_cast [Nat.cast_sub hqn_pos] at h1 ha hb ⊢; linarith
        omega
    have hind_fin := ((hfam_q.iIndepFun_sum_blocks_sub_integral I_set (fun _ ↦ m_n n)
      (fun _ ↦ ⟨Set.finite_Icc _ _, Set.ordConnected_Icc⟩) (fun _ ↦ hmn_ge1 n) hsep).comp
      (fun _ x ↦ (√(n : ℝ))⁻¹ * x) fun _ ↦ measurable_const.mul measurable_id).precomp
      (g := fun x : Finset.range (bhsBlockCount θ n) ↦
        (⟨x.val, Finset.mem_range.mp x.property⟩ : Fin (bhsBlockCount θ n)))
      fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)
    refine hind_fin.congr fun x ↦ .of_forall fun ω ↦ ?_
    dsimp only [Finset.restrict, Function.comp_apply, bhsBigBlockArr]
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hq2, Finset.mem_range.mp x.property⟩).elim]
    congr 1; congr 1; ext t; simp [I_set, bhsBlockInterval]
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets _
    have hconst : ∀ x : Finset.range (bhsBlockCount θ n),
        (Finset.range (bhsBlockCount θ n)).restrict (bhsBigBlockArr μ Ψ θ n) x =
          fun _ : Ω ↦ (0 : ℝ) := fun _ ↦ by ext ω; simp [Finset.restrict, bhsBigBlockArr, hq2]
    by_cases hemp : ∃ x ∈ s, (0 : ℝ) ∉ sets x
    · obtain ⟨x₀, hx₀, h0⟩ := hemp
      have hinter : (⋂ i ∈ s, (Finset.range (bhsBlockCount θ n)).restrict
          (bhsBigBlockArr μ Ψ θ n) i ⁻¹' sets i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hall; have h := hall x₀ hx₀; rw [hconst x₀] at h; exact h0 h
      rw [hinter, measure_empty, eq_comm, Finset.prod_eq_zero hx₀
        (by rw [hconst x₀, Set.preimage_const_of_notMem h0, measure_empty])]
    · push Not at hemp
      have hinter : (⋂ i ∈ s, (Finset.range (bhsBlockCount θ n)).restrict
          (bhsBigBlockArr μ Ψ θ n) i ⁻¹' sets i) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        intro i hi; rw [hconst i]; exact hemp i hi
      rw [hinter, measure_univ, eq_comm]; exact Finset.prod_eq_one fun i hi ↦ by
        rw [hconst i, Set.preimage_const_of_mem (hemp i hi), measure_univ]

private lemma bhs_bigBlock_partition_card (θ : ℝ) {n : ℕ} (hq2 : 2 ≤ bhsGapLen θ n) :
    let B_big := (Finset.range (bhsBlockCount θ n)).biUnion (bhsBlockInterval θ n)
    (∀ i ∈ Finset.range (bhsBlockCount θ n), ∀ j ∈ Finset.range (bhsBlockCount θ n), i ≠ j →
      Disjoint (bhsBlockInterval θ n i) (bhsBlockInterval θ n j)) ∧
      B_big ⊆ Finset.Icc (1 : ℤ) (n : ℤ) ∧
      ((Finset.Icc (1 : ℤ) (n : ℤ) \ B_big).card : ℝ) ≤
        (bhsBlockCount θ n : ℝ) * (bhsGapLen θ n : ℝ) +
          (bhsBigLen n : ℝ) + (bhsGapLen θ n : ℝ) := by
  intro B_big
  have hdisj_big : ∀ i ∈ Finset.range (bhsBlockCount θ n),
      ∀ j ∈ Finset.range (bhsBlockCount θ n), i ≠ j →
      Disjoint (bhsBlockInterval θ n i) (bhsBlockInterval θ n j) := fun i _ j _ hij ↦ by
    rw [Finset.disjoint_left]; intro t hti htj
    simp only [bhsBlockInterval, Finset.mem_Icc] at hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : ((i : ℤ) + 1) ≤ (j : ℤ))
        (Nat.cast_nonneg (bhsBigLen n + bhsGapLen θ n))
      push_cast at hti htj this; linarith
    · have := mul_le_mul_of_nonneg_right (by exact_mod_cast hgt : ((j : ℤ) + 1) ≤ (i : ℤ))
        (Nat.cast_nonneg (bhsBigLen n + bhsGapLen θ n))
      push_cast at hti htj this; linarith
  have hB_sub : B_big ⊆ Finset.Icc (1 : ℤ) (n : ℤ) := fun t ht ↦ by
    simp only [B_big, Finset.mem_biUnion, Finset.mem_range, bhsBlockInterval,
      Finset.mem_Icc] at ht ⊢
    obtain ⟨j, hj, _, ht2⟩ := ht
    have hz : (((j + 1) * (bhsBigLen n + bhsGapLen θ n) : ℕ) : ℤ) ≤ (n : ℤ) :=
      Nat.cast_le.mpr ((Nat.mul_le_mul_right _ hj).trans (Nat.div_mul_le_self n _))
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℤ) j,
      Nat.cast_nonneg (α := ℤ) (bhsBigLen n + bhsGapLen θ n)], ?_⟩
    push_cast [Nat.cast_nonneg (α := ℤ) (bhsGapLen θ n)] at hz ht2
    linarith [Nat.cast_nonneg (α := ℤ) (bhsGapLen θ n)]
  refine ⟨hdisj_big, hB_sub, ?_⟩
  have hB_big_card : B_big.card = bhsBlockCount θ n * bhsBigLen n := by
    dsimp only [B_big]; rw [Finset.card_biUnion hdisj_big,
      Finset.sum_congr rfl (g := fun _ ↦ bhsBigLen n) fun j _ ↦ card_bhsBlockInterval θ n j,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.card_sdiff_of_subset hB_sub, Int.card_Icc, hB_big_card,
    show ((n : ℤ) + 1 - 1).toNat = n by omega]
  have hmod := Nat.mod_lt n (by omega : 0 < bhsBigLen n + bhsGapLen θ n)
  have hdiv := Nat.div_add_mod n (bhsBigLen n + bhsGapLen θ n)
  have hrem_le : n - bhsBlockCount θ n * bhsBigLen n ≤
      bhsBlockCount θ n * bhsGapLen θ n + bhsBigLen n + bhsGapLen θ n := by
    dsimp only [bhsBlockCount] at *; rw [Nat.sub_le_iff_le_add]; nlinarith
  exact_mod_cast hrem_le

private lemma bhs_sub_bigBlockSum_eLpNorm_two_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q A : ℝ} {Y : ℤ → Ω → ℝ} {Ψ : ℕ → ℤ → Ω → ℝ}
    {ϱ : ℕ → ℝ} (hY_stat : IsIntStationary Y μ) (hY_mean : ∫ ω, Y 0 ω ∂μ = 0)
    (hfam_q : IsMMixingFamily q Y μ Ψ ϱ) (hq_gt2 : 2 < q) (hA : 1 < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    let θ := (1 + A) / (4 * A)
    Tendsto (fun n : ℕ ↦ (eLpNorm (fun ω ↦
      ((√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω) -
        ∑ j ∈ Finset.range (bhsBlockCount θ n), bhsBigBlockArr μ Ψ θ n j ω) 2 μ).toReal)
      atTop (𝓝 0) := by
  -- Step 1: set up the asymptotic majorant for the remainder and approximation errors.
  intro θ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := one_le_ofReal_of_gt_two hq_gt2
  have h2_le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := two_le_ofReal_of_gt_two hq_gt2
  have hY_ws := hY_stat.isWeaklyStationary ((hfam_q.memLp_process 0).mono_exponent h2_le_q)
  obtain ⟨C₀, _, hC₀⟩ := exists_rate_rpow_bound (fun m hm ↦ hfam_q.rate_nonneg hm) hO
  set Scov := ∑' h : ℤ, |autocovariance Y μ h|
  have hScov_nn : 0 ≤ Scov := tsum_nonneg fun _ ↦ abs_nonneg _
  have hY_L2_sum := hY_stat.integral_sum_sq_le_of_isMMixingWith hY_mean ⟨Ψ, hfam_q⟩ hq_gt2.le hA hO
  obtain ⟨hev_pos, hkq_rem_div, hsqrt_n_err, _, _⟩ := bhs_params_asymptotics hA hq_gt2
  have hdom : Tendsto (fun n : ℕ ↦
      √(Scov * (((bhsBlockCount θ n : ℝ) * (bhsGapLen θ n : ℝ) +
        (bhsBigLen n : ℝ) + (bhsGapLen θ n : ℝ)) / (n : ℝ))) +
      2 * C₀ * (√(n : ℝ) * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ √(Scov * (((bhsBlockCount θ n : ℝ) * (bhsGapLen θ n : ℝ) +
        (bhsBigLen n : ℝ) + (bhsGapLen θ n : ℝ)) / (n : ℝ)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (Scov * 0)).comp (hkq_rem_div.const_mul Scov)
    simpa only [mul_zero, add_zero] using h1.add (hsqrt_n_err.const_mul (2 * C₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    ((hev_pos.and (eventually_gt_atTop 0)).mono fun n ⟨⟨_, hq2_raw, _⟩, hn⟩ ↦ ?_)
  -- Step 2: decompose `S_n - U_n` into the small-block remainder and big-block approximation error.
  have hq2 : 2 ≤ bhsGapLen θ n := hq2_raw; have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let m_n := max 1 (bhsGapLen θ n - 1); have hmn_ge1 : 1 ≤ m_n := le_max_left 1 _
  have hmn_eq : m_n = bhsGapLen θ n - 1 := max_eq_right (by omega)
  let B_big := (Finset.range (bhsBlockCount θ n)).biUnion (bhsBlockInterval θ n)
  let B_rem := Finset.Icc (1 : ℤ) (n : ℤ) \ B_big
  obtain ⟨hdisj_big, hB_sub, hB_rem_card⟩ := bhs_bigBlock_partition_card θ hq2
  let RemTerm (ω : Ω) := (√(n : ℝ))⁻¹ * ∑ t ∈ B_rem, Y t ω
  let ErrTerm (ω : Ω) := (√(n : ℝ))⁻¹ * ∑ t ∈ B_big, (Y t ω - (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ))
  have hSU_split : (fun ω ↦ ((√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω) -
      ∑ j ∈ Finset.range (bhsBlockCount θ n), bhsBigBlockArr μ Ψ θ n j ω) =
      fun ω ↦ RemTerm ω + ErrTerm ω := by
    ext ω; have hdisj_BR : Disjoint B_big B_rem :=
      Finset.disjoint_left.mpr fun _ hx hxR ↦ (Finset.mem_sdiff.mp hxR).2 hx
    have hS_split : ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω =
        ∑ t ∈ B_big, Y t ω + ∑ t ∈ B_rem, Y t ω := by
      rw [← Finset.sum_union hdisj_BR, Finset.union_sdiff_of_subset hB_sub]
    have hU_eq_big : ∑ j ∈ Finset.range (bhsBlockCount θ n), bhsBigBlockArr μ Ψ θ n j ω =
        (√(n : ℝ))⁻¹ * ∑ t ∈ B_big, (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ) := by
      dsimp only [B_big]; rw [Finset.sum_biUnion hdisj_big, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        dsimp only [bhsBigBlockArr]
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hq2, Finset.mem_range.mp hj⟩).elim]
    dsimp only [RemTerm, ErrTerm]; rw [hS_split, hU_eq_big]
    simp only [Finset.sum_sub_distrib]; ring
  have hRem_Lp2 : MemLp RemTerm 2 μ := (memLp_finsetSum B_rem fun t _ ↦ hY_ws.memLp t).const_mul _
  have hErr_Lp : MemLp ErrTerm (ENNReal.ofReal q) μ :=
    (memLp_finsetSum B_big fun t _ ↦ (hfam_q.memLp_process t).sub
      ((hfam_q.memLp_approx hmn_ge1 t).sub (memLp_const _))).const_mul _
  -- Step 3: bound both pieces in `L^2(μ)` and combine via Minkowski's inequality.
  have hRem_bound : (eLpNorm RemTerm 2 μ).toReal ≤
      √(Scov * (((bhsBlockCount θ n : ℝ) * (bhsGapLen θ n : ℝ) +
        (bhsBigLen n : ℝ) + (bhsGapLen θ n : ℝ)) / (n : ℝ))) := by
    rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hRem_Lp2,
      show ∫ ω, RemTerm ω ^ 2 ∂μ = (∫ ω, (∑ t ∈ B_rem, Y t ω) ^ 2 ∂μ) / (n : ℝ) by
        rw [show (fun ω ↦ RemTerm ω ^ 2) = fun ω ↦ (∑ t ∈ B_rem, Y t ω) ^ 2 / (n : ℝ) by
          ext ω; dsimp only [RemTerm]
          rw [mul_pow, inv_pow, Real.sq_sqrt hn0.le, inv_mul_eq_div], integral_div]]
    refine Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right (hY_L2_sum B_rem) hn0.le).trans ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB_rem_card hn0.le) hScov_nn
  have hErr_bound : (eLpNorm ErrTerm 2 μ).toReal ≤
      2 * C₀ * (√(n : ℝ) * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A)) := by
    have hle_q :=
      ENNReal.toReal_mono hErr_Lp.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h2_le_q)
    have hsmul : (eLpNorm ErrTerm (ENNReal.ofReal q) μ).toReal = (√(n : ℝ))⁻¹ *
        (eLpNorm (fun ω ↦ ∑ t ∈ B_big, (Y t ω - (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ)))
          (ENNReal.ofReal q) μ).toReal :=
      eLpNorm_inv_sqrt_mul_toReal n (ENNReal.ofReal q) _
    have hcard_le_n : (B_big.card : ℝ) ≤ (n : ℝ) := by
      have hc := Finset.card_le_card hB_sub
      rw [Int.card_Icc, show ((n : ℤ) + 1 - 1).toNat = n by omega] at hc; exact_mod_cast hc
    have hsum_le : (eLpNorm (fun ω ↦ ∑ t ∈ B_big, (Y t ω -
          (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ))) (ENNReal.ofReal q) μ).toReal ≤
        (n : ℝ) * (2 * ϱ m_n) := by
      refine ((eLpNorm_toReal_finsetSum_le hq1 B_big
        (F := fun t ω ↦ Y t ω - (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ)) fun t _ ↦
          (hfam_q.memLp_process t).sub
            ((hfam_q.memLp_approx hmn_ge1 t).sub (memLp_const _))).trans
        (Finset.sum_le_sum fun t _ ↦ hfam_q.eLpNorm_toReal_sub_centered_approx_le hmn_ge1 t
          ((hY_stat.integral_eq t).trans hY_mean))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_le_n
        (mul_nonneg zero_le_two (hfam_q.rate_nonneg hmn_ge1))
    have hϱ_le : ϱ m_n ≤ C₀ * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A) := by
      rw [hmn_eq]; exact hC₀ (bhsGapLen θ n - 1) (by omega)
    have hn_div_sqrt : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
      nth_rw 2 [← Real.mul_self_sqrt hn0.le]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn0).ne', one_mul]
    calc (eLpNorm ErrTerm 2 μ).toReal
        ≤ (√(n : ℝ))⁻¹ * ((n : ℝ) * (2 * ϱ m_n)) := by
          rw [hsmul] at hle_q
          exact hle_q.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = 2 * (√(n : ℝ) * ϱ m_n) := by rw [← mul_assoc, hn_div_sqrt]; ring
      _ ≤ 2 * (√(n : ℝ) * (C₀ * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hϱ_le (Real.sqrt_nonneg _)) zero_le_two
      _ = 2 * C₀ * (√(n : ℝ) * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A)) := by ring
  rw [hSU_split]
  exact (eLpNorm_toReal_add_le one_le_two hRem_Lp2 (hErr_Lp.mono_exponent h2_le_q)).trans
    (add_le_add hRem_bound hErr_bound)

private lemma bhs_bigBlockArr_lyapunov_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p A : ℝ} {Y : ℤ → Ω → ℝ} {Ψ : ℕ → ℤ → Ω → ℝ}
    {ϱ : ℕ → ℝ} (hY_stat : IsIntStationary Y μ) (hY_mean : ∫ ω, Y 0 ω ∂μ = 0)
    (hfam : IsMMixingFamily p Y μ Ψ ϱ) (hp : 2 < p) (hA : 1 < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    let q := min p 3; let θ := (1 + A) / (4 * A)
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (bhsBlockCount θ n),
      ∫ ω, |bhsBigBlockArr μ Ψ θ n j ω| ^ q ∂μ) atTop (𝓝 0) := by
  -- Step 1: set up the uniform `O(√M)` block bound and Lyapunov scaling envelope.
  intro q θ; have hq_gt2 : 2 < q := lt_min hp (by norm_num); have hq_pos : 0 < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := one_le_ofReal_of_gt_two hq_gt2
  have hfam_q : IsMMixingFamily q Y μ Ψ ϱ := hfam.mono_exponent (by linarith) (min_le_left p 3)
  obtain ⟨hU_arr_Lp, _, _⟩ := bhsBigBlockArr_indep_and_moments (θ := θ) hfam_q hq_gt2
  obtain ⟨C_sharp, _, hCsharp⟩ :=
    hY_stat.exists_eLpNorm_sum_Icc_le_mul_sqrt_of_isMMixingWith hY_mean ⟨Ψ, hfam⟩ hp hA hO
  obtain ⟨C₀, _, hC₀⟩ := exists_rate_rpow_bound (fun m hm ↦ hfam_q.rate_nonneg hm) hO
  obtain ⟨hev_pos, _, _, hp_div_sqrt_err, hlyap_scale⟩ := bhs_params_asymptotics hA hq_gt2
  have hcoeff_lim : Tendsto (fun n : ℕ ↦
      (C_sharp + 2 * C₀ * ((bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) *
        ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))) ^ q *
      ((bhsBlockCount θ n : ℝ) * ((bhsBigLen n : ℝ) / (n : ℝ)) ^ (q / 2))) atTop (𝓝 0) := by
    have hc : Tendsto (fun n : ℕ ↦ C_sharp + 2 * C₀ * ((bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) *
        ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))) atTop (𝓝 C_sharp) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (hp_div_sqrt_err.const_mul (2 * C₀))
    simpa only [Function.comp_def, mul_zero] using
      ((Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto.comp hc).mul hlyap_scale
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcoeff_lim
    (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
    ((hev_pos.and (eventually_gt_atTop 0)).mono fun n ⟨⟨hp1, hq2_raw, _⟩, _⟩ ↦ ?_)
  -- Step 2: bound each big block `U_{n, j}` in `L^q(μ)` and sum over the row.
  have hq2 : 2 ≤ bhsGapLen θ n := hq2_raw; have hp0 : (0 : ℝ) < (bhsBigLen n : ℝ) := by positivity
  let m_n := max 1 (bhsGapLen θ n - 1); have hmn_ge1 : 1 ≤ m_n := le_max_left 1 _
  have hmn_eq : m_n = bhsGapLen θ n - 1 := max_eq_right (by omega)
  have hblock_q : ∀ j ∈ Finset.range (bhsBlockCount θ n),
      ∫ ω, |bhsBigBlockArr μ Ψ θ n j ω| ^ q ∂μ ≤
        (C_sharp + 2 * C₀ * ((bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) *
          ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))) ^ q *
        ((bhsBigLen n : ℝ) / (n : ℝ)) ^ (q / 2) := fun j hj ↦ by
    rw [integral_rpow_eq_eLpNorm_toReal_rpow hq_pos (hU_arr_Lp n j)]
    have hnorm_U : (eLpNorm (bhsBigBlockArr μ Ψ θ n j) (ENNReal.ofReal q) μ).toReal =
        (√(n : ℝ))⁻¹ * (eLpNorm (fun ω ↦ ∑ t ∈ bhsBlockInterval θ n j,
          (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ)) (ENNReal.ofReal q) μ).toReal := by
      rw [show bhsBigBlockArr μ Ψ θ n j = fun ω ↦ (√(n : ℝ))⁻¹ *
          ∑ t ∈ bhsBlockInterval θ n j, (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ) by
        ext ω; dsimp only [bhsBigBlockArr]
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hq2, Finset.mem_range.mp hj⟩).elim]]
      exact eLpNorm_inv_sqrt_mul_toReal n (ENNReal.ofReal q) _
    have hY_block : (eLpNorm (fun ω ↦ ∑ t ∈ bhsBlockInterval θ n j, Y t ω)
        (ENNReal.ofReal q) μ).toReal ≤ C_sharp * √(bhsBigLen n : ℝ) := by
      dsimp only [bhsBlockInterval]
      rw [congrArg ENNReal.toReal (hY_stat.eLpNorm_sum_Icc_add_eq (ENNReal.ofReal q)
        ((j : ℤ) * ((bhsBigLen n + bhsGapLen θ n : ℕ) : ℤ)) (bhsBigLen n))]
      exact hCsharp (bhsBigLen n) hp1
    have hErr_block : (eLpNorm (fun ω ↦ ∑ t ∈ bhsBlockInterval θ n j,
          (Y t ω - (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ))) (ENNReal.ofReal q) μ).toReal ≤
        2 * C₀ * ((bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) *
          ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A)) * √(bhsBigLen n : ℝ) := by
      have h2 := ((eLpNorm_toReal_finsetSum_le hq1 (bhsBlockInterval θ n j)
        (F := fun t ω ↦ Y t ω - (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ)) fun t _ ↦
          (hfam_q.memLp_process t).sub
            ((hfam_q.memLp_approx hmn_ge1 t).sub (memLp_const _))).trans
        (Finset.sum_le_sum fun t _ ↦ hfam_q.eLpNorm_toReal_sub_centered_approx_le hmn_ge1 t
          ((hY_stat.integral_eq t).trans hY_mean))).trans_eq
        (by rw [Finset.sum_const, card_bhsBlockInterval, nsmul_eq_mul])
      have hϱ_le : ϱ m_n ≤ C₀ * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A) := by
        rw [hmn_eq]; exact hC₀ (bhsGapLen θ n - 1) (by omega)
      have hdiv_mul := div_mul_cancel₀ (bhsBigLen n : ℝ) (Real.sqrt_pos.mpr hp0).ne'
      calc _ ≤ (bhsBigLen n : ℝ) * (2 * (C₀ * ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))) :=
            h2.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hϱ_le zero_le_two) (Nat.cast_nonneg _))
        _ = _ := by nth_rw 1 [← hdiv_mul]; ring
    have htot_block : (eLpNorm (bhsBigBlockArr μ Ψ θ n j) (ENNReal.ofReal q) μ).toReal ≤
        (C_sharp + 2 * C₀ * ((bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) *
          ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))) * √((bhsBigLen n : ℝ) / (n : ℝ)) := by
      rw [hnorm_U, show (fun ω ↦ ∑ t ∈ bhsBlockInterval θ n j,
          (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ)) =
          fun ω ↦ (∑ t ∈ bhsBlockInterval θ n j, Y t ω) -
            ∑ t ∈ bhsBlockInterval θ n j, (Y t ω - (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ)) by
          ext ω; simp [Finset.sum_sub_distrib]]
      have hsub_le := eLpNorm_toReal_sub_le hq1
        (f := fun ω ↦ ∑ t ∈ bhsBlockInterval θ n j, Y t ω)
        (g := fun ω ↦ ∑ t ∈ bhsBlockInterval θ n j, (Y t ω - (Ψ m_n t ω - ∫ ω', Ψ m_n t ω' ∂μ)))
        (memLp_finsetSum (bhsBlockInterval θ n j) fun t _ ↦ hfam_q.memLp_process t)
        (memLp_finsetSum (bhsBlockInterval θ n j) fun t _ ↦ (hfam_q.memLp_process t).sub
          ((hfam_q.memLp_approx hmn_ge1 t).sub (memLp_const _)))
      calc _ ≤ (√(n : ℝ))⁻¹ * ((C_sharp + 2 * C₀ * ((bhsBigLen n : ℝ) / √(bhsBigLen n : ℝ) *
              ((bhsGapLen θ n - 1 : ℕ) : ℝ) ^ (-A))) * √(bhsBigLen n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by rw [← (by rw [Real.sqrt_div hp0.le, div_eq_inv_mul] :
              (√(n : ℝ))⁻¹ * √(bhsBigLen n : ℝ) = √((bhsBigLen n : ℝ) / (n : ℝ)))]; ring
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg htot_block hq_pos.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow ((bhsBigLen n : ℝ) / (n : ℝ)),
      ← Real.rpow_mul (by positivity), mul_comm (1 / 2 : ℝ) q, ← div_eq_mul_one_div]
  exact (Finset.sum_le_sum hblock_q).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

private lemma sqrt_mul_avg_Icc_sub_eq (g : ℤ → ℝ) (μ₀ : ℝ) (n : ℕ) :
    √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), g t) - μ₀) =
      (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), (g t - μ₀) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Int.card_Icc,
      show ((n : ℤ) + 1 - 1).toNat = n by omega, nsmul_eq_mul]
    calc √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), g t - μ₀)
        = √(n : ℝ) * (n : ℝ)⁻¹ * (∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), g t - (n : ℝ) * μ₀) := by
          field_simp [hn_pos.ne']
      _ = _ := by
          congr 1; nth_rw 2 [← Real.mul_self_sqrt hn_pos.le]
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]

end BernsteinBlocks

/-! ### 2. Berkes–Hörmann–Schauer Stationary $M_p$-Mixing Central Limit Theorem -/

section StationaryMMixingCLT

/-- **Berkes–Hörmann–Schauer Stationary $M_p$-Mixing Central Limit Theorem**:
let $X : \mathbb{Z} \to \Omega \to \mathbb{R}$ be two-sided strictly stationary on a probability
space $(\Omega, \mu)$ and $M_p$-mixing for some $p > 2$ with rate $\varrho_m = O(m^{-A})$
($A > 1$). Then $\sum_{h \in \mathbb{Z}} |\gamma_X(h)| < \infty$,
$\nu^2 := \mathrm{longRunVariance}\; X\; \mu \ge 0$, and for any $Z : \Omega' \to \mathbb{R}$ with
law $\mathcal{N}(0, \nu^2)$,
$\sqrt{n} \bigl(\frac{1}{n} \sum_{t = 1}^{n} X_t - \mathbb{E}[X_0]\bigr) \Rightarrow Z$. -/
theorem IsIntStationary.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℤ → Ω → ℝ} {Z : Ω' → ℝ} {p A : ℝ} {ϱ : ℕ → ℝ}
    (hX : IsIntStationary X μ) (hmix : IsMMixingWith p X μ ϱ) (hp : 2 < p) (hA : 1 < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A))
    (hZ : HasLaw Z (gaussianReal 0 (longRunVariance X μ).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), X t ω) -
        ∫ ω', X 0 ω' ∂μ))
      atTop Z (fun _ ↦ μ) μ' := by
  -- Step 1: center `X` to `Y`, verify second-moment convergence, and split on `ν² = 0` vs `ν² > 0`.
  let μ₀ := ∫ ω', X 0 ω' ∂μ; let Y : ℤ → Ω → ℝ := fun t ω ↦ X t ω - μ₀
  obtain ⟨Ψ_raw, hfam_raw⟩ := hmix; let Ψ : ℕ → ℤ → Ω → ℝ := fun m t ω ↦ Ψ_raw m t ω - μ₀
  have hfam : IsMMixingFamily p Y μ Ψ ϱ := hfam_raw.sub_const μ₀
  have hY_stat : IsIntStationary Y μ := hX.comp_measurable (measurable_sub_const μ₀)
  have hX0_2 : MemLp (X 0) 2 μ := by
    have := (hfam_raw.memLp_process 0).mono_exponent (ENNReal.ofReal_le_ofReal hp.le)
    rwa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at this
  have hX_ws := hX.isWeaklyStationary hX0_2; have hY_ws : IsWeaklyStationary Y μ := hX_ws.sub_mean
  have hY_mean : ∫ ω, Y 0 ω ∂μ = 0 := hX_ws.integral_sub_mean 0
  have hsum_abs_X := hX.summable_abs_autocovariance_of_isMMixingWith ⟨Ψ_raw, hfam_raw⟩ hp.le hA hO
  have hsum_abs_Y : Summable (fun h : ℤ ↦ |autocovariance Y μ h|) :=
    hsum_abs_X.congr fun h ↦ by rw [hX_ws.autocovariance_sub_mean]
  have hν_nn : 0 ≤ longRunVariance X μ := hX_ws.longRunVariance_nonneg hsum_abs_X
  let Sseq : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω
  rw [show (fun (n : ℕ) ω ↦ √(n : ℝ) * (((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), X t ω) - μ₀)) = Sseq by
    ext n ω; exact sqrt_mul_avg_Icc_sub_eq (fun t ↦ X t ω) μ₀ n]
  have hS_Lp2 : ∀ n : ℕ, MemLp (Sseq n) 2 μ := fun n ↦
    (memLp_finsetSum _ fun t _ ↦ hY_ws.memLp t).const_mul (√(n : ℝ))⁻¹
  have hS_var_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ ω, Sseq n ω ^ 2 ∂μ) atTop (𝓝 (longRunVariance X μ)) := by
    have hcesaro : Tendsto (fun n : ℕ ↦ Var[∑ k ∈ Finset.range n, Y (k : ℤ); μ] / (n : ℝ))
        atTop (𝓝 (longRunVariance X μ)) := by
      have hc := hY_ws.tendsto_variance_sum_range_div hsum_abs_Y
      rwa [hX_ws.longRunVariance_sub_mean] at hc
    refine hcesaro.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    dsimp only; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsum_mean0 : ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω) ∂μ = 0 := by
      rw [integral_finsetSum _ fun t _ ↦ (hY_ws.memLp t).integrable one_le_two]
      exact Finset.sum_eq_zero fun t _ ↦ (hY_stat.integral_eq t).trans hY_mean
    have hvar_eq : Var[∑ k ∈ Finset.range n, Y (k : ℤ); μ] =
        ∫ ω, (∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω) ^ 2 ∂μ := by
      rw [show (∑ k ∈ Finset.range n, Y (k : ℤ)) = fun ω ↦ ∑ k ∈ Finset.range n, Y (k : ℤ) ω by
          ext ω; simp, ← (hY_stat.identDistrib_sum_Icc_range n).variance_eq,
        variance_eq_integral (memLp_finsetSum _ fun t _ ↦ hY_ws.memLp t).aemeasurable,
        hsum_mean0]; simp
    rw [show (fun ω ↦ Sseq n ω ^ 2) =
        fun ω ↦ (∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), Y t ω) ^ 2 / (n : ℝ) by
      ext ω; dsimp only [Sseq]
      rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, inv_mul_eq_div], integral_div, hvar_eq]
  rcases eq_or_lt_of_le hν_nn with hν0 | _hν_pos
  · -- Step 2a (degenerate `ν² = 0`): `L²` norm converges to `0`, giving `δ₀` convergence.
    have hS_norm_tendsto : Tendsto (fun n : ℕ ↦ (eLpNorm (Sseq n) 2 μ).toReal) atTop (𝓝 0) :=
      ((by simpa [Function.comp_def, ← hν0] using
        (Real.continuous_sqrt.tendsto _).comp hS_var_tendsto :
        Tendsto (fun n ↦ √(∫ ω, Sseq n ω ^ 2 ∂μ)) atTop (𝓝 0))).congr
        fun n ↦ (eLpNorm_two_toReal_eq_sqrt_integral_sq (hS_Lp2 n)).symm
    have h0_dist := (tendstoInMeasure_zero_of_tendsto_eLpNorm_two Sseq hS_Lp2
      hS_norm_tendsto).tendstoInDistribution fun n ↦ (hS_Lp2 n).aemeasurable
    have hZ_zero : μ'.map Z = μ.map (0 : Ω → ℝ) := by
      rw [hZ.map_eq, ← hν0, Real.toNNReal_zero, gaussianReal_zero_var]
      change Measure.dirac (0 : ℝ) = μ.map (fun _ : Ω ↦ (0 : ℝ))
      rw [Measure.map_const, measure_univ, one_smul]
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hS_Lp2 n).aemeasurable) hZ.aemeasurable]; intro f
    have h0_int := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hS_Lp2 n).aemeasurable) aemeasurable_const).mp h0_dist f
    rwa [← integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable, hZ_zero,
      integral_map (φ := (0 : Ω → ℝ)) aemeasurable_const f.continuous.aestronglyMeasurable]
  · -- Step 2b (nondegenerate `ν² > 0`): verify Lyapunov CLT for `Useq` and conclude by Slutsky.
    set q := min p 3
    have hq_gt2 : 2 < q := lt_min hp (by norm_num); have hq_pos : 0 < q := by linarith
    have h2_le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := two_le_ofReal_of_gt_two hq_gt2
    have hfam_q : IsMMixingFamily q Y μ Ψ ϱ := hfam.mono_exponent (by linarith) (min_le_left p 3)
    let θ := (1 + A) / (4 * A); let U_arr := bhsBigBlockArr μ Ψ θ; let k_n := bhsBlockCount θ
    let Useq (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (k_n n), U_arr n j ω
    obtain ⟨hU_arr_Lp, hU_arr_mean, hU_arr_indep⟩ :=
      bhsBigBlockArr_indep_and_moments (θ := θ) hfam_q hq_gt2
    have hU_arr_Lp2 : ∀ n j : ℕ, MemLp (U_arr n j) 2 μ := fun n j ↦
      (hU_arr_Lp n j).mono_exponent h2_le_q
    have hSU_Lp2 : ∀ n : ℕ, MemLp (fun ω ↦ Sseq n ω - Useq n ω) 2 μ := fun n ↦
      (hS_Lp2 n).sub (memLp_finsetSum _ fun j _ ↦ hU_arr_Lp2 n j)
    have hSU_norm_tendsto :=
      bhs_sub_bigBlockSum_eLpNorm_two_tendsto hY_stat hY_mean hfam_q hq_gt2 hA hO
    have hU_var_tendsto : Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range (k_n n), ∫ ω, U_arr n j ω ^ 2 ∂μ) atTop
        (𝓝 ((longRunVariance X μ).toNNReal : ℝ)) := by
      rw [Real.coe_toNNReal _ hν_nn]
      have hUseq_Lp2 : ∀ n : ℕ, MemLp (Useq n) 2 μ := fun n ↦
        memLp_finsetSum _ fun j _ ↦ hU_arr_Lp2 n j
      have hvar_U_lim : Tendsto (fun n : ℕ ↦ Var[Useq n; μ]) atTop (𝓝 (longRunVariance X μ)) := by
        have hU_mean0 : ∀ n : ℕ, ∫ ω, Useq n ω ∂μ = 0 := fun n ↦ by
          dsimp only [Useq]
          rw [integral_finsetSum _ fun j _ ↦ (hU_arr_Lp2 n j).integrable one_le_two]
          exact Finset.sum_eq_zero fun j hj ↦ hU_arr_mean n j (Finset.mem_range.mp hj)
        have hU_var_sq : ∀ n : ℕ, Var[Useq n; μ] = (eLpNorm (Useq n) 2 μ).toReal ^ 2 := fun n ↦ by
          rw [variance_eq_integral (hUseq_Lp2 n).aemeasurable, hU_mean0 n]; simp only [sub_zero]
          exact integral_sq_eq_eLpNorm_two_toReal_sq (hUseq_Lp2 n)
        have hS_norm_lim : Tendsto (fun n : ℕ ↦ (eLpNorm (Sseq n) 2 μ).toReal) atTop
            (𝓝 √(longRunVariance X μ)) :=
          ((Real.continuous_sqrt.tendsto _).comp hS_var_tendsto).congr
            fun n ↦ (eLpNorm_two_toReal_eq_sqrt_integral_sq (hS_Lp2 n)).symm
        have hdiff_zero : Tendsto (fun n : ℕ ↦
            (eLpNorm (Useq n) 2 μ).toReal - (eLpNorm (Sseq n) 2 μ).toReal) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa using hSU_norm_tendsto.neg) hSU_norm_tendsto
            (fun n ↦ by
              have hle := eLpNorm_toReal_add_le one_le_two (hUseq_Lp2 n) (hSU_Lp2 n)
              rw [show (fun ω ↦ Useq n ω + (Sseq n ω - Useq n ω)) = Sseq n by ext ω; ring] at hle
              linarith)
            (fun n ↦ by
              have hle := eLpNorm_toReal_sub_le one_le_two (hS_Lp2 n) (hSU_Lp2 n)
              rw [show (fun ω ↦ Sseq n ω - (Sseq n ω - Useq n ω)) = Useq n by ext ω; ring] at hle
              linarith)
        simp_rw [hU_var_sq]
        simpa only [Real.sq_sqrt hν_nn] using
          (by simpa using hdiff_zero.add hS_norm_lim :
            Tendsto (fun n : ℕ ↦ (eLpNorm (Useq n) 2 μ).toReal) atTop
              (𝓝 √(longRunVariance X μ))).pow 2
      refine hvar_U_lim.congr fun n ↦ ?_
      rw [show Useq n = ∑ j ∈ Finset.range (k_n n), U_arr n j by ext ω; simp [Useq],
        IndepFun.variance_sum (fun j _ ↦ hU_arr_Lp2 n j) fun i hi j hj hij ↦
          (hU_arr_indep n).indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
            (fun h ↦ hij (congrArg Subtype.val h))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [variance_eq_integral (hU_arr_Lp2 n j).aemeasurable,
        hU_arr_mean n j (Finset.mem_range.mp hj)]; simp
    let δ := q - 2; have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have h2_add_δ : 2 + δ = q := by dsimp only [δ]; ring
    have hU_lyap : Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range (k_n n), ∫ ω, |U_arr n j ω| ^ (2 + δ) ∂μ) atTop (𝓝 0) := by
      rw [h2_add_δ]; exact bhs_bigBlockArr_lyapunov_tendsto hY_stat hY_mean hfam hp hA hO
    have hU_clt := tendstoInDistribution_sum_of_lyapunov hδ_pos
      (fun n j _ ↦ (hU_arr_Lp n j).aestronglyMeasurable)
      (fun n j _ ↦ by
        rw [h2_add_δ]
        have h := (hU_arr_Lp n j).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne'
          ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hq_pos.le] at h; simpa only [Real.norm_eq_abs] using h)
      hU_lyap hU_arr_indep hU_arr_mean hU_var_tendsto hZ
    exact tendstoInDistribution_of_tendstoInMeasure_sub Sseq Z hU_clt
      (tendstoInMeasure_zero_of_tendsto_eLpNorm_two (Sseq - Useq) hSU_Lp2 hSU_norm_tendsto)
      fun n ↦ (hS_Lp2 n).aemeasurable

/-- `Finset.range n` counterpart of
`ProbabilityTheory.IsIntStationary.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith`:
$(1 / \sqrt{n}) \sum_{k = 0}^{n - 1} (X_{k + 1} - \mathbb{E}[X_0]) \Rightarrow
\mathcal{N}(0, \nu^2)$. -/
theorem IsIntStationary.tendstoInDistribution_inv_sqrt_mul_sum_range_sub
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℤ → Ω → ℝ} {Z : Ω' → ℝ} {p A : ℝ} {ϱ : ℕ → ℝ}
    (hX : IsIntStationary X μ) (hmix : IsMMixingWith p X μ ϱ) (hp : 2 < p) (hA : 1 < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A))
    (hZ : HasLaw Z (gaussianReal 0 (longRunVariance X μ).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (X ((k : ℤ) + 1) ω - ∫ ω', X 0 ω' ∂μ))
      atTop Z (fun _ ↦ μ) μ' := by
  have hclt := hX.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith hmix hp hA hO hZ
  refine (show (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ *
        ∑ k ∈ Finset.range n, (X ((k : ℤ) + 1) ω - ∫ ω', X 0 ω' ∂μ)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), X t ω) -
        ∫ ω', X 0 ω' ∂μ) from ?_) ▸ hclt
  ext n ω; rw [sqrt_mul_avg_Icc_sub_eq]; congr 1
  exact Finset.sum_bij (fun k _ ↦ (k : ℤ) + 1)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega) (fun t ht ↦ ⟨(t - 1).toNat,
      by simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega,
      by simp only [Finset.mem_Icc] at ht; omega⟩) (fun _ _ ↦ rfl)

/-- Convenience corollary of
`ProbabilityTheory.IsIntStationary.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith`:
for any $p > 2$ and $\eta \in \mathbb{R}$, the condition
$\max\bigl(1, \frac{p - 2}{2 \eta}\bigl(1 - \frac{1 + \eta}{p}\bigr)\bigr) < A$ implies $1 < A$
(using Lean's convention $x / 0 = 0$ at $\eta = 0$), so asymptotic normality
$\sqrt{n}\bigl(\frac{1}{n} \sum_{t = 1}^{n} X_t - \mathbb{E}[X_0]\bigr) \Rightarrow
\mathcal{N}(0, \nu^2)$ holds under $\varrho_m = O(m^{-A})$. Prefer calling
`tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith` directly when $1 < A$ is available. -/
theorem IsIntStationary.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith_eta
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℤ → Ω → ℝ} {Z : Ω' → ℝ} {p η A : ℝ} {ϱ : ℕ → ℝ}
    (hX : IsIntStationary X μ) (hmix : IsMMixingWith p X μ ϱ) (hp : 2 < p)
    (hA : max 1 ((p - 2) / (2 * η) * (1 - (1 + η) / p)) < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A))
    (hZ : HasLaw Z (gaussianReal 0 (longRunVariance X μ).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), X t ω) -
        ∫ ω', X 0 ω' ∂μ))
      atTop Z (fun _ ↦ μ) μ' :=
  hX.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith hmix hp
    ((le_max_left 1 _).trans_lt hA) hO hZ

end StationaryMMixingCLT

/-! ### 3. Concrete Causal AR(1) Example -/

section Examples

/-- Concrete causal AR(1) example for the Berkes–Hörmann–Schauer stationary $M_p$-mixing CLT:
a causal AR(1) process $X_t = \sum_{k=0}^\infty (1/2)^k \varepsilon_{t - k}$ driven by i.i.d.
Rademacher innovations on $\mathbb{Z} \to \mathrm{Bool}$ is strictly stationary, $M_3$-mixing with
rate $\varrho_m = O(m^{-2})$, has strictly positive long-run variance $\nu^2 = 4 > 0$, and
satisfies $\sqrt{n}\bigl(\frac{1}{n} \sum_{t = 1}^{n} X_t - \mathbb{E}[X_0]\bigr) \Rightarrow
\mathcal{N}(0, \nu^2)$. -/
theorem exists_nontrivial_mMixing_clt_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ) (ϱ : ℕ → ℝ),
      IsIntStationary X μ ∧ IsMMixingWith 3 X μ ϱ ∧
      (ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-2 : ℝ)) ∧ 0 < longRunVariance X μ ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), X t ω) -
          ∫ ω', X 0 ω' ∂μ))
        atTop id (fun _ ↦ μ) (gaussianReal 0 (longRunVariance X μ).toNNReal) := by
  obtain ⟨Ω, mΩ, hnt, μ, hprob, X, ϱ, hX_stat, _, _, hX_mix3, hϱ_bigO, _, hlrv_eq, _⟩ :=
    exists_nontrivial_mMixing_summable_autocovariance
  exact ⟨Ω, mΩ, hnt, μ, hprob, X, ϱ, hX_stat, hX_mix3, hϱ_bigO, by rw [hlrv_eq]; norm_num,
    hX_stat.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith hX_mix3
      (by norm_num) (by norm_num) hϱ_bigO ⟨aemeasurable_id, Measure.map_id⟩⟩

end Examples

end ProbabilityTheory
