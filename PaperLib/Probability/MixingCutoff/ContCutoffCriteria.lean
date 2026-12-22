/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.VarentropyCutoff
public import PaperLib.Probability.MixingCutoff.Basic

/-!
# Continuous-Time Cutoff Criteria and Mixing-Time Asymptotic Equivalence

Scale invariance, symmetric and pairwise mixing-time ratio criteria for continuous-time total
variation cutoff (`ProbabilityTheory.HasContCutoff`), asymptotic equivalence between arbitrary
threshold mixing times and the cutoff scale, specialization to continuous-time Markov generators
(`Matrix.ctmcMaxTvDist`, `Matrix.ctmcMixingTime`), and identification of discrete worst-case
profile mixing times with `Matrix.mixingTime`, following Guan-Yu Chen and Laurent Saloff-Coste
(2013), *"Comparison of cutoffs between lazy walks and Markovian semigroups"*, *J. Appl. Probab.*
**50**(4), 943–959 (Remark 2.1).

## Main declarations

* `ProbabilityTheory.HasContCutoff.of_tendsto_div_one`: scale invariance of `HasContCutoff` under
  asymptotically equivalent time scalings `s n / t n → 1`.
* `ProbabilityTheory.hasContCutoff_of_symm_mixingTime_ratio`,
  `ProbabilityTheory.hasContCutoff_of_mixingTime_ratio`: symmetric and pairwise mixing-time ratio
  criteria for continuous-time cutoff.
* `ProbabilityTheory.HasContCutoff.tendsto_ctmcMixingTime_div`:
  `ctmcMixingTime (Q n) (π n) ε / t_c n → 1` for every $\varepsilon \in (0, 1)$ under cutoff.
* `ProbabilityTheory.hasContCutoff_ctmcMaxTvDist_of_ctmcMixingTime_ratio`: ratio criterion
  specialized to `Matrix.ctmcMaxTvDist` and `Matrix.ctmcMixingTime`.
* `ProbabilityTheory.profileMixingTime_maxTvDist_eq_mixingTime`:
  `profileMixingTime (P.maxTvDist π) ε = P.mixingTime π ε`.

## References

* Kazuki Okamura, *Cutoff on non-negatively curved chains without symmetric support condition*,
  arXiv:2609.28518 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u

open MeasureTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

namespace ProbabilityTheory

section ContCutoffCriteria

/-- Scale invariance of `HasContCutoff` for profiles that are antitone and bounded in $[0, 1]$ on
$[0, \infty)$: if `HasContCutoff d t` holds and `s n / t n → 1`, then `HasContCutoff d s`. -/
theorem HasContCutoff.of_tendsto_div_one {d : ℕ → ℝ → ℝ} {t s : ℕ → ℝ}
    (hc : HasContCutoff d t)
    (hd_bounds : ∀ n, ∀ u ≥ 0, 0 ≤ d n u ∧ d n u ≤ 1)
    (hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0))
    (hratio : Tendsto (fun n ↦ s n / t n) atTop (𝓝 1)) :
    HasContCutoff d s := by
  have hs_top : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (hc.tendsto_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hc.tendsto_atTop.eventually (eventually_gt_atTop 0),
      hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n htn hrn
    have hmul := mul_lt_mul_of_pos_right hrn htn
    rw [div_mul_cancel₀ _ htn.ne'] at hmul
    exact hmul.le
  refine ⟨hs_top, fun ε hε ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_,
    fun ε hε₀ hε₁ ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  · have hrat_lt : (1 + ε / 2) / (1 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hc.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
        ((hratio.eventually (Ioi_mem_nhds hrat_lt)).and
          ((hc.tendsto_upper (half_pos hε)).eventually (Iio_mem_nhds hδ))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htn, hrn, hup⟩ := hN n hn
    have hle_arg : (1 + ε / 2) * t n ≤ (1 + ε) * s n := by
      have h1 := (div_lt_iff₀ (by linarith : 0 < 1 + ε)).mp hrn
      have h2 := mul_lt_mul_of_pos_right h1 htn
      have h3 : s n / t n * (1 + ε) * t n = s n * (1 + ε) := by field_simp [htn.ne']
      linarith
    have hnn₁ : 0 ≤ (1 + ε / 2) * t n := by positivity
    have hnn₂ : 0 ≤ (1 + ε) * s n := hnn₁.trans hle_arg
    have hd_le : d n ((1 + ε) * s n) ≤ d n ((1 + ε / 2) * t n) := hd_anti n hnn₁ hnn₂ hle_arg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_bounds n _ hnn₂).1]
    exact hd_le.trans_lt hup
  · have hrat_gt : 1 < (1 - ε / 2) / (1 - ε) := (one_lt_div (by linarith)).mpr (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hc.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
        ((hs_top.eventually (eventually_gt_atTop 0)).and
          ((hratio.eventually (Iio_mem_nhds hrat_gt)).and
            ((hc.tendsto_lower (half_pos hε₀) (by linarith)).eventually
              (Ioi_mem_nhds (show 1 - δ < 1 by linarith))))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htn, hsn, hrn, hlo⟩ := hN n hn
    have hle_arg : (1 - ε) * s n ≤ (1 - ε / 2) * t n := by
      have h1 := (lt_div_iff₀ (by linarith : 0 < 1 - ε)).mp hrn
      have h2 := mul_lt_mul_of_pos_right h1 htn
      have h3 : s n / t n * (1 - ε) * t n = s n * (1 - ε) := by field_simp [htn.ne']
      linarith
    have hnn₁ : 0 ≤ (1 - ε) * s n := mul_nonneg (by linarith) hsn.le
    have hnn₂ : 0 ≤ (1 - ε / 2) * t n := hnn₁.trans hle_arg
    have hd_ge : d n ((1 - ε / 2) * t n) ≤ d n ((1 - ε) * s n) := hd_anti n hnn₁ hnn₂ hle_arg
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [(hd_bounds n _ hnn₁).2]⟩

/-- Symmetric mixing-time ratio criterion for continuous-time cutoff: if profiles $d_n$ take
values in $[0, 1]$ on $[0, \infty)$, $t_{\mathrm{mix}}(n, \varepsilon) \ge 0$ satisfies the
Galois equivalence $d_n(t) \le \varepsilon \iff t_{\mathrm{mix}}(n, \varepsilon) \le t$ for
$t \ge 0$ and $\varepsilon \in (0, 1)$, $t_{\mathrm{mix}}(n, 1/4) \to \infty$, and
$t_{\mathrm{mix}}(n, \varepsilon) / t_{\mathrm{mix}}(n, 1 - \varepsilon) \to 1$ for every
$\varepsilon \in (0, 1/2)$, then `HasContCutoff d (fun n ↦ t_mix n (1 / 4))` holds. -/
theorem hasContCutoff_of_symm_mixingTime_ratio {d : ℕ → ℝ → ℝ} {t_mix : ℕ → ℝ → ℝ}
    (hd_bounds : ∀ n, ∀ t ≥ 0, 0 ≤ d n t ∧ d n t ≤ 1)
    (ht_nn : ∀ n ε, 0 ≤ t_mix n ε)
    (hiff : ∀ n ε t, 0 < ε → ε < 1 → 0 ≤ t → (d n t ≤ ε ↔ t_mix n ε ≤ t))
    (ht_top : Tendsto (fun n ↦ t_mix n (1 / 4)) atTop atTop)
    (hratio : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦ t_mix n ε / t_mix n (1 - ε)) atTop (𝓝 1)) :
    HasContCutoff d (fun n ↦ t_mix n (1 / 4)) := by
  have hmono_eps : ∀ n ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ < 1 → t_mix n ε₂ ≤ t_mix n ε₁ := by
    intro n ε₁ ε₂ h1 h12 h2
    have hle : d n (t_mix n ε₁) ≤ ε₁ :=
      (hiff n ε₁ (t_mix n ε₁) h1 (h12.trans_lt h2) (ht_nn n ε₁)).mpr le_rfl
    exact (hiff n ε₂ (t_mix n ε₁) (h1.trans_le h12) h2 (ht_nn n ε₁)).mp (hle.trans h12)
  refine hasContCutoff_of_window_ratio_tendsto_zero hd_bounds ht_nn hiff ht_top
    fun ε hε₀ hε_le ↦ ?_
  have hmem : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hε₀, hε_le.trans_lt (by norm_num)⟩
  have hsub_zero : Tendsto (fun n ↦ t_mix n ε / t_mix n (1 - ε) - 1) atTop (𝓝 0) := by
    simpa using (hratio ε hmem).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlo : ∀ᶠ n in atTop, 0 ≤ (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4) := by
    filter_upwards [ht_top.eventually (eventually_gt_atTop 0)] with n htn
    have hle : t_mix n (1 - ε) ≤ t_mix n ε :=
      hmono_eps n ε (1 - ε) hε₀ (by linarith) (by linarith)
    exact div_nonneg (sub_nonneg.mpr hle) htn.le
  have hhi : ∀ᶠ n in atTop,
      (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4) ≤ t_mix n ε / t_mix n (1 - ε) - 1 := by
    filter_upwards [ht_top.eventually (eventually_gt_atTop 0),
      (hratio ε hmem).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n htn hrn
    have hne : t_mix n (1 - ε) ≠ 0 := fun h0 ↦ by simp [h0] at hrn; linarith
    have hpos_lo : 0 < t_mix n (1 - ε) := lt_of_le_of_ne (ht_nn n (1 - ε)) (Ne.symm hne)
    have hle1 : t_mix n (1 - ε) ≤ t_mix n (1 / 4) :=
      hmono_eps n (1 / 4) (1 - ε) (by norm_num) (by linarith) (by linarith)
    have hle2 : t_mix n (1 - ε) ≤ t_mix n ε :=
      hmono_eps n ε (1 - ε) hε₀ (by linarith) (by linarith)
    have hrat_ge : 0 ≤ t_mix n ε / t_mix n (1 - ε) - 1 :=
      sub_nonneg.mpr ((one_le_div hpos_lo).mpr hle2)
    have hdiv_le : t_mix n (1 - ε) / t_mix n (1 / 4) ≤ 1 := (div_le_one htn).mpr hle1
    calc (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4)
        = (t_mix n ε / t_mix n (1 - ε) - 1) * (t_mix n (1 - ε) / t_mix n (1 / 4)) := by
          field_simp [hne, htn.ne']
      _ ≤ (t_mix n ε / t_mix n (1 - ε) - 1) * 1 := mul_le_mul_of_nonneg_left hdiv_le hrat_ge
      _ = t_mix n ε / t_mix n (1 - ε) - 1 := mul_one _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub_zero hlo hhi

/-- Pairwise mixing-time ratio criterion for continuous-time cutoff at any reference threshold
$\varepsilon_0 \in (0, 1)$: if $t_{\mathrm{mix}}(n, \varepsilon) / t_{\mathrm{mix}}(n, \eta)
\to 1$ whenever $0 < \varepsilon < \eta < 1$ and $t_{\mathrm{mix}}(n, 1/4) \to \infty$, then
`HasContCutoff d (fun n ↦ t_mix n ε₀)` holds for every $\varepsilon_0 \in (0, 1)$. -/
theorem hasContCutoff_of_mixingTime_ratio {d : ℕ → ℝ → ℝ} {t_mix : ℕ → ℝ → ℝ}
    (hd_bounds : ∀ n, ∀ t ≥ 0, 0 ≤ d n t ∧ d n t ≤ 1)
    (ht_nn : ∀ n ε, 0 ≤ t_mix n ε)
    (hiff : ∀ n ε t, 0 < ε → ε < 1 → 0 ≤ t → (d n t ≤ ε ↔ t_mix n ε ≤ t))
    (ht_top : Tendsto (fun n ↦ t_mix n (1 / 4)) atTop atTop)
    (hratio : ∀ ε η, 0 < ε → ε < η → η < 1 →
      Tendsto (fun n ↦ t_mix n ε / t_mix n η) atTop (𝓝 1))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) :
    HasContCutoff d (fun n ↦ t_mix n ε₀) := by
  have hc4 : HasContCutoff d (fun n ↦ t_mix n (1 / 4)) :=
    hasContCutoff_of_symm_mixingTime_ratio hd_bounds ht_nn hiff ht_top
      fun ε hε ↦ hratio ε (1 - ε) hε.1 (by linarith [hε.2]) (by linarith [hε.1])
  have hd_anti : ∀ n, AntitoneOn (d n) (Set.Ici 0) := fun n t₁ ht₁ t₂ _ ht₁₂ ↦ by
    by_contra! hlt
    have ht₁₀ : 0 ≤ t₁ := ht₁
    set m := (d n t₁ + d n t₂) / 2
    have hm₀ : 0 < m := by dsimp only [m]; linarith [(hd_bounds n t₁ ht₁₀).1]
    have hm₁ : m < 1 := by dsimp only [m]; linarith [(hd_bounds n t₂ (ht₁₀.trans ht₁₂)).2]
    have ht_le : t_mix n m ≤ t₁ := (hiff n m t₁ hm₀ hm₁ ht₁₀).mp (by dsimp only [m]; linarith)
    have hd₂ : d n t₂ ≤ m := (hiff n m t₂ hm₀ hm₁ (ht₁₀.trans ht₁₂)).mpr (ht_le.trans ht₁₂)
    dsimp only [m] at hd₂; linarith
  rcases lt_trichotomy ε₀ (1 / 4) with hlt | rfl | hgt
  · exact hc4.of_tendsto_div_one hd_bounds hd_anti (hratio ε₀ (1 / 4) hε₀ hlt (by norm_num))
  · exact hc4
  · have hinv := (hratio (1 / 4) ε₀ (by norm_num) hgt hε₁).inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hc4.of_tendsto_div_one hd_bounds hd_anti (hinv.congr fun n ↦ inv_div _ _)

/-- Under `HasContCutoff` for a family of continuous-time Markov generators `Q n` with stationary
distributions `π n`, every threshold $\varepsilon \in (0, 1)$ satisfies
`ctmcMixingTime (Q n) (π n) ε / t_c n → 1` without requiring any auxiliary finite-time mixing
assumption. -/
theorem HasContCutoff.tendsto_ctmcMixingTime_div {S : ℕ → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {Q : ∀ n, Matrix (S n) (S n) ℝ} (hQ : ∀ n, (Q n).IsMarkovGenerator)
    {π : ∀ n, S n → ℝ} (hπ_stat : ∀ n, (π n) ᵥ* (Q n) = 0)
    {t_c : ℕ → ℝ}
    (hc : HasContCutoff (fun n t ↦ (Q n).ctmcMaxTvDist (π n) t) t_c)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n ↦ (Q n).ctmcMixingTime (π n) ε / t_c n) atTop (𝓝 1) := by
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη₀ : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη₁ : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_lt : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hc.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
      (((hc.tendsto_upper hη₀).eventually (Iio_mem_nhds hε₀)).and
        ((hc.tendsto_lower hη₀ hη₁).eventually (Ioi_mem_nhds hε₁))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨htn, hup, hlo⟩ := hN n hn
  have harg_up : 0 ≤ (1 + η) * t_c n := by positivity
  have hmix : ∃ s : ℝ, 0 ≤ s ∧ (Q n).ctmcMaxTvDist (π n) s ≤ ε :=
    ⟨(1 + η) * t_c n, harg_up, hup.le⟩
  have hle_up : (Q n).ctmcMixingTime (π n) ε / t_c n ≤ 1 + η :=
    (div_le_iff₀ htn).mpr (Matrix.ctmcMixingTime_le_of_ctmcMaxTvDist_le harg_up hup.le)
  have hlt_lo : 1 - η < (Q n).ctmcMixingTime (π n) ε / t_c n := by
    rw [lt_div_iff₀ htn]
    by_contra! hge
    have hd_le := Matrix.ctmcMaxTvDist_le_of_ctmcMixingTime_le (hQ n) (hπ_stat n) hmix hge
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuous-time mixing-time ratio criterion specialized to `Matrix.ctmcMaxTvDist` and
`Matrix.ctmcMixingTime` for finite-state Markov generators `Q n` with stationary probability
distributions `π n`. -/
theorem hasContCutoff_ctmcMaxTvDist_of_ctmcMixingTime_ratio {S : ℕ → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {Q : ∀ n, Matrix (S n) (S n) ℝ} (hQ : ∀ n, (Q n).IsMarkovGenerator)
    {π : ∀ n, S n → ℝ} (hπ_prob : ∀ n, IsProbDist (π n))
    (hπ_stat : ∀ n, (π n) ᵥ* (Q n) = 0)
    (hmix : ∀ n, ∀ ε > 0, ∃ t ≥ 0, (Q n).ctmcMaxTvDist (π n) t ≤ ε)
    (ht_top : Tendsto (fun n ↦ (Q n).ctmcMixingTime (π n) (1 / 4)) atTop atTop)
    (hratio : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦ (Q n).ctmcMixingTime (π n) ε / (Q n).ctmcMixingTime (π n) (1 - ε))
        atTop (𝓝 1)) :
    HasContCutoff (fun n t ↦ (Q n).ctmcMaxTvDist (π n) t)
      (fun n ↦ (Q n).ctmcMixingTime (π n) (1 / 4)) :=
  hasContCutoff_of_symm_mixingTime_ratio
    (fun n _t ht ↦ ⟨Matrix.ctmcMaxTvDist_nonneg _ _ _,
      Matrix.ctmcMaxTvDist_le_one (hQ n) (hπ_prob n) ht⟩)
    (fun _n _ε ↦ Matrix.ctmcMixingTime_nonneg _ _ _)
    (fun n ε _t hε₀ _ ht ↦
      (Matrix.ctmcMixingTime_le_iff (hQ n) (hπ_stat n) (hmix n ε hε₀) ht).symm)
    ht_top hratio

/-- Identification of `ProbabilityTheory.profileMixingTime (P.maxTvDist π)` with
`Matrix.mixingTime P π` on any finite state space. -/
@[simp, grind =]
theorem profileMixingTime_maxTvDist_eq_mixingTime {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (π : α → ℝ) (ε : ℝ) :
    profileMixingTime (P.maxTvDist π) ε = P.mixingTime π ε := by
  rw [profileMixingTime_def, Matrix.mixingTime_def]

end ContCutoffCriteria

end ProbabilityTheory

end
