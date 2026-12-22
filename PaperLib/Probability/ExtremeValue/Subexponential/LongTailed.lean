/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Long-Tailed Functions, Insensitivity Scales, and Exponential Tilt Equivalence

Fundamental structural theory for the long-tailed classes $\mathcal{L}_\gamma$ and $\mathcal{L}$,
$\alpha$-insensitivity scales, decay and convolution closure of $\mathcal{L}$ and
$\mathcal{L}_\gamma$, universal lower convolution bounds, Esscher exponential tilt equivalences
between $(\mathcal{L}, \mathcal{S})$ and $(\mathcal{L}_\gamma, \mathcal{S}_\gamma)$, and the
density-to-measure bridge including the Watanabe--Yamamuro tail equivalence for $\gamma > 0$,
formalized under standard Lean axioms.

## Main definitions

This module builds on `PaperLib.Probability.ExtremeValue.Subexponential.Defs` (in particular
`PaperLib.ProbabilityTheory.IsProbDensity`, `PaperLib.ProbabilityTheory.IsPosProbDensity`,
`PaperLib.ProbabilityTheory.IsLongTailedGamma`, `PaperLib.ProbabilityTheory.IsLongTailedFn`,
`PaperLib.ProbabilityTheory.IsInsensitive`, `PaperLib.ProbabilityTheory.IsSubexpDensityGamma`,
`PaperLib.ProbabilityTheory.IsSubexpDensity`, `PaperLib.ProbabilityTheory.IsSubexpMeasureGamma`,
`PaperLib.ProbabilityTheory.IsSubexpMeasure`, `PaperLib.ProbabilityTheory.expTilt`,
`PaperLib.ProbabilityTheory.densityMeasure`, and `PaperLib.ProbabilityTheory.upperTailProb`).

## Main results

* **Uniform convergence, $\alpha$-insensitivity, and exponential growth bounds**:
  `PaperLib.ProbabilityTheory.IsLongTailedFn.uniform_on_Icc`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.exists_isInsensitive`,
  `PaperLib.ProbabilityTheory.IsInsensitive.min`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.exists_common_isInsensitive`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.exists_common_isInsensitive_three`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.exists_exp_growth_bound`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.tendsto_exp_neg_mul_zero`.
* **Decay, local integrability, and additive closure of $\mathcal{L}$**:
  `PaperLib.ProbabilityTheory.IsLongTailedFn.tendsto_zero_of_integrable`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.tendsto_zero_of_isProbDensity`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.bounded_eventually`,
  `PaperLib.ProbabilityTheory.eventually_integrable_convolution_integrand_of_bdd`,
  `PaperLib.ProbabilityTheory.eventually_integrable_convolution_integrand`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.add`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.convex_comb`,
  `PaperLib.ProbabilityTheory.IsInsensitive.add`,
  `PaperLib.ProbabilityTheory.IsInsensitive.convex_comb`.
* **Insensitivity integral limits, lower convolution bounds, and $\mathcal{L}$ closure**:
  `PaperLib.ProbabilityTheory.tendsto_setIntegral_Icc_insensitive`,
  `PaperLib.ProbabilityTheory.tendsto_setIntegral_Icc_nonneg_insensitive`,
  `PaperLib.ProbabilityTheory.eventually_le_convolution_div_left`,
  `PaperLib.ProbabilityTheory.eventually_div_convolution_le_left`,
  `PaperLib.ProbabilityTheory.eventually_le_convolution_div_add`,
  `PaperLib.ProbabilityTheory.eventually_add_div_convolution_le`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.convolution`.
* **Exponential tilt equivalence and $\mathcal{L}_\gamma$ convolution closure**:
  `PaperLib.ProbabilityTheory.isLongTailedGamma_exp_neg_mul_iff`,
  `PaperLib.ProbabilityTheory.isLongTailedFn_exp_mul_iff`,
  `PaperLib.ProbabilityTheory.isLongTailedGamma_expTilt_iff`,
  `PaperLib.ProbabilityTheory.isLongTailedGamma_of_tendsto_shift`,
  `PaperLib.ProbabilityTheory.isLongTailedFn_expTilt_neg_iff`,
  `PaperLib.ProbabilityTheory.isSubexpDensityGamma_expTilt_iff`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_expTilt_neg_iff`,
  `PaperLib.ProbabilityTheory.isSubexpDensityGamma_conv_expTilt_iff`,
  `PaperLib.ProbabilityTheory.IsLongTailedGamma.convolution`.
* **Density-to-measure bridge and Watanabe--Yamamuro tail equivalence**:
  `PaperLib.ProbabilityTheory.upperTailProb_densityMeasure_pos_of_isLongTailedGamma`,
  `PaperLib.ProbabilityTheory.IsLongTailedGamma.upperTailProb_densityMeasure`,
  `PaperLib.ProbabilityTheory.IsSubexpDensityGamma.isSubexpMeasureGamma_densityMeasure`,
  `PaperLib.ProbabilityTheory.IsSubexpDensity.isSubexpMeasure_densityMeasure`,
  `PaperLib.ProbabilityTheory.IsLongTailedGamma.tendsto_upperTailProb_div`,
  `PaperLib.ProbabilityTheory.isSubexpMeasureGamma_densityMeasure_iff`.

## References

* S. Foss, D. Korshunov, and S. Zachary, *An Introduction to Heavy-Tailed and Subexponential
  Distributions*, 2nd ed., Springer, 2013 (`doi:10.1007/978-1-4614-7101-1`).
* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1989 (`doi:10.1017/cbo9780511721434`).
* C. Klüppelberg, *Subexponential distributions and characterizations of related classes*,
  Probab. Theory Related Fields 82 (1989), 259-269 (`doi:10.1007/bf00354763`).
* T. Watanabe and K. Yamamuro, *Ratio of the tail of an infinitely divisible distribution on the
  line to that of its Lévy measure*, Electron. J. Probab. 15 (2010), 1-35
  (`doi:10.1214/ejp.v15-732`).
* Muneya Matsui, Toshiro Watanabe, *On convolution closure properties of subexponentiality
  approaching from densities*, arXiv:2308.16727 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory _root_.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace PaperLib.ProbabilityTheory

private lemma setIntegral_Ioi_shift_add (φ : ℝ → ℝ) (a y : ℝ) :
    ∫ t in Ioi a, φ (t + y) = ∫ s in Ioi (a + y), φ s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun s ↦ (Ioi (a + y)).indicator φ s) y]
  congr 1 with t; simp [indicator_apply]

private lemma setIntegral_Ioi_shift_sub (φ : ℝ → ℝ) (a y : ℝ) :
    ∫ t in Ioi a, φ (t - y) = ∫ s in Ioi (a - y), φ s := by
  simpa only [sub_eq_add_neg] using setIntegral_Ioi_shift_add φ a (-y)

private lemma setIntegral_Ioc_shift_add (φ : ℝ → ℝ) (a b y : ℝ) :
    ∫ t in Ioc a b, φ (t + y) = ∫ s in Ioc (a + y) (b + y), φ s := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_add_right_eq_self (fun s ↦ (Ioc (a + y) (b + y)).indicator φ s) y]
  congr 1 with t; simp [indicator_apply, mem_Ioc]

/-! ### 1. Uniform Convergence Theorem, $\alpha$-Insensitivity, and Exponential Growth Bounds -/

section UniformConvergence

variable {f g h α β : ℝ → ℝ}

private lemma tendsto_volume_real_log_sub_Icc (hf : IsLongTailedFn f) {x₀ b δ : ℝ}
    (hb : 0 ≤ b) (hpos : ∀ w ≥ x₀, 0 < f w) {z : ℕ → ℝ} (hz_top : Tendsto z atTop atTop)
    (hz_ge : ∀ n, x₀ + b ≤ z n) (hδ : 0 < δ) :
    Tendsto
      (fun n ↦ volume.real {t ∈ Icc (0 : ℝ) b | |Real.log (f (z n - t)) - Real.log (f (z n))| < δ})
      atTop (𝓝 b) := by
  let S : ℕ → Set ℝ := fun n ↦
    {t ∈ Icc (0 : ℝ) b | |Real.log (f (z n - t)) - Real.log (f (z n))| < δ}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_Icc.inter <| (continuous_abs.measurable.comp
      ((hf.measurable.comp (measurable_const.sub measurable_id)).log.sub measurable_const))
      measurableSet_Iio
  have h_lim : ∀ t : ℝ, Tendsto (fun n ↦ (S n).indicator (fun _ ↦ (1 : ℝ)) t)
      atTop (𝓝 ((Icc (0 : ℝ) b).indicator (fun _ ↦ (1 : ℝ)) t)) := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) b
    · rw [indicator_of_mem ht]
      have hlog : Tendsto (fun n ↦ Real.log (f (z n - t) / f (z n))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp
            (((isLongTailedFn_iff.mp hf).2.2 t).comp hz_top)
      have hlog_eq : ∀ n, Real.log (f (z n - t) / f (z n)) =
          Real.log (f (z n - t)) - Real.log (f (z n)) := fun n ↦
        Real.log_div (hpos _ (by linarith [hz_ge n, ht.2])).ne' (hpos _ (by linarith [hz_ge n])).ne'
      simp_rw [hlog_eq] at hlog
      have habs : Tendsto (fun n ↦ |Real.log (f (z n - t)) - Real.log (f (z n))|) atTop (𝓝 0) := by
        simpa [abs_zero] using hlog.abs
      refine tendsto_const_nhds.congr' ((habs.eventually (Iio_mem_nhds hδ)).mono fun n hn ↦ ?_)
      exact (indicator_of_mem (show t ∈ S n from ⟨ht, hn⟩) (fun _ ↦ (1 : ℝ))).symm
    · simp_rw [indicator_of_notMem ht, indicator_of_notMem (fun hmem : t ∈ S _ ↦ ht hmem.1)]
      exact tendsto_const_nhds
  have h_tend := tendsto_integral_of_dominated_convergence
    ((Icc (0 : ℝ) b).indicator (fun _ ↦ (1 : ℝ)))
    (fun n ↦ ((aestronglyMeasurable_indicator_iff (hS_meas n)).mpr aestronglyMeasurable_const))
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := (measure_Icc_lt_top (μ := volume)).ne)))
    (fun n ↦ ae_of_all _ fun t ↦ by
      by_cases ht : t ∈ S n
      · rw [indicator_of_mem ht, indicator_of_mem ht.1, Real.norm_of_nonneg zero_le_one]
      · rw [indicator_of_notMem ht, norm_zero]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) t)
    (ae_of_all _ h_lim)
  have h_lhs : ∀ n, ∫ t, (S n).indicator (fun _ ↦ (1 : ℝ)) t = volume.real (S n) := fun n ↦ by
    rw [integral_indicator (hS_meas n), setIntegral_const, smul_eq_mul, mul_one]
  have h_rhs : ∫ t, (Icc (0 : ℝ) b).indicator (fun _ ↦ (1 : ℝ)) t = b := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc, sub_zero, max_eq_left hb]
  simpa only [h_lhs, h_rhs] using h_tend

private lemma log_diff_uniform_Icc_zero_one (hf : IsLongTailedFn f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in atTop, ∀ y ∈ Icc (0 : ℝ) 1, |Real.log (f (x - y)) - Real.log (f x)| < δ := by
  classical
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hf.eventually_pos
  by_contra hnot
  have hfreq : ∀ n : ℕ, ∃ x ≥ max (x₀ + 2) (n : ℝ), ∃ y ∈ Icc (0 : ℝ) 1,
      δ ≤ |Real.log (f (x - y)) - Real.log (f x)| := fun n ↦ by
    rw [eventually_atTop] at hnot; push Not at hnot; exact hnot (max (x₀ + 2) n)
  choose x hx y hy hbad using hfreq
  have hx_x0 : ∀ n : ℕ, x₀ + 2 ≤ x n := fun n ↦ (le_max_left _ _).trans (hx n)
  have hx_nat : ∀ n : ℕ, (n : ℝ) ≤ x n := fun n ↦ (le_max_right _ _).trans (hx n)
  have hxy_top : Tendsto (fun n ↦ x n - y n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith [(hy n).2, hx_nat n])
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hA_ev := (tendsto_volume_real_log_sub_Icc hf (by norm_num : (0 : ℝ) ≤ 2) hx₀
    (tendsto_atTop_mono hx_nat tendsto_natCast_atTop_atTop) hx_x0 (half_pos hδ)).eventually
    (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2))
  have hB_ev := (tendsto_volume_real_log_sub_Icc hf zero_le_one hx₀ hxy_top
    (fun n ↦ by linarith [(hy n).2, hx_x0 n]) (half_pos hδ)).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N, hAN, hBN⟩ := (hA_ev.and hB_ev).exists
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 2 | |Real.log (f (x N - t)) - Real.log (f (x N))| < δ / 2}
  let B : Set ℝ :=
    {u ∈ Icc (0 : ℝ) 1 | |Real.log (f (x N - y N - u)) - Real.log (f (x N - y N))| < δ / 2}
  let C : Set ℝ := (fun t ↦ t + (-y N)) ⁻¹' B
  have hA_sub : A ⊆ Icc (0 : ℝ) 2 := fun _ ht ↦ ht.1
  have hC_sub : C ⊆ Icc (0 : ℝ) 2 := fun t ht ↦ by
    have htu : t - y N ∈ B := by simpa [C, sub_eq_add_neg] using ht
    exact ⟨by linarith [htu.1.1, (hy N).1], by linarith [htu.1.2, (hy N).2]⟩
  have hC_meas : MeasurableSet C := (measurableSet_Icc.inter <| (continuous_abs.measurable.comp
      ((hf.measurable.comp (measurable_const.sub measurable_id)).log.sub measurable_const))
      measurableSet_Iio).preimage (measurable_id.add_const _)
  have hAC_ne : (A ∩ C).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hempty
    have h_sum := measureReal_union (μ := volume) hempty hC_meas
      ((measure_mono hA_sub).trans_lt measure_Icc_lt_top).ne
      ((measure_mono hC_sub).trans_lt measure_Icc_lt_top).ne
    have h_le : volume.real (A ∪ C) ≤ volume.real (Icc (0 : ℝ) 2) :=
      measureReal_mono (union_subset hA_sub hC_sub) measure_Icc_lt_top.ne
    have hC_vol : volume.real C = volume.real B := by
      simp only [Measure.real, C, measure_preimage_add_right]
    have h_icc2 : volume.real (Icc (0 : ℝ) 2) = 2 := by simp [Real.volume_real_Icc]
    linarith [hAN, hBN, hC_vol, h_sum, h_le, h_icc2]
  obtain ⟨t, htA, htC⟩ := hAC_ne
  have htri : |Real.log (f (x N - y N)) - Real.log (f (x N))| < δ := by
    have hsub := abs_sub_le (Real.log (f (x N - y N))) (Real.log (f (x N - t)))
      (Real.log (f (x N)))
    have h1 : |Real.log (f (x N - y N)) - Real.log (f (x N - t))| < δ / 2 := by
      rw [abs_sub_comm, show x N - t = x N - y N - (t + -y N) by ring]; exact htC.2
    linarith [hsub, h1, htA.2]
  exact (hbad N).not_gt htri

private lemma log_diff_uniform_abs_le_one (hf : IsLongTailedFn f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in atTop, ∀ y : ℝ, |y| ≤ 1 → |Real.log (f (x - y)) - Real.log (f x)| ≤ δ := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (log_diff_uniform_Icc_zero_one hf hδ)
  refine eventually_atTop.mpr ⟨x₀, fun x hx y hy ↦ ?_⟩
  by_cases hy0 : 0 ≤ y
  · exact (hx₀ x hx y ⟨hy0, (abs_le.mp hy).2⟩).le
  · push Not at hy0
    have hstep := hx₀ (x + -y) (by linarith) (-y) ⟨by linarith, by linarith [(abs_le.mp hy).1]⟩
    rw [show x + -y - -y = x by ring, show x + -y = x - y by ring, abs_sub_comm] at hstep
    exact hstep.le

/-- **Uniform Convergence Theorem for $\mathcal{L}$**: if `f ∈ ℒ`, then `f(x - y) / f(x) → 1` as
`x → ∞` uniformly on `[-M, M]` for every `M ≥ 0`. -/
theorem IsLongTailedFn.uniform_on_Icc (hf : IsLongTailedFn f) {M : ℝ} (hM : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y, |y| ≤ M → |f (x - y) / f x - 1| ≤ ε := by
  let η : ℝ := min ε (1 / 2)
  have hη_pos : 0 < η := lt_min hε (by norm_num)
  have h1m_pos : 0 < 1 - η := by linarith [min_le_right ε (1 / 2)]
  let δ : ℝ := min (Real.log (1 + η)) (-Real.log (1 - η))
  have hδ_pos : 0 < δ :=
    lt_min (Real.log_pos (by linarith)) (neg_pos.mpr (Real.log_neg h1m_pos (by linarith)))
  let N : ℕ := Nat.ceil M; let m : ℕ := N + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos N)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (log_diff_uniform_abs_le_one hf (div_pos hδ_pos hm_pos))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hf.eventually_pos
  refine eventually_atTop.mpr ⟨max (X₁ + (N : ℝ)) (X₀ + M), fun x hx y hy ↦ ?_⟩
  have hx_X1 : X₁ + (N : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx_X0 : X₀ + M ≤ x := (le_max_right _ _).trans hx
  have hfx_pos : 0 < f x := hX₀ x (by linarith)
  have hfxy_pos : 0 < f (x - y) := hX₀ (x - y) (by linarith [(abs_le.mp hy).2])
  let s : ℝ := y / (m : ℝ)
  have hs_abs : |s| ≤ 1 := by
    rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos]
    exact hy.trans ((Nat.le_ceil M).trans (by dsimp [m]; push_cast; linarith))
  have hstep : ∀ k ∈ Finset.range m,
      |Real.log (f (x - ((k + 1 : ℕ) : ℝ) * s)) - Real.log (f (x - (k : ℝ) * s))| ≤
        δ / (m : ℝ) := fun k hk ↦ by
    have hk_le_N : (k : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hks : (k : ℝ) * s ≤ (N : ℝ) :=
      ((mul_le_mul_of_nonneg_left (le_abs_self s) (Nat.cast_nonneg k)).trans
        (by nlinarith)).trans hk_le_N
    rw [show x - ((k + 1 : ℕ) : ℝ) * s = (x - (k : ℝ) * s) - s by push_cast; ring]
    exact hX₁ (x - (k : ℝ) * s) (by linarith) s hs_abs
  have hlog_bound : |Real.log (f (x - y) / f x)| ≤ δ := by
    have hsum_id : Real.log (f (x - y)) - Real.log (f x) = ∑ k ∈ Finset.range m,
        (Real.log (f (x - ((k + 1 : ℕ) : ℝ) * s)) - Real.log (f (x - (k : ℝ) * s))) := by
      rw [Finset.sum_range_sub (fun k ↦ Real.log (f (x - (k : ℝ) * s))) m]
      have hms : (m : ℝ) * s = y := by simp only [s]; field_simp [hm_pos.ne']
      simp only [Nat.cast_zero, zero_mul, sub_zero, hms]
    rw [Real.log_div hfxy_pos.ne' hfx_pos.ne', hsum_id]
    calc |∑ k ∈ Finset.range m,
            (Real.log (f (x - ((k + 1 : ℕ) : ℝ) * s)) - Real.log (f (x - (k : ℝ) * s)))|
        ≤ ∑ k ∈ Finset.range m,
            |Real.log (f (x - ((k + 1 : ℕ) : ℝ) * s)) - Real.log (f (x - (k : ℝ) * s))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, (δ / (m : ℝ)) := Finset.sum_le_sum hstep
      _ = δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hm_pos.ne']
  have hlog_pair := abs_le.mp hlog_bound
  have hratio_pos : 0 < f (x - y) / f x := div_pos hfxy_pos hfx_pos
  have hupper : f (x - y) / f x ≤ 1 + η := by
    have hexp := Real.exp_le_exp.mpr (hlog_pair.2.trans (min_le_left _ _))
    rwa [Real.exp_log hratio_pos, Real.exp_log (by linarith)] at hexp
  have hlower : 1 - η ≤ f (x - y) / f x := by
    have hmin : Real.log (1 - η) ≤ -δ := by
      linarith [min_le_right (Real.log (1 + η)) (-Real.log (1 - η))]
    have hexp := Real.exp_le_exp.mpr (hmin.trans hlog_pair.1)
    rwa [Real.exp_log h1m_pos, Real.exp_log hratio_pos] at hexp
  exact (abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hupper, sub_le_comm.mp hlower⟩).trans
    (min_le_left _ _)

/-- Every long-tailed function `f ∈ ℒ` admits an `α`-insensitivity scale `α : ℝ → ℝ` such that
`IsInsensitive f α`. -/
theorem IsLongTailedFn.exists_isInsensitive (hf : IsLongTailedFn f) :
    ∃ α : ℝ → ℝ, IsInsensitive f α := by
  classical
  have hR : ∀ n : ℕ, ∃ R : ℝ, ∀ x ≥ R, ∀ y : ℝ,
      |y| ≤ (n : ℝ) → |f (x - y) / f x - 1| ≤ 1 / ((n : ℝ) + 1) := fun n ↦
    eventually_atTop.mp (hf.uniform_on_Icc (Nat.cast_nonneg n) (by positivity))
  choose R hR using hR
  let T : ℕ → ℝ := Nat.rec (max (R 0) 1)
    fun n prev ↦ max (prev + 1) (max (R (n + 1)) (2 * ((n : ℝ) + 2)))
  have hT_step : ∀ n, T n + 1 ≤ T (n + 1) := fun _ ↦ le_max_left _ _
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ fun n ↦ by linarith [hT_step n]
  have hT_R : ∀ n, R n ≤ T n := fun n ↦ by
    cases n with
    | zero => exact le_max_left _ _
    | succ n => exact (le_max_left _ _).trans (le_max_right _ _)
  have hT_gt_two : ∀ n : ℕ, 2 * (n : ℝ) < T n := fun n ↦ by
    cases n with
    | zero => exact lt_of_lt_of_le (by norm_num) (le_max_right (R 0) 1)
    | succ n =>
      have := (le_max_right (R (n + 1)) (2 * ((n : ℝ) + 2))).trans (le_max_right (T n + 1) _)
      push_cast; linarith
  have hT_ex : ∀ x : ℝ, ∃ n : ℕ, x < T (n + 1) := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (max x 0)
    exact ⟨n, lt_trans (lt_of_le_of_lt (le_max_left x 0) hn)
      (lt_of_le_of_lt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (hT_gt_two (n + 1)))⟩
  let k : ℝ → ℕ := fun x ↦ Nat.find (hT_ex x)
  have hk_lt : ∀ x, x < T (k x + 1) := fun x ↦ Nat.find_spec (hT_ex x)
  have hk_ge : ∀ x, T 0 ≤ x → T (k x) ≤ x := fun x hx ↦ by
    cases hkn : k x with
    | zero => exact hx
    | succ m =>
      exact not_lt.mp (Nat.find_min (hT_ex x) (show m < k x by rw [hkn]; exact Nat.lt_succ_self m))
  refine ⟨fun x ↦ (k x : ℝ), isInsensitive_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · refine tendsto_atTop_atTop.mpr fun b ↦ ⟨T (Nat.ceil (max b 0)), fun x hx ↦ ?_⟩
    have hk_ge_N := Nat.lt_succ_iff.mp (hT_strict.lt_iff_lt.mp (hx.trans_lt (hk_lt x)))
    exact ((le_max_left b 0).trans (Nat.le_ceil _)).trans (Nat.cast_le.mpr hk_ge_N)
  · refine eventually_atTop.mpr ⟨T 1, fun x hx ↦ ?_⟩
    have hx0 : T 0 ≤ x := (hT_strict.monotone zero_le_one).trans hx
    by_cases hk0 : k x = 0
    · rw [hk0, Nat.cast_zero]; linarith [hT_gt_two 1]
    · linarith [hT_gt_two (k x), hk_ge x hx0]
  · intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨T N, fun x hx y hy ↦ ?_⟩
    have hx0 : T 0 ≤ x := (hT_strict.monotone (Nat.zero_le N)).trans hx
    have hk_ge_N := Nat.lt_succ_iff.mp (hT_strict.lt_iff_lt.mp (hx.trans_lt (hk_lt x)))
    have h1_le : 1 / ((k x : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_ge_N)
    exact (hR (k x) x ((hT_R (k x)).trans (hk_ge x hx0)) y hy).trans (h1_le.trans hN.le)

private lemma tendsto_min_atTop (hα : Tendsto α atTop atTop) (hβ : Tendsto β atTop atTop) :
    Tendsto (fun x ↦ min (α x) (β x)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hα hβ ⊢
  intro b; obtain ⟨x₁, hx₁⟩ := hα b; obtain ⟨x₂, hx₂⟩ := hβ b
  exact ⟨max x₁ x₂, fun x hx ↦
    le_min (hx₁ x ((le_max_left _ _).trans hx)) (hx₂ x ((le_max_right _ _).trans hx))⟩

/-- Taking the pointwise minimum `x ↦ min (α x) (β x)` preserves insensitivity for both `f` and
`g`. -/
theorem IsInsensitive.min (hf : IsInsensitive f α) (hg : IsInsensitive g β) :
    IsInsensitive f (fun x ↦ Min.min (α x) (β x)) ∧
      IsInsensitive g (fun x ↦ Min.min (α x) (β x)) := by
  have htop := tendsto_min_atTop hf.tendsto_atTop hg.tendsto_atTop
  exact ⟨hf.mono htop (Eventually.of_forall fun _ ↦ min_le_left _ _),
    hg.mono htop (Eventually.of_forall fun _ ↦ min_le_right _ _)⟩

/-- Any two long-tailed functions `f, g ∈ ℒ` share a common `α`-insensitivity scale. -/
theorem IsLongTailedFn.exists_common_isInsensitive (hf : IsLongTailedFn f) (hg : IsLongTailedFn g) :
    ∃ α : ℝ → ℝ, IsInsensitive f α ∧ IsInsensitive g α := by
  obtain ⟨α, hα⟩ := hf.exists_isInsensitive; obtain ⟨β, hβ⟩ := hg.exists_isInsensitive
  exact ⟨fun x ↦ min (α x) (β x), hα.min hβ⟩

/-- Any three long-tailed functions `f, g, h ∈ ℒ` share a common `α`-insensitivity scale. -/
theorem IsLongTailedFn.exists_common_isInsensitive_three (hf : IsLongTailedFn f)
    (hg : IsLongTailedFn g) (hh : IsLongTailedFn h) :
    ∃ α : ℝ → ℝ, IsInsensitive f α ∧ IsInsensitive g α ∧ IsInsensitive h α := by
  obtain ⟨α, hαf, hαg⟩ := hf.exists_common_isInsensitive hg
  obtain ⟨β, hβh⟩ := hh.exists_isInsensitive
  have hmin1 := hαf.min hβh
  exact ⟨fun x ↦ min (α x) (β x), hmin1.1,
    hαg.mono (tendsto_min_atTop hαg.tendsto_atTop hβh.tendsto_atTop)
      (Eventually.of_forall fun _ ↦ min_le_left _ _), hmin1.2⟩

/-- **Potter-type exponential growth/decay bound for $\mathcal{L}$**: for any `f ∈ ℒ` and `δ > 0`,
there exist `x₀ : ℝ` and `C > 0` such that for all `x ≥ x₀` and `u ≥ 0`,
`C⁻¹ * exp (-(δ * u)) * f x ≤ f (x + u) ≤ C * exp (δ * u) * f x`. -/
theorem IsLongTailedFn.exists_exp_growth_bound (hf : IsLongTailedFn f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ : ℝ, ∃ C > 0, ∀ x ≥ x₀, ∀ u ≥ 0,
      f (x + u) ≤ C * Real.exp (δ * u) * f x ∧
        C⁻¹ * Real.exp (-(δ * u)) * f x ≤ f (x + u) := by
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (log_diff_uniform_abs_le_one hf hδ)
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hf.eventually_pos
  refine ⟨max x₁ x₂, Real.exp δ, Real.exp_pos δ, fun x hx u hu ↦ ?_⟩
  have hx_x1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hfx_pos : 0 < f x := hx₂ x ((le_max_right _ _).trans hx)
  have hfxu_pos : 0 < f (x + u) := hx₂ (x + u) (by linarith [le_max_right x₁ x₂])
  let n : ℕ := Nat.floor u
  have hn_le : (n : ℝ) ≤ u := Nat.floor_le hu
  have hu_lt : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  have hstep : ∀ k ∈ Finset.range n,
      |Real.log (f (x + ((k + 1 : ℕ) : ℝ))) - Real.log (f (x + (k : ℝ)))| ≤ δ := fun k _ ↦ by
    rw [show x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) - (-1 : ℝ) by push_cast; ring]
    exact hx₁ (x + (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (-1) (by norm_num)
  have hrem : |Real.log (f (x + u)) - Real.log (f (x + (n : ℝ)))| ≤ δ := by
    rw [show x + u = (x + (n : ℝ)) - (-(u - (n : ℝ))) by ring]
    exact hx₁ (x + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (-(u - (n : ℝ)))
      (by rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hn_le)]; linarith)
  have hlog_abs : |Real.log (f (x + u) / f x)| ≤ δ * u + δ := by
    have htele : Real.log (f (x + (n : ℝ))) - Real.log (f x) = ∑ k ∈ Finset.range n,
        (Real.log (f (x + ((k + 1 : ℕ) : ℝ))) - Real.log (f (x + (k : ℝ)))) := by
      rw [Finset.sum_range_sub (fun k ↦ Real.log (f (x + (k : ℝ)))) n]; simp
    rw [Real.log_div hfxu_pos.ne' hfx_pos.ne']
    calc |Real.log (f (x + u)) - Real.log (f x)|
        ≤ |Real.log (f (x + u)) - Real.log (f (x + (n : ℝ)))| +
            |Real.log (f (x + (n : ℝ))) - Real.log (f x)| := abs_sub_le _ _ _
      _ ≤ δ + ∑ k ∈ Finset.range n,
            |Real.log (f (x + ((k + 1 : ℕ) : ℝ))) - Real.log (f (x + (k : ℝ)))| := by
          rw [htele]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ δ + ∑ _k ∈ Finset.range n, δ := by gcongr with k hk; exact hstep k hk
      _ = δ * (n : ℝ) + δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ δ * u + δ := by gcongr
  have hpair := abs_le.mp hlog_abs
  have hratio_pos : 0 < f (x + u) / f x := div_pos hfxu_pos hfx_pos
  refine ⟨?_, ?_⟩
  · have hle := Real.exp_le_exp.mpr hpair.2
    rw [Real.exp_log hratio_pos, Real.exp_add, mul_comm (Real.exp (δ * u))] at hle
    exact (div_le_iff₀ hfx_pos).mp hle
  · have hge := Real.exp_le_exp.mpr hpair.1
    rw [Real.exp_log hratio_pos, show -(δ * u + δ) = -δ + -(δ * u) by ring,
      Real.exp_add, Real.exp_neg] at hge
    exact (le_div_iff₀ hfx_pos).mp hge

/-- Every long-tailed function `f ∈ ℒ` grows more slowly than every positive exponential:
`exp (-(δ * x)) * f x → 0` as `x → ∞` for any `δ > 0`. -/
theorem IsLongTailedFn.tendsto_exp_neg_mul_zero (hf : IsLongTailedFn f) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x ↦ Real.exp (-(δ * x)) * f x) atTop (𝓝 0) := by
  obtain ⟨x₀, C, _, hbound⟩ := hf.exists_exp_growth_bound (half_pos hδ)
  have htop : Tendsto (fun x : ℝ ↦ (C * Real.exp (-(δ / 2 * x₀)) * f x₀) *
      Real.exp (-(δ / 2) * x)) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hδ)) tendsto_id)
    simpa only [Function.comp_def, id_eq, mul_zero] using
      hexp.const_mul (C * Real.exp (-(δ / 2 * x₀)) * f x₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (hf.nonneg x)) ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hfx := (hbound x₀ le_rfl (x - x₀) (sub_nonneg.mpr hx)).1; rw [add_sub_cancel] at hfx
  have hexp_eq : Real.exp (-(δ * x)) * Real.exp (δ / 2 * (x - x₀)) =
      Real.exp (-(δ / 2 * x₀)) * Real.exp (-(δ / 2) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (-(δ * x)) * f x
      ≤ Real.exp (-(δ * x)) * (C * Real.exp (δ / 2 * (x - x₀)) * f x₀) :=
        mul_le_mul_of_nonneg_left hfx (Real.exp_pos _).le
    _ = (C * Real.exp (-(δ / 2 * x₀)) * f x₀) * Real.exp (-(δ / 2) * x) := by
        rw [show Real.exp (-(δ * x)) * (C * Real.exp (δ / 2 * (x - x₀)) * f x₀) =
          C * (Real.exp (-(δ * x)) * Real.exp (δ / 2 * (x - x₀))) * f x₀ by ring, hexp_eq]; ring

end UniformConvergence

/-! ### 2. Decay, Local Integrability, and Additive Closure of $\mathcal{L}$ -/

section DecayAndClosure

variable {f g α : ℝ → ℝ}

private lemma tendsto_setIntegral_Ioi_zero (hint : Integrable f volume) :
    Tendsto (fun a : ℝ ↦ ∫ t in Ioi a, f t) atTop (𝓝 0) := by
  rw [show (fun a : ℝ ↦ ∫ t in Ioi a, f t) = fun a ↦ ∫ t, (Ioi a).indicator f t from
    funext fun a ↦ (integral_indicator measurableSet_Ioi).symm]
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (l := atTop) (F := fun a t ↦ (Ioi a).indicator f t) (f := fun _ ↦ (0 : ℝ))
    (Eventually.of_forall fun _ ↦
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hint.aestronglyMeasurable.restrict)
    (Eventually.of_forall fun a ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Ioi a <;> simp [ht])
    hint.norm (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' <|
      (eventually_ge_atTop t).mono fun _ ha ↦ (indicator_of_notMem (not_lt.mpr ha) f).symm)

/-- Every Lebesgue-integrable long-tailed function `f ∈ ℒ` vanishes at `+∞`. -/
theorem IsLongTailedFn.tendsto_zero_of_integrable (hf : IsLongTailedFn f)
    (hint : Integrable f volume) :
    Tendsto f atTop (𝓝 0) := by
  have htail : Tendsto (fun x : ℝ ↦ 2 * ∫ t in Ioi (x - 1), f t) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg, mul_zero] using
      ((tendsto_setIntegral_Ioi_zero hint).comp
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall hf.nonneg) ?_
  filter_upwards [hf.eventually_pos,
    hf.uniform_on_Icc zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)] with x hfx_pos hunif
  have hint_icc : (1 / 2 : ℝ) * f x ≤ ∫ t in Icc (x - 1) x, f t := by
    rw [show (1 / 2 : ℝ) * f x = ∫ _t in Icc (x - 1) x, (1 / 2 : ℝ) * f x by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
        show x - (x - 1) = 1 by ring, max_eq_left zero_le_one, one_mul]]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint.integrableOn measurableSet_Icc fun t ht ↦ ?_
    have hrat := (abs_le.mp (hunif (x - t) (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩))).1
    rw [sub_sub_cancel] at hrat; exact (le_div_iff₀ hfx_pos).mp (by linarith)
  have hsub : ∫ t in Icc (x - 1) x, f t ≤ ∫ t in Ioi (x - 1), f t := by
    rw [integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall hf.nonneg)
      (Eventually.of_forall fun _ ht ↦ ht.1)
  linarith

/-- Every long-tailed probability density `f ∈ ℒ` vanishes at `+∞`. -/
theorem IsLongTailedFn.tendsto_zero_of_isProbDensity (hf : IsLongTailedFn f)
    (hf_d : IsProbDensity f) :
    Tendsto f atTop (𝓝 0) :=
  hf.tendsto_zero_of_integrable hf_d.integrable

/-- Every long-tailed probability density `f ∈ ℒ` is eventually bounded above by a positive
constant. -/
theorem IsLongTailedFn.bounded_eventually (hf : IsLongTailedFn f) (hf_d : IsProbDensity f) :
    ∃ M > 0, ∀ᶠ x in atTop, f x ≤ M :=
  ⟨1, zero_lt_one, ((hf.tendsto_zero_of_isProbDensity hf_d).eventually
    (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le⟩

/-- If two probability densities `f, g` are eventually bounded above near `+∞`, then the convolution
integrand `y ↦ f (x - y) * g y` is Lebesgue integrable for all sufficiently large `x`. -/
theorem eventually_integrable_convolution_integrand_of_bdd
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hf_bdd : ∃ M, ∀ᶠ x in atTop, f x ≤ M) (hg_bdd : ∃ M, ∀ᶠ x in atTop, g x ≤ M) :
    ∀ᶠ x in atTop, Integrable (fun y ↦ f (x - y) * g y) volume := by
  obtain ⟨Mf, hMf⟩ := hf_bdd; obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hMf
  obtain ⟨Mg, hMg⟩ := hg_bdd; obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hMg
  refine eventually_atTop.mpr ⟨x₀ + y₀, fun x hx ↦ ?_⟩
  refine ((hg.integrable.const_mul (max Mf 0)).add
    ((hf.integrable.comp_sub_left x).const_mul (max Mg 0))).mono'
    (((hf.measurable.comp (measurable_const.sub measurable_id)).mul
      hg.measurable).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg (x - y)) (hg.nonneg y))]
  dsimp only [Pi.add_apply]
  by_cases hy : y ≤ x - x₀
  · linarith [mul_le_mul_of_nonneg_right ((hx₀ (x - y) (by linarith)).trans (le_max_left Mf 0))
      (hg.nonneg y), mul_nonneg (le_max_right Mg 0) (hf.nonneg (x - y))]
  · linarith [mul_le_mul_of_nonneg_left ((hy₀ y (by linarith)).trans (le_max_left Mg 0))
      (hf.nonneg (x - y)), mul_nonneg (le_max_right Mf 0) (hg.nonneg y)]

/-- For two long-tailed probability densities `f, g ∈ ℒ`, the convolution integrand
`y ↦ f (x - y) * g y` is Lebesgue integrable for all sufficiently large `x`. -/
theorem eventually_integrable_convolution_integrand (hf_d : IsProbDensity f)
    (hg_d : IsProbDensity g) (hf : IsLongTailedFn f) (hg : IsLongTailedFn g) :
    ∀ᶠ x in atTop, Integrable (fun y ↦ f (x - y) * g y) volume := by
  obtain ⟨Mf, _, hMf⟩ := hf.bounded_eventually hf_d
  obtain ⟨Mg, _, hMg⟩ := hg.bounded_eventually hg_d
  exact eventually_integrable_convolution_integrand_of_bdd hf_d hg_d ⟨Mf, hMf⟩ ⟨Mg, hMg⟩

private lemma abs_add_ratio_sub_one_le {a b c d ε : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h1 : |a / c - 1| ≤ ε) (h2 : |b / d - 1| ≤ ε) :
    |(a + b) / (c + d) - 1| ≤ ε := by
  have ha1 : (1 - ε) * c ≤ a := (le_div_iff₀ hc).mp (by linarith [(abs_le.mp h1).1])
  have ha2 : a ≤ (1 + ε) * c := (div_le_iff₀ hc).mp (by linarith [(abs_le.mp h1).2])
  have hb1 : (1 - ε) * d ≤ b := (le_div_iff₀ hd).mp (by linarith [(abs_le.mp h2).1])
  have hb2 : b ≤ (1 + ε) * d := (div_le_iff₀ hd).mp (by linarith [(abs_le.mp h2).2])
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr ((div_le_iff₀ (add_pos hc hd)).mpr (by linarith)),
     sub_le_comm.mp ((le_div_iff₀ (add_pos hc hd)).mpr (by linarith))⟩

/-- The long-tailed class `ℒ` is closed under pointwise addition. -/
theorem IsLongTailedFn.add (hf : IsLongTailedFn f) (hg : IsLongTailedFn g) :
    IsLongTailedFn (fun x ↦ f x + g x) := by
  rw [isLongTailedFn_iff]
  refine ⟨hf.measurable.add hg.measurable, fun x ↦ add_nonneg (hf.nonneg x) (hg.nonneg x),
    fun y ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hf.eventually_pos.and hg.eventually_pos).and
    ((((isLongTailedFn_iff.mp hf).2.2 y).eventually
      (Metric.closedBall_mem_nhds 1 (half_pos hε))).and
      (((isLongTailedFn_iff.mp hg).2.2 y).eventually
        (Metric.closedBall_mem_nhds 1 (half_pos hε)))))
  refine ⟨M, fun x hx ↦ ?_⟩
  rcases hM x hx with ⟨⟨hfx, hgx⟩, ⟨hfx_b, hgx_b⟩⟩
  rw [Real.dist_eq] at hfx_b hgx_b ⊢
  exact (abs_add_ratio_sub_one_le hfx hgx hfx_b hgx_b).trans_lt (half_lt_self hε)

/-- The long-tailed class `ℒ` is closed under strict convex combinations `p * f + (1 - p) * g` for
`p ∈ (0, 1)`. -/
theorem IsLongTailedFn.convex_comb (hf : IsLongTailedFn f) (hg : IsLongTailedFn g)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsLongTailedFn (fun x ↦ p * f x + (1 - p) * g x) :=
  (hf.const_mul hp.1).add (hg.const_mul (sub_pos.mpr hp.2))

/-- Pointwise addition of nonnegative `α`-insensitive functions is `α`-insensitive. -/
theorem IsInsensitive.add (hf : IsInsensitive f α) (hg : IsInsensitive g α)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    IsInsensitive (fun x ↦ f x + g x) α := by
  refine isInsensitive_iff.mpr ⟨hf.tendsto_atTop, hf.eventually_lt_half, fun ε hε ↦ ?_⟩
  filter_upwards [hf.eventually_ne_zero, hg.eventually_ne_zero,
    hf.eventually_abs_sub_le hε, hg.eventually_abs_sub_le hε] with x hfx hgx hfx_b hgx_b y hy
  exact abs_add_ratio_sub_one_le ((hf_nn x).lt_of_ne' hfx) ((hg_nn x).lt_of_ne' hgx)
    (hfx_b y hy) (hgx_b y hy)

/-- Strict convex combinations of nonnegative `α`-insensitive functions are `α`-insensitive. -/
theorem IsInsensitive.convex_comb (hf : IsInsensitive f α) (hg : IsInsensitive g α)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsInsensitive (fun x ↦ p * f x + (1 - p) * g x) α :=
  (hf.const_mul hp.1).add (hg.const_mul (sub_pos.mpr hp.2))
    (fun x ↦ mul_nonneg hp.1.le (hf_nn x))
    (fun x ↦ mul_nonneg (sub_nonneg.mpr hp.2.le) (hg_nn x))

end DecayAndClosure

/-! ### 3. Insensitivity Integral Limits, Lower Convolution Bounds, and $\mathcal{L}$ Closure -/

section ConvolutionBoundsAndClosure

variable {f g α : ℝ → ℝ}

private lemma tendsto_setIntegral_Icc_neg_self (hg : IsProbDensity g) :
    Tendsto (fun M : ℝ ↦ ∫ y in Icc (-M) M, g y) atTop (𝓝 1) := by
  rw [show (fun M : ℝ ↦ ∫ y in Icc (-M) M, g y) = fun M ↦ ∫ y, (Icc (-M) M).indicator g y from
    funext fun M ↦ (integral_indicator measurableSet_Icc).symm, ← hg.integral_eq_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
    (l := atTop) (F := fun M y ↦ (Icc (-M) M).indicator g y) (f := g)
    (Eventually.of_forall fun _ ↦
      (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        hg.integrable.aestronglyMeasurable.restrict)
    (Eventually.of_forall fun M ↦ Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ Icc (-M) M <;> simp [hy])
    hg.integrable.norm (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' <|
      (eventually_ge_atTop |y|).mono fun _ hM ↦ (indicator_of_mem (abs_le.mp hM) g).symm)

/-- For any probability density `g` and measurable nonnegative `α`-insensitive function `f`,
`(∫ y in Icc (-α x) (α x), f (x - y) * g y) / f x → 1` as `x → ∞`. -/
theorem tendsto_setIntegral_Icc_insensitive (hg : IsProbDensity g)
    (hf_ins : IsInsensitive f α) (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    Tendsto (fun x ↦ (∫ y in Icc (-α x) (α x), f (x - y) * g y) / f x) atTop (𝓝 1) := by
  have hg_lim := (tendsto_setIntegral_Icc_neg_self hg).comp hf_ins.tendsto_atTop
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := min (ε / 3) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_eps : η ≤ ε / 3 := min_le_left _ _; have hη_half : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hf_ins.eventually_ne_zero.and
    (hf_ins.eventually_abs_sub_le hη_pos)).and (hg_lim.eventually (Metric.ball_mem_nhds 1 hη_pos)))
  refine ⟨M, fun x hx ↦ ?_⟩
  rcases hM x hx with ⟨⟨hfx_ne, hfx_ins⟩, hgx_ball⟩
  have hfx_pos : 0 < f x := (hf_nn x).lt_of_ne' hfx_ne
  dsimp only [Function.comp_def] at hgx_ball; rw [Real.dist_eq] at hgx_ball
  have hgx_p := abs_lt.mp hgx_ball
  have hpt : ∀ y ∈ Icc (-α x) (α x),
      (1 - η) * f x * g y ≤ f (x - y) * g y ∧ f (x - y) * g y ≤ (1 + η) * f x * g y := fun y hy ↦ by
    have hp := abs_le.mp (hfx_ins y (abs_le.mpr hy))
    exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ hfx_pos).mp (by linarith)) (hg.nonneg y),
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hfx_pos).mp (by linarith)) (hg.nonneg y)⟩
  have hfg_int : IntegrableOn (fun y ↦ f (x - y) * g y) (Icc (-α x) (α x)) volume := by
    refine (hg.integrable.const_mul ((1 + η) * f x)).integrableOn.mono'
      (((hf_meas.comp (measurable_const.sub measurable_id)).mul hg.measurable).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) (hg.nonneg _))]; exact (hpt y hy).2
  have hlo : (1 - η) * (∫ y in Icc (-α x) (α x), g y) ≤
      (∫ y in Icc (-α x) (α x), f (x - y) * g y) / f x := by
    rw [le_div_iff₀ hfx_pos]
    have h1 := setIntegral_mono_on (hg.integrable.const_mul _).integrableOn hfg_int
      measurableSet_Icc fun y hy ↦ (hpt y hy).1
    rw [integral_const_mul] at h1; linarith
  have hhi : (∫ y in Icc (-α x) (α x), f (x - y) * g y) / f x ≤
      (1 + η) * (∫ y in Icc (-α x) (α x), g y) := by
    rw [div_le_iff₀ hfx_pos]
    have h1 := setIntegral_mono_on hfg_int (hg.integrable.const_mul _).integrableOn
      measurableSet_Icc fun y hy ↦ (hpt y hy).2
    rw [integral_const_mul] at h1; linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith

/-- For a positive-half probability density `g` and measurable nonnegative `α`-insensitive `f`,
`(∫ y in Icc 0 (α x), f (x - y) * g y) / f x → 1` as `x → ∞`. -/
theorem tendsto_setIntegral_Icc_nonneg_insensitive (hg : IsPosProbDensity g)
    (hf_ins : IsInsensitive f α) (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    Tendsto (fun x ↦ (∫ y in Icc 0 (α x), f (x - y) * g y) / f x) atTop (𝓝 1) := by
  refine (tendsto_setIntegral_Icc_insensitive hg.isProbDensity hf_ins hf_meas hf_nn).congr' ?_
  filter_upwards [hf_ins.eventually_pos_alpha] with x hα_pos
  congr 1; rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  congr 1 with y; simp only [indicator_apply, mem_Icc]
  split_ifs with h1 h2 h2
  · rfl
  · exact mul_eq_zero_of_right _ (hg.eq_zero_of_neg
      (not_le.mp ((not_and_or.mp h2).resolve_right (not_not.mpr h1.2))))
  · exfalso; exact h1 ⟨by linarith [h2.1], h2.2⟩
  · rfl

private lemma eventually_inv_le_of_eventually_ge {u v : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ᶠ x in atTop, 0 < u x) (hlow : ∀ᶠ x in atTop, 1 - ε / (1 + ε) ≤ v x / u x) :
    ∀ᶠ x in atTop, u x / v x ≤ 1 + ε := by
  have h1m : 1 - ε / (1 + ε) = (1 + ε)⁻¹ := by field_simp; ring
  filter_upwards [hu, hlow] with x hux hx
  rw [h1m] at hx; have h1 : (1 + ε)⁻¹ * u x ≤ v x := (le_div_iff₀ hux).mp hx
  rw [div_le_iff₀ ((mul_pos (by positivity) hux).trans_le h1)]
  calc u x = (1 + ε) * ((1 + ε)⁻¹ * u x) := by field_simp
    _ ≤ (1 + ε) * v x := by gcongr

/-- Universal lower convolution bound for a long-tailed function `f ∈ ℒ` convolved with a
probability density `g` under eventual integrability of the convolution integrand:
`liminf (f ⋆ g) x / f x ≥ 1`. -/
theorem eventually_le_convolution_div_left (hf : IsLongTailedFn f) (hg : IsProbDensity g)
    (hint : ∀ᶠ x in atTop, Integrable (fun y ↦ f (x - y) * g y) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, 1 - ε ≤ (f ⋆ g) x / f x := by
  obtain ⟨α, hα⟩ := hf.exists_isInsensitive
  have hlim := tendsto_setIntegral_Icc_insensitive hg hα hf.measurable hf.nonneg
  filter_upwards [hf.eventually_pos, hint,
    hlim.eventually (Ioi_mem_nhds (sub_lt_self 1 hε))] with x hfx hx_int hlow
  have hle : ∫ y in Icc (-α x) (α x), f (x - y) * g y ≤ (f ⋆ g) x := by
    rw [convolution_eq_integral_sub]
    exact setIntegral_le_integral hx_int
      (Eventually.of_forall fun y ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _))
  exact hlow.le.trans (div_le_div_of_nonneg_right hle hfx.le)

/-- Reciprocal form of `eventually_le_convolution_div_left`: eventually `f x / (f ⋆ g) x ≤ 1 + ε`.
-/
theorem eventually_div_convolution_le_left (hf : IsLongTailedFn f) (hg : IsProbDensity g)
    (hint : ∀ᶠ x in atTop, Integrable (fun y ↦ f (x - y) * g y) volume) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, f x / (f ⋆ g) x ≤ 1 + ε :=
  eventually_inv_le_of_eventually_ge hε hf.eventually_pos
    (eventually_le_convolution_div_left hf hg hint (by positivity))

/-- **Universal lower convolution bound for two long-tailed densities on $\mathbb{R}$**: for any
`f, g ∈ ℒ` probability densities and `ε > 0`, eventually `1 - ε ≤ (f ⋆ g) x / (f x + g x)`. -/
theorem eventually_le_convolution_div_add (hf_d : IsProbDensity f) (hg_d : IsProbDensity g)
    (hf : IsLongTailedFn f) (hg : IsLongTailedFn g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, 1 - ε ≤ (f ⋆ g) x / (f x + g x) := by
  obtain ⟨α, hαf, hαg⟩ := hf.exists_common_isInsensitive hg
  have hlim_f := tendsto_setIntegral_Icc_insensitive hg_d hαf hf.measurable hf.nonneg
  have hlim_g := tendsto_setIntegral_Icc_insensitive hf_d hαg hg.measurable hg.nonneg
  filter_upwards [hf.eventually_pos, hg.eventually_pos, hαf.eventually_lt_half,
    eventually_integrable_convolution_integrand hf_d hg_d hf hg,
    hlim_f.eventually (Ioi_mem_nhds (sub_lt_self 1 hε)),
    hlim_g.eventually (Ioi_mem_nhds (sub_lt_self 1 hε))] with
      x hfx hgx hhalf hx_int hlow_f hlow_g
  let A : Set ℝ := Icc (-α x) (α x); let B : Set ℝ := Icc (x - α x) (x + α x)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun y hyA hyB ↦ by linarith [hyA.2, hyB.1]
  have hsum_le : (∫ y in A, f (x - y) * g y) + (∫ y in B, f (x - y) * g y) ≤ (f ⋆ g) x := by
    rw [← setIntegral_union hdisj measurableSet_Icc hx_int.integrableOn hx_int.integrableOn,
      convolution_eq_integral_sub]
    exact setIntegral_le_integral hx_int
      (Eventually.of_forall fun y ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _))
  have hB_eq : ∫ y in B, f (x - y) * g y = ∫ t in A, g (x - t) * f t := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_sub_left_eq_self (fun y ↦ B.indicator (fun y ↦ f (x - y) * g y) y) volume x]
    congr 1 with t; dsimp only [A, B]; simp only [indicator_apply, mem_Icc]
    split_ifs with h1 h2 h2
    · rw [sub_sub_cancel, mul_comm]
    · exfalso; exact h2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · exfalso; exact h1 ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · rfl
  rw [le_div_iff₀ (add_pos hfx hgx)]
  linarith [(le_div_iff₀ hfx).mp hlow_f.le, hB_eq, (le_div_iff₀ hgx).mp hlow_g.le]

/-- Reciprocal form of `eventually_le_convolution_div_add`: for `f, g ∈ ℒ` probability densities
and `ε > 0`, eventually `(f x + g x) / (f ⋆ g) x ≤ 1 + ε`. -/
theorem eventually_add_div_convolution_le (hf_d : IsProbDensity f) (hg_d : IsProbDensity g)
    (hf : IsLongTailedFn f) (hg : IsLongTailedFn g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, (f x + g x) / (f ⋆ g) x ≤ 1 + ε :=
  eventually_inv_le_of_eventually_ge hε
    (hf.eventually_pos.and hg.eventually_pos |>.mono fun _ h ↦ add_pos h.1 h.2)
    (eventually_le_convolution_div_add hf_d hg_d hf hg (by positivity))

private lemma setIntegral_split_Iic_Ioi {φ : ℝ → ℝ} (hφ : Integrable φ volume) (a : ℝ) :
    ∫ t, φ t = (∫ t in Iic a, φ t) + (∫ t in Ioi a, φ t) := by
  have hdisj : Disjoint (Iic a) (Ioi a) := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2
  rw [← setIntegral_union hdisj measurableSet_Ioi hφ.integrableOn hφ.integrableOn,
    Iic_union_Ioi, setIntegral_univ]

private lemma setIntegral_Ioi_mono_of_pointwise (φ ψ : ℝ → ℝ) (a c : ℝ)
    (hφ_meas : Measurable φ) (hφ_nn : ∀ s, 0 ≤ φ s) (hψ : Integrable ψ volume)
    (hpt : ∀ s ∈ Ioi a, φ s ≤ c * ψ s) :
    ∫ s in Ioi a, φ s ≤ c * ∫ s in Ioi a, ψ s := by
  have hφ_int : IntegrableOn φ (Ioi a) volume := by
    refine (hψ.const_mul c).integrableOn.mono' hφ_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (hφ_nn s)]; exact hpt s hs
  rw [← integral_const_mul]
  exact setIntegral_mono_on hφ_int (hψ.const_mul c).integrableOn measurableSet_Ioi hpt

private lemma eventually_integrable_convolution_shift (hf : IsLongTailedFn f)
    (hg : IsLongTailedFn g) (hf_d : IsProbDensity f) (hg_d : IsProbDensity g) (y : ℝ) :
    ∀ᶠ x in atTop, Integrable (fun t ↦ f (x - y - t) * g t) volume :=
  ((tendsto_atTop_add_const_right atTop (-y) tendsto_id).eventually
    (eventually_integrable_convolution_integrand hf_d hg_d hf hg)).mono fun _ hx ↦ by
      simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using hx

private lemma convolution_shift_le_mul (hf : IsLongTailedFn f) (hg : IsLongTailedFn g)
    (hf_d : IsProbDensity f) (hg_d : IsProbDensity g) {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) :
    ∀ᶠ x in atTop, (f ⋆ g) (x - y) ≤ (1 + ε) * (f ⋆ g) x := by
  obtain ⟨Mf, hMf⟩ := eventually_atTop.mp <|
    (hf.eventually_pos.and (((isLongTailedFn_iff.mp hf).2.2 y).eventually
      (Iio_mem_nhds (lt_add_of_pos_right 1 hε)))).mono fun w hw ↦ (div_le_iff₀ hw.1).mp hw.2.le
  obtain ⟨Mg, hMg⟩ := eventually_atTop.mp <|
    (hg.eventually_pos.and (((isLongTailedFn_iff.mp hg).2.2 y).eventually
      (Iio_mem_nhds (lt_add_of_pos_right 1 hε)))).mono fun w hw ↦ (div_le_iff₀ hw.1).mp hw.2.le
  filter_upwards [eventually_ge_atTop (2 * max Mf Mg),
    eventually_integrable_convolution_integrand hf_d hg_d hf hg,
    eventually_integrable_convolution_shift hf hg hf_d hg_d y] with x hx hx_int hxy_int
  have hx_f : Mf ≤ x / 2 := by linarith [le_max_left Mf Mg]
  have hx_g : Mg ≤ x / 2 := by linarith [le_max_right Mf Mg]
  rw [convolution_eq_integral_sub f g (x - y), convolution_eq_integral_sub f g x,
    setIntegral_split_Iic_Ioi hxy_int (x / 2), setIntegral_split_Iic_Ioi hx_int (x / 2), mul_add]
  have h1 : ∫ t in Iic (x / 2), f (x - y - t) * g t ≤
      (1 + ε) * ∫ t in Iic (x / 2), f (x - t) * g t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hxy_int.integrableOn (hx_int.const_mul _).integrableOn
      measurableSet_Iic fun t ht ↦ ?_
    have hsub := hMf (x - t) (by linarith [mem_Iic.mp ht])
    rw [show x - t - y = x - y - t by ring] at hsub
    linarith [mul_le_mul_of_nonneg_right hsub (hg.nonneg t)]
  have h2_sub : ∫ t in Ioi (x / 2), f (x - y - t) * g t =
      ∫ s in Ioi (x / 2 + y), f (x - s) * g (s - y) := by
    have h := setIntegral_Ioi_shift_sub (fun t ↦ f (x - y - t) * g t) (x / 2 + y) y
    simp only [add_sub_cancel_right] at h
    rw [← h]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [show x - y - (s - y) = x - s by ring]
  have h2 : ∫ t in Ioi (x / 2), f (x - y - t) * g t ≤
      (1 + ε) * ∫ s in Ioi (x / 2), f (x - s) * g s := by
    rw [h2_sub]
    refine (setIntegral_Ioi_mono_of_pointwise (fun s ↦ f (x - s) * g (s - y))
      (fun s ↦ f (x - s) * g s) (x / 2 + y) (1 + ε)
      ((hf.measurable.comp (measurable_const.sub measurable_id)).mul
        (hg.measurable.comp (measurable_id.sub_const y)))
      (fun _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _)) hx_int fun s hs ↦ by
        linarith [mul_le_mul_of_nonneg_left (hMg s (by linarith [mem_Ioi.mp hs]))
          (hf.nonneg (x - s))]).trans
      (mul_le_mul_of_nonneg_left (setIntegral_mono_set hx_int.integrableOn
        (Eventually.of_forall fun _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _))
        (Eventually.of_forall fun s hs ↦ show x / 2 < s by linarith [mem_Ioi.mp hs]))
        (by positivity))
  exact add_le_add h1 h2

private lemma convolution_strip_le_div (hf : IsLongTailedFn f) (hg : IsLongTailedFn g)
    (hf_d : IsProbDensity f) (hg_d : IsProbDensity g) {y : ℝ} (hy : 0 < y) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ x in atTop, ∫ t in Ioc (x / 2) (x / 2 + y), f (x - t) * g t ≤ (4 / (N : ℝ)) * (f ⋆ g) x := by
  obtain ⟨Mf', hMf'⟩ := eventually_atTop.mp
    (hf.uniform_on_Icc (mul_nonneg (Nat.cast_nonneg N) hy.le) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨Mg', hMg'⟩ := eventually_atTop.mp
    (hg.uniform_on_Icc (mul_nonneg (Nat.cast_nonneg N) hy.le) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨Xf, hXf⟩ := eventually_atTop.mp hf.eventually_pos
  obtain ⟨Xg, hXg⟩ := eventually_atTop.mp hg.eventually_pos
  let B : ℝ := max (max Mf' Mg') (max Xf Xg)
  filter_upwards [eventually_ge_atTop (2 * (B + y)),
    eventually_integrable_convolution_integrand hf_d hg_d hf hg] with x hx hx_int
  have hB : B ≤ x / 2 - y := by linarith
  have hx_Mf' : Mf' ≤ x / 2 - y := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hx_Xf : Xf ≤ x / 2 - y := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hx_Mg' : Mg' ≤ x / 2 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans hB).trans (by linarith)
  have hx_Xg : Xg ≤ x / 2 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hB).trans (by linarith)
  let S : ℝ := ∫ t in Ioc (x / 2) (x / 2 + y), f (x - t) * g t
  let J : ℕ → Set ℝ := fun k ↦ Ioc (x / 2 + (k : ℝ) * y) (x / 2 + ((k + 1 : ℕ) : ℝ) * y)
  have hJ_lb : ∀ k ∈ Finset.range N, (1 / 4 : ℝ) * S ≤ ∫ s in J k, f (x - s) * g s := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
    rw [show J k = Ioc (x / 2 + (k : ℝ) * y) (x / 2 + y + (k : ℝ) * y) by
        simp only [J, Nat.cast_add, Nat.cast_one]; congr 1; ring,
      ← setIntegral_Ioc_shift_add (fun s ↦ f (x - s) * g s) (x / 2) (x / 2 + y),
      show (1 / 4 : ℝ) * S = ∫ t in Ioc (x / 2) (x / 2 + y), (1 / 4 : ℝ) * (f (x - t) * g t) by
        simp only [S, integral_const_mul]]
    refine setIntegral_mono_on (hx_int.const_mul _).integrableOn
      (hx_int.comp_add_right ((k : ℝ) * y)).integrableOn measurableSet_Ioc fun t ht ↦ ?_
    have hky_le : |(k : ℝ) * y| ≤ (N : ℝ) * y := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hy.le)]; gcongr
    have hf_step : (1 / 2 : ℝ) * f (x - t) ≤ f (x - (t + (k : ℝ) * y)) := by
      rw [show x - (t + (k : ℝ) * y) = (x - t) - (k : ℝ) * y by ring]
      exact (le_div_iff₀ (hXf (x - t) (by linarith [ht.2]))).mp
        (by linarith [(abs_le.mp (hMf' (x - t) (by linarith [ht.2]) ((k : ℝ) * y) hky_le)).1])
    have hg_step : (1 / 2 : ℝ) * g t ≤ g (t + (k : ℝ) * y) := by
      have hrat := (abs_le.mp (hMg' t (by linarith [ht.1]) (-((k : ℝ) * y)) (by rwa [abs_neg]))).1
      rw [sub_neg_eq_add] at hrat; exact (le_div_iff₀ (hXg t (by linarith [ht.1]))).mp (by linarith)
    linarith [mul_le_mul hf_step hg_step (mul_nonneg (by norm_num) (hg.nonneg t)) (hf.nonneg _)]
  have hJ_disj : Set.PairwiseDisjoint (↑(Finset.range N)) J := fun j _ k _ hjk ↦
    Set.disjoint_left.mpr fun s hsj hsk ↦ by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have : ((j + 1 : ℕ) : ℝ) * y ≤ (k : ℝ) * y := by gcongr; exact_mod_cast hlt
        linarith [hsj.2, hsk.1]
      · have : ((k + 1 : ℕ) : ℝ) * y ≤ (j : ℝ) * y := by gcongr; exact_mod_cast hgt
        linarith [hsj.1, hsk.2]
  have hsum : ((N : ℝ) / 4) * S ≤ (f ⋆ g) x := by
    calc ((N : ℝ) / 4) * S = ∑ _k ∈ Finset.range N, (1 / 4 : ℝ) * S := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ k ∈ Finset.range N, ∫ s in J k, f (x - s) * g s := Finset.sum_le_sum hJ_lb
      _ = ∫ s in ⋃ k ∈ Finset.range N, J k, f (x - s) * g s :=
          (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc) hJ_disj
            (fun _ _ ↦ hx_int.integrableOn)).symm
      _ ≤ (f ⋆ g) x := by
          rw [convolution_eq_integral_sub]
          exact setIntegral_le_integral hx_int
            (Eventually.of_forall fun _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _))
  calc S = (4 / (N : ℝ)) * (((N : ℝ) / 4) * S) := by field_simp
    _ ≤ (4 / (N : ℝ)) * (f ⋆ g) x := mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma convolution_le_mul_shift (hf : IsLongTailedFn f) (hg : IsLongTailedFn g)
    (hf_d : IsProbDensity f) (hg_d : IsProbDensity g) {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) :
    ∀ᶠ x in atTop, (f ⋆ g) x ≤ (1 + ε) * (f ⋆ g) (x - y) := by
  let η : ℝ := ε / 4; have hη : 0 < η := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 8 (8 * (1 + ε) / ε))
  have hN_r : (0 : ℝ) < (N : ℝ) := lt_trans (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hN_gt
  have h4N_half : 4 / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN_r two_pos]; linarith [(le_max_left 8 (8 * (1 + ε) / ε)).trans_lt hN_gt]
  have h4N_eps : 4 / (N : ℝ) ≤ ε / (2 * (1 + ε)) := by
    have h1 := (div_lt_iff₀ hε).mp ((le_max_right 8 (8 * (1 + ε) / ε)).trans_lt hN_gt)
    rw [div_le_div_iff₀ hN_r (by positivity)]; linarith
  obtain ⟨Mf, hMf⟩ := eventually_atTop.mp <|
    (hf.eventually_pos.and (((isLongTailedFn_iff.mp hf).2.2 y).eventually
      (Ioi_mem_nhds (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hη))))).mono
      fun w ⟨hfw, hrat⟩ ↦ by
        have h1 := (le_div_iff₀ hfw).mp hrat.le
        calc f w = (1 + η) * ((1 + η)⁻¹ * f w) := by field_simp
          _ ≤ (1 + η) * f (w - y) := by gcongr
  obtain ⟨Mg, hMg⟩ := eventually_atTop.mp <|
    (hg.eventually_pos.and ((hg.shift_add y).eventually
      (Iio_mem_nhds (lt_add_of_pos_right 1 hη)))).mono fun w hw ↦ (div_le_iff₀ hw.1).mp hw.2.le
  filter_upwards [eventually_ge_atTop (2 * max Mf Mg),
    eventually_integrable_convolution_integrand hf_d hg_d hf hg,
    eventually_integrable_convolution_shift hf hg hf_d hg_d y,
    convolution_strip_le_div hf hg hf_d hg_d hy (Nat.cast_pos.mp hN_r)] with
      x hx hx_int hxy_int hS_bound
  have hx_Mf : Mf ≤ x / 2 := by linarith [le_max_left Mf Mg]
  have hx_Mg : Mg ≤ x / 2 := by linarith [le_max_right Mf Mg]
  have hsplit3 : (f ⋆ g) x = (∫ t in Iic (x / 2), f (x - t) * g t) +
      (∫ t in Ioc (x / 2) (x / 2 + y), f (x - t) * g t) +
      (∫ t in Ioi (x / 2 + y), f (x - t) * g t) := by
    rw [convolution_eq_integral_sub, setIntegral_split_Iic_Ioi hx_int (x / 2 + y),
      ← Iic_union_Ioc_eq_Iic (by linarith : x / 2 ≤ x / 2 + y),
      setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (mem_Iic.mp h1) (mem_Ioc.mp h2).1)
        measurableSet_Ioc hx_int.integrableOn hx_int.integrableOn]
  have hpart1 : ∫ t in Iic (x / 2), f (x - t) * g t ≤
      (1 + η) * ∫ t in Iic (x / 2), f (x - y - t) * g t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hx_int.integrableOn (hxy_int.const_mul _).integrableOn
      measurableSet_Iic fun t ht ↦ ?_
    have hfw := hMf (x - t) (by linarith [mem_Iic.mp ht])
    rw [show x - t - y = x - y - t by ring] at hfw
    linarith [mul_le_mul_of_nonneg_right hfw (hg.nonneg t)]
  have hpart3 : ∫ t in Ioi (x / 2 + y), f (x - t) * g t ≤
      (1 + η) * ∫ s in Ioi (x / 2), f (x - y - s) * g s := by
    rw [show ∫ t in Ioi (x / 2 + y), f (x - t) * g t =
        ∫ s in Ioi (x / 2), f (x - y - s) * g (s + y) by
      rw [← setIntegral_Ioi_shift_add (fun t ↦ f (x - t) * g t) (x / 2) y]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [show x - (s + y) = x - y - s by ring]]
    exact setIntegral_Ioi_mono_of_pointwise (fun s ↦ f (x - y - s) * g (s + y))
      (fun s ↦ f (x - y - s) * g s) (x / 2) (1 + η)
      ((hf.measurable.comp (measurable_const.sub measurable_id)).mul
        (hg.measurable.comp (measurable_id.add_const y)))
      (fun _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _)) hxy_int fun s hs ↦ by
        linarith [mul_le_mul_of_nonneg_left (hMg s (by linarith [mem_Ioi.mp hs]))
          (hf.nonneg (x - y - s))]
  have hmain : (1 - 4 / (N : ℝ)) * (f ⋆ g) x ≤ (1 + η) * (f ⋆ g) (x - y) := by
    have hconv_shift : (f ⋆ g) (x - y) = (∫ t in Iic (x / 2), f (x - y - t) * g t) +
        (∫ s in Ioi (x / 2), f (x - y - s) * g s) := by
      rw [convolution_eq_integral_sub, setIntegral_split_Iic_Ioi hxy_int (x / 2)]
    rw [hsplit3] at hS_bound ⊢; rw [hconv_shift, mul_add]
    linarith [hpart1, hpart3, hS_bound]
  have hprod : (1 + ε) * (4 / (N : ℝ)) ≤ ε / 2 := by
    calc (1 + ε) * (4 / (N : ℝ)) ≤ (1 + ε) * (ε / (2 * (1 + ε))) := by gcongr
      _ = ε / 2 := by field_simp
  have hcoef : 1 + η ≤ (1 + ε) * (1 - 4 / (N : ℝ)) := by dsimp only [η]; nlinarith
  nlinarith [convolution_nonneg hf.nonneg hg.nonneg (x - y)]

/-- **Convolution closure of $\mathcal{L}$**: if `f` and `g` are long-tailed probability densities
on `ℝ`, then their convolution `f ⋆ g` is also long-tailed (`f ⋆ g ∈ ℒ`). -/
theorem IsLongTailedFn.convolution (hf : IsLongTailedFn f) (hg : IsLongTailedFn g)
    (hf_d : IsProbDensity f) (hg_d : IsProbDensity g) :
    IsLongTailedFn (f ⋆ g) := by
  have hfg_pos : ∀ᶠ x in atTop, 0 < (f ⋆ g) x := by
    filter_upwards [hf.eventually_pos, eventually_le_convolution_div_left hf hg_d
      (eventually_integrable_convolution_integrand hf_d hg_d hf hg) (by norm_num : (0 : ℝ) < 1 / 2)]
      with x hfx hlow
    linarith [(le_div_iff₀ hfx).mp hlow]
  have hpos_shift : ∀ y > 0, Tendsto (fun x ↦ (f ⋆ g) (x - y) / (f ⋆ g) x) atTop (𝓝 1) := by
    intro y hy; rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_eps : δ ≤ ε / 2 := min_le_left _ _; have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((hfg_pos.and (convolution_shift_le_mul hf hg hf_d hg_d hy hδ)).and
        (convolution_le_mul_shift hf hg hf_d hg_d hy hδ))
    refine ⟨M, fun x hx ↦ ?_⟩
    rcases hM x hx with ⟨⟨hpos, hub⟩, hlb⟩
    have hhi : (f ⋆ g) (x - y) / (f ⋆ g) x ≤ 1 + δ := (div_le_iff₀ hpos).mpr hub
    have hlo : (1 + δ)⁻¹ ≤ (f ⋆ g) (x - y) / (f ⋆ g) x := by
      rw [le_div_iff₀ hpos]
      calc (1 + δ)⁻¹ * (f ⋆ g) x ≤ (1 + δ)⁻¹ * ((1 + δ) * (f ⋆ g) (x - y)) := by gcongr
        _ = (f ⋆ g) (x - y) := by field_simp
    have hinv : 1 - δ ≤ (1 + δ)⁻¹ := by rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  rw [isLongTailedFn_iff]
  refine ⟨measurable_convolution hf.measurable hg.measurable,
    convolution_nonneg hf.nonneg hg.nonneg, fun y ↦ ?_⟩
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hcomp := ((hpos_shift (-y) (neg_pos.mpr hy)).comp
      (tendsto_atTop_add_const_right atTop (-y) tendsto_id)).inv₀ one_ne_zero
    rw [inv_one] at hcomp
    refine hcomp.congr' (hfg_pos.mono fun x _ ↦ ?_)
    simp only [Function.comp_def, id_eq, sub_neg_eq_add, inv_div]
    rw [show x + -y + y = x by ring, show x + -y = x - y by ring]
  · exact tendsto_const_nhds.congr' (hfg_pos.mono fun x hpos ↦ by
      dsimp only; rw [sub_zero, div_self hpos.ne'])
  · exact hpos_shift y hy

end ConvolutionBoundsAndClosure

/-! ### 4. Exponential Tilt Equivalences and $\mathcal{L}_\gamma$ Convolution Closure -/

section ExponentialTilt

variable {γ : ℝ} {f g : ℝ → ℝ}

private lemma isLongTailedGamma_const_mul_iff {c : ℝ} (hc : 0 < c) :
    IsLongTailedGamma γ (fun x ↦ c * f x) ↔ IsLongTailedGamma γ f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul hc⟩
  have h2 := h.const_mul (inv_pos.mpr hc)
  rwa [show (fun x ↦ c⁻¹ * (c * f x)) = f from funext fun _ ↦ inv_mul_cancel_left₀ hc.ne' _] at h2

/-- Exponentially tilting a measurable nonnegative function `f` by `e^{-γ x}` lands in `ℒ_γ` if
and only if `f ∈ ℒ`. -/
theorem isLongTailedGamma_exp_neg_mul_iff (hγ : 0 ≤ γ) (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) :
    IsLongTailedGamma γ (fun x ↦ Real.exp (-γ * x) * f x) ↔ IsLongTailedFn f := by
  have hrat : ∀ x y : ℝ,
      (Real.exp (-γ * (x - y)) * f (x - y)) / (Real.exp (-γ * x) * f x) =
        Real.exp (γ * y) * (f (x - y) / f x) := fun x y ↦ by
    rw [mul_div_mul_comm, ← Real.exp_sub, show -γ * (x - y) - -γ * x = γ * y by ring]
  constructor
  · intro h; rw [isLongTailedFn_iff]; refine ⟨hf_meas, hf_nn, fun y ↦ ?_⟩
    have hshift := (h.tendsto_shift y).const_mul (Real.exp (γ * y))⁻¹
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hshift
    exact hshift.congr fun x ↦ by rw [hrat x y, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  · intro hf
    refine isLongTailedGamma_iff.mpr
      ⟨hγ, ((measurable_id.const_mul (-γ)).exp).mul hf_meas,
        fun x ↦ mul_nonneg (Real.exp_pos _).le (hf_nn x), fun y ↦ ?_,
        fun hγ_pos y' _ ε hε ↦ ?_⟩
    · have hshift := ((isLongTailedFn_iff.mp hf).2.2 y).const_mul (Real.exp (γ * y))
      rw [mul_one] at hshift; exact hshift.congr fun x ↦ (hrat x y).symm
    · obtain ⟨x₀, C, hC, hbound⟩ := hf.exists_exp_growth_bound (half_pos hγ_pos)
      let M : ℝ := max 1 ((2 / γ) * Real.log ((C + 1) / ε))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hM_exp : (C + 1) * Real.exp (-(γ / 2) * M) ≤ ε := by
        have h1 : Real.log ((C + 1) / ε) ≤ (γ / 2) * M := by
          have := mul_le_mul_of_nonneg_left (le_max_right 1 ((2 / γ) * Real.log ((C + 1) / ε)))
            (half_pos hγ_pos).le
          rwa [← mul_assoc, show (γ / 2) * (2 / γ) = 1 by field_simp [hγ_pos.ne'], one_mul] at this
        have h2 : -(γ / 2) * M ≤ Real.log (ε / (C + 1)) := by
          rw [Real.log_div (by positivity) hε.ne'] at h1
          rw [Real.log_div hε.ne' (by positivity)]; linarith
        have h3 := Real.exp_le_exp.mpr h2; rw [Real.exp_log (by positivity)] at h3
        calc (C + 1) * Real.exp (-(γ / 2) * M) ≤ (C + 1) * (ε / (C + 1)) := by gcongr
          _ = ε := by field_simp
      obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hf.uniform_on_Icc
        (le_max_of_le_left hM_pos.le) (mul_pos hε (Real.exp_pos _)))
      obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hf.eventually_pos
      refine eventually_atTop.mpr ⟨max x₀ (max x₁ x₂), fun x hx y hy ↦ ?_⟩
      rw [hrat x y]
      by_cases hyM : -M ≤ y
      · have h1 := hx₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx) y
          (abs_le.mpr ⟨by linarith [le_max_left M y'], hy.trans (le_max_right M y')⟩)
        rw [show Real.exp (γ * y) * (f (x - y) / f x) - Real.exp (γ * y) =
            Real.exp (γ * y) * (f (x - y) / f x - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (γ * y) * |f (x - y) / f x - 1|
            ≤ Real.exp (γ * y') * (ε * Real.exp (-(γ * y'))) :=
              mul_le_mul (Real.exp_le_exp.mpr (by gcongr)) h1 (abs_nonneg _) (Real.exp_pos _).le
          _ = ε := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      · push Not at hyM
        have hdiv : f (x - y) / f x ≤ C * Real.exp ((γ / 2) * (-y)) := by
          rw [show x - y = x + (-y) by ring,
            div_le_iff₀ (hx₂ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx))]
          exact (hbound x ((le_max_left _ _).trans hx) (-y) (by linarith)).1
        have hterm1 : Real.exp (γ * y) * (f (x - y) / f x) ≤ C * Real.exp (-(γ / 2) * M) := by
          calc Real.exp (γ * y) * (f (x - y) / f x)
              ≤ Real.exp (γ * y) * (C * Real.exp ((γ / 2) * (-y))) :=
                mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
            _ = C * Real.exp (-(γ / 2) * (-y)) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            _ ≤ C * Real.exp (-(γ / 2) * M) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le
        have hterm2 : Real.exp (γ * y) ≤ Real.exp (-(γ / 2) * M) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hnn1 : 0 ≤ Real.exp (γ * y) * (f (x - y) / f x) :=
          mul_nonneg (Real.exp_pos _).le (div_nonneg (hf_nn _) (hf_nn _))
        exact abs_le.mpr ⟨by linarith, by linarith [(Real.exp_pos (γ * y)).le]⟩

/-- Upward exponential tilt characterization of `ℒ_γ`: `x ↦ exp (γ * x) * f x` belongs to `ℒ` if
and only if `f ∈ ℒ_γ`. -/
theorem isLongTailedFn_exp_mul_iff (hγ : 0 ≤ γ) (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    IsLongTailedFn (fun x ↦ Real.exp (γ * x) * f x) ↔ IsLongTailedGamma γ f := by
  have h1 := isLongTailedGamma_exp_neg_mul_iff (f := fun x ↦ Real.exp (γ * x) * f x) hγ
    (((measurable_id.const_mul γ).exp).mul hf_meas)
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (hf_nn x))
  rw [show (fun x ↦ Real.exp (-γ * x) * (Real.exp (γ * x) * f x)) = f from funext fun x ↦ by
    rw [← mul_assoc, ← Real.exp_add, show -γ * x + γ * x = 0 by ring, Real.exp_zero, one_mul]] at h1
  exact h1.symm

/-- **Automatic uniformity of $\mathcal{L}_\gamma$**: for Borel measurable nonnegative `f` and
`γ ≥ 0`, pointwise convergence `f (x - y) / f x → exp (γ * y)` for all `y : ℝ` implies
`IsLongTailedGamma γ f` (including uniformity on `(-∞, y']` when `γ > 0`). -/
theorem isLongTailedGamma_of_tendsto_shift (hγ : 0 ≤ γ) (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x)
    (htend : ∀ y : ℝ, Tendsto (fun x ↦ f (x - y) / f x) atTop (𝓝 (Real.exp (γ * y)))) :
    IsLongTailedGamma γ f := by
  rw [← isLongTailedFn_exp_mul_iff hγ hf_meas hf_nn, isLongTailedFn_iff]
  refine ⟨((measurable_id.const_mul γ).exp).mul hf_meas,
    fun x ↦ mul_nonneg (Real.exp_pos _).le (hf_nn x), fun y ↦ ?_⟩
  have hlim := (htend y).const_mul (Real.exp (-(γ * y)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hlim
  exact hlim.congr fun x ↦ by
    rw [mul_div_mul_comm, ← Real.exp_sub, show γ * (x - y) - γ * x = -(γ * y) by ring]

/-- Esscher exponential tilt equivalence for long-tailed classes: `expTilt γ f ∈ ℒ_γ ↔ f ∈ ℒ`. -/
theorem isLongTailedGamma_expTilt_iff (hf : IsProbDensity f) (hγ : 0 ≤ γ)
    (hint : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume) :
    IsLongTailedGamma γ (expTilt γ f) ↔ IsLongTailedFn f := by
  rw [show expTilt γ f = fun x ↦ (expMoment f (-γ))⁻¹ * (Real.exp (-γ * x) * f x) from
      funext fun x ↦ by rw [expTilt_def, div_eq_inv_mul],
    isLongTailedGamma_const_mul_iff (inv_pos.mpr (expMoment_pos_of_isProbDensity hf hint)),
    isLongTailedGamma_exp_neg_mul_iff hγ hf.measurable hf.nonneg]

/-- Inverse Esscher tilt equivalence: `expTilt (-γ) f ∈ ℒ ↔ f ∈ ℒ_γ`. -/
theorem isLongTailedFn_expTilt_neg_iff (hf : IsProbDensity f) (hγ : 0 ≤ γ)
    (hint : Integrable (fun x ↦ Real.exp (γ * x) * f x) volume) :
    IsLongTailedFn (expTilt (-γ) f) ↔ IsLongTailedGamma γ f := by
  rw [show expTilt (-γ) f = fun x ↦ (expMoment f γ)⁻¹ * (Real.exp (γ * x) * f x) from
      funext fun x ↦ by rw [expTilt_def, neg_neg, div_eq_inv_mul],
    isLongTailedFn_def,
    isLongTailedGamma_const_mul_iff (inv_pos.mpr (expMoment_pos_of_isProbDensity hf hint)),
    ← isLongTailedFn_def, isLongTailedFn_exp_mul_iff hγ hf.measurable hf.nonneg]

private lemma integrable_exp_mul_convolution {θ : ℝ}
    (hint_f : Integrable (fun x ↦ Real.exp (θ * x) * f x) volume)
    (hint_g : Integrable (fun x ↦ Real.exp (θ * x) * g x) volume) :
    Integrable (fun x ↦ Real.exp (θ * x) * (f ⋆ g) x) volume := by
  rw [show (fun z ↦ Real.exp (θ * z) * (f ⋆ g) z) =
      ((fun u ↦ Real.exp (θ * u) * f u) ⋆ (fun v ↦ Real.exp (θ * v) * g v)) from funext fun z ↦ by
    rw [convolution_eq_integral_sub, convolution_eq_integral_sub, ← integral_const_mul]
    congr 1 with y
    rw [show Real.exp (θ * z) = Real.exp (θ * (z - y)) * Real.exp (θ * y) by
      rw [← Real.exp_add]; congr 1; ring]; ring]
  exact hint_f.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hint_g

private lemma expTilt_conv_ratio_eq (hf : IsProbDensity f)
    (hint : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume) (x : ℝ) :
    (expTilt γ f ⋆ expTilt γ f) x / (2 * expMoment (expTilt γ f) γ * expTilt γ f x) =
      (f ⋆ f) x / (2 * f x) := by
  have hmom := expMoment_pos_of_isProbDensity hf hint
  have hnum : (expTilt γ f ⋆ expTilt γ f) x =
      (Real.exp (-γ * x) / (expMoment f (-γ)) ^ 2) * (f ⋆ f) x := by
    rw [convolution_eq_integral_sub, convolution_eq_integral_sub, ← integral_const_mul]
    congr 1 with y; simp only [expTilt_def]
    rw [show (Real.exp (-γ * (x - y)) * f (x - y) / expMoment f (-γ)) *
        (Real.exp (-γ * y) * f y / expMoment f (-γ)) =
        (Real.exp (-γ * (x - y)) * Real.exp (-γ * y)) / (expMoment f (-γ)) ^ 2 *
          (f (x - y) * f y) by ring,
      ← Real.exp_add, show -γ * (x - y) + -γ * y = -γ * x by ring]
  have hden : 2 * expMoment (expTilt γ f) γ * expTilt γ f x =
      (Real.exp (-γ * x) / (expMoment f (-γ)) ^ 2) * (2 * f x) := by
    rw [expMoment_expTilt_eq_inv hf, expTilt_def]; field_simp [hmom.ne']
  rw [hnum, hden, mul_div_mul_left _ _ (div_pos (Real.exp_pos _) (sq_pos_of_pos hmom)).ne']

/-- **Esscher exponential tilt equivalence for subexponential densities**:
`expTilt γ f ∈ 𝒮_γ ↔ f ∈ 𝒮`. -/
theorem isSubexpDensityGamma_expTilt_iff (hf : IsProbDensity f) (hγ : 0 ≤ γ)
    (hint : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume) :
    IsSubexpDensityGamma γ (expTilt γ f) ↔ IsSubexpDensity f := by
  rw [isSubexpDensityGamma_iff, isSubexpDensity_iff, isLongTailedGamma_expTilt_iff hf hγ hint]
  simp_rw [expTilt_conv_ratio_eq hf hint]
  exact ⟨fun ⟨_, hlt, _, hconv⟩ ↦ ⟨hf, hlt, hconv⟩, fun ⟨_, hlt, hconv⟩ ↦
    ⟨isProbDensity_expTilt hf hint, hlt, integrable_exp_mul_expTilt hf γ, hconv⟩⟩

/-- Inverse Esscher tilt equivalence: `expTilt (-γ) f ∈ 𝒮 ↔ f ∈ 𝒮_γ`. -/
theorem isSubexpDensity_expTilt_neg_iff (hf : IsProbDensity f) (hγ : 0 ≤ γ)
    (hint : Integrable (fun x ↦ Real.exp (γ * x) * f x) volume) :
    IsSubexpDensity (expTilt (-γ) f) ↔ IsSubexpDensityGamma γ f := by
  have hint' : Integrable (fun x ↦ Real.exp (-(-γ) * x) * f x) volume := by simpa using hint
  have hback : expTilt γ (expTilt (-γ) f) = f := funext fun x ↦ by
    rw [expTilt_def, show expMoment (expTilt (-γ) f) (-γ) = (expMoment f γ)⁻¹ by
      simpa only [neg_neg] using expMoment_expTilt_eq_inv (γ := -γ) hf, expTilt_def, neg_neg]
    field_simp [(expMoment_pos_of_isProbDensity hf hint).ne']
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [← isSubexpDensityGamma_expTilt_iff (isProbDensity_expTilt hf hint') hγ
    (by simpa only [neg_neg] using integrable_exp_mul_expTilt hf (-γ)), hback]

/-- Convolution-tilt equivalence: `expTilt γ f ⋆ expTilt γ g ∈ 𝒮_γ ↔ f ⋆ g ∈ 𝒮`. -/
theorem isSubexpDensityGamma_conv_expTilt_iff (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hγ : 0 ≤ γ) (hint_f : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume)
    (hint_g : Integrable (fun x ↦ Real.exp (-γ * x) * g x) volume) :
    IsSubexpDensityGamma γ (expTilt γ f ⋆ expTilt γ g) ↔ IsSubexpDensity (f ⋆ g) := by
  rw [show expTilt γ f ⋆ expTilt γ g = expTilt γ (f ⋆ g) from
    funext (expTilt_convolution_eq hint_f hint_g)]
  exact isSubexpDensityGamma_expTilt_iff (isProbDensity_convolution hf hg) hγ
    (integrable_exp_mul_convolution hint_f hint_g)

/-- **Convolution closure of $\mathcal{L}_\gamma$**: if `f, g ∈ ℒ_γ` are probability densities with
finite exponential `γ`-moments, then `f ⋆ g ∈ ℒ_γ`. -/
theorem IsLongTailedGamma.convolution (hf : IsLongTailedGamma γ f)
    (hg : IsLongTailedGamma γ g) (hf_d : IsProbDensity f) (hg_d : IsProbDensity g)
    (hint_f : Integrable (fun x ↦ Real.exp (γ * x) * f x) volume)
    (hint_g : Integrable (fun x ↦ Real.exp (γ * x) * g x) volume) :
    IsLongTailedGamma γ (f ⋆ g) := by
  have hint_f' : Integrable (fun x ↦ Real.exp (-(-γ) * x) * f x) volume := by simpa using hint_f
  have hint_g' : Integrable (fun x ↦ Real.exp (-(-γ) * x) * g x) volume := by simpa using hint_g
  have hconv_lt := ((isLongTailedFn_expTilt_neg_iff hf_d hf.gamma_nonneg hint_f).mpr hf).convolution
    ((isLongTailedFn_expTilt_neg_iff hg_d hg.gamma_nonneg hint_g).mpr hg)
    (isProbDensity_expTilt hf_d hint_f') (isProbDensity_expTilt hg_d hint_g')
  rw [show expTilt (-γ) f ⋆ expTilt (-γ) g = expTilt (-γ) (f ⋆ g) from
    funext (expTilt_convolution_eq hint_f' hint_g')] at hconv_lt
  exact (isLongTailedFn_expTilt_neg_iff (isProbDensity_convolution hf_d hg_d) hf.gamma_nonneg
    (integrable_exp_mul_convolution hint_f hint_g)).mp hconv_lt

end ExponentialTilt

/-! ### 5. Density-to-Measure Bridge and Watanabe--Yamamuro Tail Equivalence -/

section DensityToMeasure

variable {γ : ℝ} {f g : ℝ → ℝ}

private lemma tendsto_tail_integral_div_of_tendsto_div {c : ℝ}
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_pos_tail : ∀ x, 0 < ∫ t in Ioi x, f t) (hf_ev_pos : ∀ᶠ t in atTop, 0 < f t)
    (hlim : Tendsto (fun t ↦ g t / f t) atTop (𝓝 c)) :
    Tendsto (fun x ↦ (∫ t in Ioi x, g t) / (∫ t in Ioi x, f t)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hf_ev_pos.and (hlim.eventually (Metric.closedBall_mem_nhds c (half_pos hε))))
  refine ⟨M, fun x hx ↦ ?_⟩
  have hpt : ∀ t ∈ Ioi x, (c - ε / 2) * f t ≤ g t ∧ g t ≤ (c + ε / 2) * f t := fun t ht ↦ by
    obtain ⟨hft, hball⟩ := hM t (hx.trans (mem_Ioi.mp ht).le); rw [Real.dist_eq] at hball
    exact ⟨(le_div_iff₀ hft).mp (by linarith [(abs_le.mp hball).1]),
      (div_le_iff₀ hft).mp (by linarith [(abs_le.mp hball).2])⟩
  have hlo : (c - ε / 2) * ∫ t in Ioi x, f t ≤ ∫ t in Ioi x, g t := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hf_int.const_mul _).integrableOn hg_int.integrableOn
      measurableSet_Ioi fun t ht ↦ (hpt t ht).1
  have hhi : ∫ t in Ioi x, g t ≤ (c + ε / 2) * ∫ t in Ioi x, f t := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hg_int.integrableOn (hf_int.const_mul _).integrableOn
      measurableSet_Ioi fun t ht ↦ (hpt t ht).2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ (hf_pos_tail x)).mpr hlo],
    by linarith [(div_le_iff₀ (hf_pos_tail x)).mpr hhi]⟩

/-- Every probability density `f ∈ ℒ_γ` has strictly positive upper tail probability
`upperTailProb (densityMeasure f) x > 0` for all `x : ℝ`. -/
theorem upperTailProb_densityMeasure_pos_of_isLongTailedGamma (hf_d : IsProbDensity f)
    (hf : IsLongTailedGamma γ f) (x : ℝ) :
    0 < upperTailProb (densityMeasure f) x := by
  rw [upperTailProb_densityMeasure hf_d x]
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hf.eventually_pos
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set hf_d.integrable.integrableOn
    (Eventually.of_forall hf_d.nonneg) (Eventually.of_forall (Ioi_subset_Ioi (le_max_left x x₀))))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_ae (Eventually.of_forall hf_d.nonneg)) hf_d.integrable.integrableOn]
  calc (0 : ℝ≥0∞) < volume (Ioi (max x x₀)) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
    _ ≤ volume (Function.support f ∩ Ioi (max x x₀)) := measure_mono fun t ht ↦
        ⟨(hx₀ t ((le_max_right x x₀).trans (mem_Ioi.mp ht).le)).ne', ht⟩

/-- If `f` is a probability density in `ℒ_γ`, then the upper tail probability
`upperTailProb (densityMeasure f)` also belongs to `ℒ_γ`. -/
theorem IsLongTailedGamma.upperTailProb_densityMeasure (hf : IsLongTailedGamma γ f)
    (hf_d : IsProbDensity f) :
    IsLongTailedGamma γ (upperTailProb (densityMeasure f)) := by
  refine isLongTailedGamma_of_tendsto_shift hf.gamma_nonneg (measurable_upperTailProb _)
    (upperTailProb_nonneg _) fun y ↦ ?_
  rw [show (fun x ↦ upperTailProb (densityMeasure f) (x - y) / upperTailProb (densityMeasure f) x) =
      fun x ↦ (∫ t in Ioi x, f (t - y)) / (∫ t in Ioi x, f t) from funext fun x ↦ by
    rw [PaperLib.ProbabilityTheory.upperTailProb_densityMeasure hf_d (x - y),
      PaperLib.ProbabilityTheory.upperTailProb_densityMeasure hf_d x, setIntegral_Ioi_shift_sub]]
  exact tendsto_tail_integral_div_of_tendsto_div hf_d.integrable (hf_d.integrable.comp_sub_right y)
    (fun x ↦ PaperLib.ProbabilityTheory.upperTailProb_densityMeasure hf_d x ▸
      upperTailProb_densityMeasure_pos_of_isLongTailedGamma hf_d hf x)
    hf.eventually_pos (hf.tendsto_shift y)

/-- Density-to-measure bridge for `γ`-subexponentiality: every `f ∈ 𝒮_γ` induces a
`γ`-subexponential probability measure `densityMeasure f ∈ 𝒮_γ`. -/
theorem IsSubexpDensityGamma.isSubexpMeasureGamma_densityMeasure
    (hf : IsSubexpDensityGamma γ f) :
    IsSubexpMeasureGamma γ (densityMeasure f) := by
  rcases isSubexpDensityGamma_iff.mp hf with ⟨hf_d, hf_lt, hf_exp, hf_conv⟩
  have hc_pos : 0 < 2 * expMoment f γ :=
    mul_pos two_pos (expMoment_pos_of_isProbDensity hf_d hf_exp)
  refine isSubexpMeasureGamma_iff.mpr
    ⟨isProbabilityMeasure_densityMeasure hf_d, hf_lt.upperTailProb_densityMeasure hf_d, ?_, ?_⟩
  · rw [densityMeasure_def, integrable_withDensity_iff hf_d.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hf_exp.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hf_d.nonneg x)])
  · rw [show (fun x ↦ upperTailProb (densityMeasure f ∗ densityMeasure f) x /
        (2 * measureExpMoment (densityMeasure f) γ * upperTailProb (densityMeasure f) x)) =
        fun x ↦ (∫ t in Ioi x, (f ⋆ f) t) / (∫ t in Ioi x, (2 * expMoment f γ) * f t) from
      funext fun x ↦ by
        rw [densityMeasure_conv hf_d hf_d, measureExpMoment_densityMeasure hf_d γ,
          PaperLib.ProbabilityTheory.upperTailProb_densityMeasure
            (isProbDensity_convolution hf_d hf_d) x,
          PaperLib.ProbabilityTheory.upperTailProb_densityMeasure hf_d x, integral_const_mul]]
    exact tendsto_tail_integral_div_of_tendsto_div (hf_d.integrable.const_mul _)
      (isProbDensity_convolution hf_d hf_d).integrable
      (fun x ↦ by
        rw [integral_const_mul, ← PaperLib.ProbabilityTheory.upperTailProb_densityMeasure hf_d x]
        exact mul_pos hc_pos (upperTailProb_densityMeasure_pos_of_isLongTailedGamma hf_d hf_lt x))
      (hf_lt.eventually_pos.mono fun x hx ↦ mul_pos hc_pos hx)
      (by simpa only [mul_assoc] using hf_conv)

/-- Density-to-measure bridge for `𝒮`: every subexponential density `f ∈ 𝒮` induces a
subexponential probability measure `densityMeasure f ∈ 𝒮`. -/
theorem IsSubexpDensity.isSubexpMeasure_densityMeasure (hf : IsSubexpDensity f) :
    IsSubexpMeasure (densityMeasure f) :=
  (isSubexpMeasure_def _).mpr
    (IsSubexpDensityGamma.isSubexpMeasureGamma_densityMeasure ((isSubexpDensity_def f).mp hf))

/-- **Watanabe--Yamamuro tail-to-density asymptotic (`γ > 0`)**: for any probability density
`f ∈ ℒ_γ` with `γ > 0`, `upperTailProb (densityMeasure f) x / f x → γ⁻¹` as `x → ∞`. -/
theorem IsLongTailedGamma.tendsto_upperTailProb_div (hf : IsLongTailedGamma γ f)
    (hf_d : IsProbDensity f) (hγ : 0 < γ) :
    Tendsto (fun x ↦ upperTailProb (densityMeasure f) x / f x) atTop (𝓝 γ⁻¹) := by
  rw [show (fun x ↦ upperTailProb (densityMeasure f) x / f x) =
      fun x ↦ ∫ u in Ioi (0 : ℝ), f (x + u) / f x from funext fun x ↦ by
    rw [PaperLib.ProbabilityTheory.upperTailProb_densityMeasure hf_d x, ← integral_div]
    have h := setIntegral_Ioi_shift_add (fun t ↦ f t / f x) 0 x; rw [zero_add] at h
    rw [← h]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [add_comm]]
  obtain ⟨x₀, C, _, hbound⟩ :=
    ((isLongTailedFn_exp_mul_iff hγ.le hf_d.measurable hf_d.nonneg).mpr hf).exists_exp_growth_bound
      (half_pos hγ)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hf.eventually_pos
  rw [show γ⁻¹ = ∫ u in Ioi (0 : ℝ), Real.exp (-γ * u) by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0, mul_zero, Real.exp_zero, neg_div_neg_eq,
      one_div]]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ C * Real.exp (-(γ / 2) * u))
    (l := atTop) (F := fun x u ↦ f (x + u) / f x) (f := fun u ↦ Real.exp (-γ * u))
    (Eventually.of_forall fun x ↦
      ((hf_d.measurable.comp (measurable_const_add x)).div_const _).aestronglyMeasurable)
    (eventually_atTop.mpr ⟨max x₀ x₁, fun x hx ↦ ?_⟩)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hγ)) 0).const_mul C)
    (Eventually.of_forall fun u ↦ by
      simpa only [sub_neg_eq_add, mul_neg, neg_mul] using hf.tendsto_shift (-u))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (div_nonneg (hf_d.nonneg _) (hf_d.nonneg _)),
    div_le_iff₀ (hx₁ x ((le_max_right _ _).trans hx))]
  have hhu := (hbound x ((le_max_left _ _).trans hx) u (mem_Ioi.mp hu).le).1
  have h1 := mul_le_mul_of_nonneg_left hhu (inv_pos.mpr (Real.exp_pos (γ * (x + u)))).le
  rw [inv_mul_cancel_left₀ (Real.exp_pos _).ne'] at h1
  have hexp_eq : (Real.exp (γ * (x + u)))⁻¹ * (Real.exp ((γ / 2) * u) * Real.exp (γ * x)) =
      Real.exp (-(γ / 2) * u) := by
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc f (x + u) ≤ C * ((Real.exp (γ * (x + u)))⁻¹ *
          (Real.exp ((γ / 2) * u) * Real.exp (γ * x))) * f x := by linarith
    _ = C * Real.exp (-(γ / 2) * u) * f x := by rw [hexp_eq]

/-- **Watanabe--Yamamuro density-measure equivalence (`γ > 0`)**: for a probability density
`f ∈ ℒ_γ` (`γ > 0`) with finite exponential `γ`-moment, `densityMeasure f ∈ 𝒮_γ` if and only if
`f ∈ 𝒮_γ`. -/
theorem isSubexpMeasureGamma_densityMeasure_iff (hf_d : IsProbDensity f) (hγ : 0 < γ)
    (hf_lt : IsLongTailedGamma γ f)
    (hf_exp : Integrable (fun x ↦ Real.exp (γ * x) * f x) volume) :
    IsSubexpMeasureGamma γ (densityMeasure f) ↔ IsSubexpDensityGamma γ f := by
  refine ⟨fun hμ ↦ isSubexpDensityGamma_iff.mpr ⟨hf_d, hf_lt, hf_exp, ?_⟩,
    IsSubexpDensityGamma.isSubexpMeasureGamma_densityMeasure⟩
  have hff_d := isProbDensity_convolution hf_d hf_d
  have hff_lt := hf_lt.convolution hf_lt hf_d hf_d hf_exp hf_exp
  have hμ_conv : Tendsto (fun x ↦ upperTailProb (densityMeasure (f ⋆ f)) x /
      (2 * expMoment f γ * upperTailProb (densityMeasure f) x)) atTop (𝓝 1) := by
    simpa only [densityMeasure_conv hf_d hf_d, measureExpMoment_densityMeasure hf_d γ]
      using (isSubexpMeasureGamma_iff.mp hμ).2.2.2
  have hcomb := (hμ_conv.mul (hf_lt.tendsto_upperTailProb_div hf_d hγ)).mul
    ((hff_lt.tendsto_upperTailProb_div hff_d hγ).inv₀ (inv_ne_zero hγ.ne'))
  rw [one_mul, mul_inv_cancel₀ (inv_ne_zero hγ.ne')] at hcomb
  refine hcomb.congr' ((hf_lt.eventually_pos.and hff_lt.eventually_pos).mono fun x h ↦ ?_)
  have hmom_ne := (expMoment_pos_of_isProbDensity hf_d hf_exp).ne'
  have htf_ne := (upperTailProb_densityMeasure_pos_of_isLongTailedGamma hf_d hf_lt x).ne'
  have htff_ne := (upperTailProb_densityMeasure_pos_of_isLongTailedGamma hff_d hff_lt x).ne'
  field_simp [h.1.ne', h.2.ne', htf_ne, htff_ne, hmom_ne]

end DensityToMeasure

end PaperLib.ProbabilityTheory
