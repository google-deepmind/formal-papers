module

public import PaperLib.Analysis.ODE.TravelingWaveWedge.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Compactness and Critical-Speed Limit for Huang's Traveling-Wave Wedge

This module proves the compactness and critical-speed limit reduction for Huang's four-dimensional
traveling-wave system `ODE.travWave4DField`, reducing existence at the critical wave speed
`4 * d * g (u₁, 0) = c ^ 2` (more generally `4 * d * g (u₁, 0) ≤ c ^ 2`) to existence at strictly
supercritical wave speeds `c' > c`. All proofs use standard Lean axioms only.

## Main results

* `PaperLib.ODE.huangWedgeSlope_strictAnti_left`: strict monotonicity of `ODE.huangWedgeSlope c d`
  in the wave speed `c > 0` for fixed `d > 0`.
* `PaperLib.ODE.huangWedge_X_ge_near_u1_past`: uniform past lower bound `u₁ - ρ ≤ X(t)` for wedge
  trajectories whose `W`-component remains in `[0, η]` for `t ≤ 0`.
* `PaperLib.ODE.huangWedge_exists_W_gt`: escape of the `W`-component of any global positive wedge
  orbit above the threshold `η`.
* `PaperLib.ODE.huangWedge_critical_limit`: compactness and critical-speed limit theorem
  constructing a global wedge trajectory at speed `c` from a family of supercritical orbits at
  speeds `c' > c`.

## References

* W. Huang, *A geometric approach in the study of traveling wave solutions for some classes of
  non-monotone reaction–diffusion systems*, J. Differential Equations **260**(3) (2016),
  2190–2224, doi:10.1016/j.jde.2015.09.060.
* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Set Topology MeasureTheory

noncomputable section

namespace PaperLib.ODE

open _root_.ODE

/-! ### 1. Monotonicity of the Wedge Slope and Coordinate Helpers -/

/-- For fixed `d > 0`, the linear wedge slope `ODE.huangWedgeSlope c d` is strictly decreasing
in the wave speed `c > 0`. -/
theorem huangWedgeSlope_strictAnti_left {d c₁ c₂ : ℝ} (hd : 0 < d) (hc₁ : 0 < c₁)
    (hcc : c₁ < c₂) :
    huangWedgeSlope c₂ d < huangWedgeSlope c₁ d := by
  have hc₂ : 0 < c₂ := hc₁.trans hcc
  have hm₁ : 1 < huangWedgeSlope c₁ d := one_lt_huangWedgeSlope hc₁ hd
  have hm₂ : 1 < huangWedgeSlope c₂ d := one_lt_huangWedgeSlope hc₂ hd
  have heq₁ := huangWedgeSlope_eq hc₁ hd
  have heq₂ := huangWedgeSlope_eq hc₂ hd
  have hc_lt : c₁ ^ 2 / d < c₂ ^ 2 / d := div_lt_div_of_pos_right (by nlinarith) hd
  by_contra hle
  push Not at hle
  have hprod : huangWedgeSlope c₁ d * (huangWedgeSlope c₁ d - 1) ≤
      huangWedgeSlope c₂ d * (huangWedgeSlope c₂ d - 1) := by nlinarith
  have h1 : (c₁ ^ 2 / d) * (huangWedgeSlope c₁ d * (huangWedgeSlope c₁ d - 1)) <
      (c₂ ^ 2 / d) * (huangWedgeSlope c₁ d * (huangWedgeSlope c₁ d - 1)) :=
    mul_lt_mul_of_pos_right hc_lt (by nlinarith)
  have h2 : (c₂ ^ 2 / d) * (huangWedgeSlope c₁ d * (huangWedgeSlope c₁ d - 1)) ≤
      (c₂ ^ 2 / d) * (huangWedgeSlope c₂ d * (huangWedgeSlope c₂ d - 1)) :=
    mul_le_mul_of_nonneg_left hprod (by positivity)
  linarith

private lemma travWave4D_hasDerivAt_X {F₁ F₂ : ℝ → ℝ → ℝ} {c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (travWave4DField F₁ F₂ c d (Φ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t).1 - (Φ t).2.1)) t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t)

private lemma travWave4D_hasDerivAt_Y {F₁ F₂ : ℝ → ℝ → ℝ} {c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (travWave4DField F₁ F₂ c d (Φ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (Φ s).2.1) (F₁ (Φ t).1 (Φ t).2.2.1) t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t))

private lemma travWave4D_hasDerivAt_W {F₁ F₂ : ℝ → ℝ → ℝ} {c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (travWave4DField F₁ F₂ c d (Φ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (Φ s).2.2.1) ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2)) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t)))

private lemma travWave4D_hasDerivAt_Z {F₁ F₂ : ℝ → ℝ → ℝ} {c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (travWave4DField F₁ F₂ c d (Φ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (Φ s).2.2.2) (F₂ (Φ t).1 (Φ t).2.2.1) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t)))

private lemma travWave4D_shift {F₁ F₂ : ℝ → ℝ → ℝ} {c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (travWave4DField F₁ F₂ c d (Φ t)) t) (t₀ : ℝ) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ Φ (s + t₀))
      (travWave4DField F₁ F₂ c d (Φ (t + t₀))) t := fun t ↦ by
  simpa only [Function.comp_def, one_smul] using
    (hΦ (t + t₀)).scomp t ((hasDerivAt_id' t).add_const t₀)

private lemma tendsto_atBot_nhds_iff {f : ℝ → ℝ} {l : ℝ} :
    Tendsto f atBot (𝓝 l) ↔ ∀ ε > 0, ∃ T : ℝ, ∀ t ≤ T, |f t - l| < ε := by
  simp [Metric.tendsto_nhds, eventually_atBot, Real.dist_eq]

/-! ### 2. Uniform `Y`-Bound, Past Lower Bound on `X`, and `W`-Escape -/

private lemma huangWedge_Y_mvt_step {F₁ g : ℝ × ℝ → ℝ} {d c' : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c' d (Φ t)) t) (t : ℝ) :
    ∃ ξ ∈ Ioo t (t + 1), ∃ ζ ∈ Ioo t ξ,
      c' ^ 2 * ((Φ ξ).1 - (Φ ξ).2.1) = (Φ (t + 1)).1 - (Φ t).1 ∧
      (Φ ξ).2.1 - (Φ t).2.1 = F₁ ((Φ ζ).1, (Φ ζ).2.2.1) * (ξ - t) := by
  have hX_d := travWave4D_hasDerivAt_X hΦ
  have hY_d := travWave4D_hasDerivAt_Y hΦ
  have hX_c : Continuous (fun s ↦ (Φ s).1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hX_d s).continuousAt
  have hY_c : Continuous (fun s ↦ (Φ s).2.1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hY_d s).continuousAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (Φ s).1)
    (fun s ↦ c' ^ 2 * ((Φ s).1 - (Φ s).2.1)) (by linarith : t < t + 1)
    hX_c.continuousOn (fun s _ ↦ hX_d s)
  obtain ⟨ζ, hζ, hζ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (Φ s).2.1)
    (fun s ↦ F₁ ((Φ s).1, (Φ s).2.2.1)) hξ.1 hY_c.continuousOn (fun s _ ↦ hY_d s)
  refine ⟨ξ, hξ, ζ, hζ, ?_, ?_⟩
  · have h1 : (t + 1) - t = 1 := by ring
    rwa [h1, div_one] at hξ_eq
  · have hne : ξ - t ≠ 0 := sub_ne_zero.mpr hξ.1.ne'
    field_simp [hne] at hζ_eq
    linarith

private lemma huangWedge_uniform_Y_bound {F₁ g : ℝ × ℝ → ℝ} {d c c' a u₁ M₁ : ℝ}
    (hc : 0 < c) (hcc' : c ≤ c') (ha : 0 ≤ a) (hau : a ≤ u₁) (hM₁ : 0 ≤ M₁)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c' d (Φ t)) t)
    (hX : ∀ t : ℝ, (Φ t).1 ∈ Icc a u₁)
    (hF₁_bdd : ∀ t : ℝ, |F₁ ((Φ t).1, (Φ t).2.2.1)| ≤ M₁) :
    ∀ t : ℝ, |(Φ t).2.1| ≤ u₁ + (u₁ - a) / c ^ 2 + M₁ := fun t ↦ by
  have hc' : 0 < c' := hc.trans_le hcc'
  obtain ⟨ξ, hξ, ζ, _, hX_diff, hY_diff⟩ := huangWedge_Y_mvt_step hΦ t
  have hdiff_le : |(Φ (t + 1)).1 - (Φ t).1| ≤ u₁ - a := by
    rw [abs_le]; constructor <;> linarith [(hX (t + 1)).1, (hX (t + 1)).2, (hX t).1, (hX t).2]
  have hYξ_sub : |(Φ ξ).1 - (Φ ξ).2.1| ≤ (u₁ - a) / c ^ 2 := by
    have hdiv : |(Φ ξ).1 - (Φ ξ).2.1| = |(Φ (t + 1)).1 - (Φ t).1| / c' ^ 2 := by
      rw [← hX_diff, abs_mul, abs_of_pos (sq_pos_of_pos hc')]; field_simp [hc'.ne']
    rw [hdiv]
    exact (div_le_div_of_nonneg_right hdiff_le (sq_nonneg c')).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hau) (sq_pos_of_pos hc) (by nlinarith))
  have hXξ_abs : |(Φ ξ).1| ≤ u₁ := by
    rw [abs_le]; constructor <;> linarith [(hX ξ).1, (hX ξ).2]
  have hY_step : |(Φ ξ).2.1 - (Φ t).2.1| ≤ M₁ := by
    rw [hY_diff, abs_mul, abs_of_pos (sub_pos.mpr hξ.1)]
    calc |F₁ ((Φ ζ).1, (Φ ζ).2.2.1)| * (ξ - t)
        ≤ M₁ * (ξ - t) := mul_le_mul_of_nonneg_right (hF₁_bdd ζ) (sub_nonneg.mpr hξ.1.le)
      _ ≤ M₁ * 1 := mul_le_mul_of_nonneg_left (by linarith [hξ.2]) hM₁
      _ = M₁ := mul_one M₁
  have h1 : |(Φ t).2.1| ≤ |(Φ ξ).2.1 - (Φ t).2.1| + |(Φ ξ).2.1| := by
    have h := abs_sub_le (Φ t).2.1 (Φ ξ).2.1 0
    simpa only [sub_zero, abs_sub_comm (Φ t).2.1 (Φ ξ).2.1] using h
  have h2 : |(Φ ξ).2.1| ≤ |(Φ ξ).1 - (Φ ξ).2.1| + |(Φ ξ).1| := by
    have h := abs_sub_le (Φ ξ).2.1 (Φ ξ).1 0
    simpa only [sub_zero, abs_sub_comm (Φ ξ).2.1 (Φ ξ).1] using h
  linarith

/-- **Past lower bound on `X`**. If a global solution `Φ = (X, Y, W, Z)` of `ODE.travWave4DField`
stays in `X ∈ [a, u₁]` with `|Y| ≤ B₀` and `W(t) ∈ [0, η]` for all `t ≤ 0`, and `F₁ ≥ κ₁ > 0`
on `[a, u₁ - ρ] × [0, η]`, then `X(t) ≥ u₁ - ρ` for all `t ≤ -(2 * B₀ / κ₁ + 1)`. -/
theorem huangWedge_X_ge_near_u1_past {F₁ g : ℝ × ℝ → ℝ} {d c' a u₁ B₀ ρ η κ₁ : ℝ}
    (hc' : 0 < c') (hB₀ : 0 ≤ B₀) (hκ₁ : 0 < κ₁)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c' d (Φ t)) t)
    (hX : ∀ t : ℝ, (Φ t).1 ∈ Icc a u₁)
    (hY : ∀ t : ℝ, |(Φ t).2.1| ≤ B₀)
    (hW_past : ∀ t ≤ (0 : ℝ), (Φ t).2.2.1 ∈ Icc 0 η)
    (hF₁_pos : ∀ X ∈ Icc a (u₁ - ρ), ∀ W ∈ Icc 0 η, κ₁ ≤ F₁ (X, W)) :
    ∀ t ≤ -(2 * B₀ / κ₁ + 1), u₁ - ρ ≤ (Φ t).1 := by
  let T : ℝ := 2 * B₀ / κ₁ + 1
  have hT_pos : 0 < T := by
    have : 0 ≤ 2 * B₀ / κ₁ := div_nonneg (by linarith) hκ₁.le
    dsimp only [T]; linarith
  have hX_d := travWave4D_hasDerivAt_X hΦ
  have hY_d := travWave4D_hasDerivAt_Y hΦ
  have hX_c : Continuous (fun s ↦ (Φ s).1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hX_d s).continuousAt
  have hY_c : Continuous (fun s ↦ (Φ s).2.1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hY_d s).continuousAt
  have hno_stay : ∀ p q : ℝ, p < q → q ≤ 0 → T ≤ q - p → ∃ s ∈ Icc p q, u₁ - ρ ≤ (Φ s).1 := by
    intro p q hpq hq0 hlen
    by_contra hall
    push Not at hall
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (Φ s).2.1)
      (fun s ↦ F₁ ((Φ s).1, (Φ s).2.2.1)) hpq hY_c.continuousOn (fun s _ ↦ hY_d s)
    have hFξ : κ₁ ≤ F₁ ((Φ ξ).1, (Φ ξ).2.2.1) :=
      hF₁_pos _ ⟨(hX ξ).1, (hall ξ ⟨hξ.1.le, hξ.2.le⟩).le⟩ _ (hW_past ξ (hξ.2.le.trans hq0))
    have hdiff : (Φ q).2.1 - (Φ p).2.1 = F₁ ((Φ ξ).1, (Φ ξ).2.2.1) * (q - p) := by
      have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
      field_simp [hne] at hξ_eq; linarith
    have h1 : κ₁ * T ≤ F₁ ((Φ ξ).1, (Φ ξ).2.2.1) * (q - p) :=
      mul_le_mul hFξ hlen hT_pos.le (hκ₁.le.trans hFξ)
    have h2 : κ₁ * T = 2 * B₀ + κ₁ := by dsimp only [T]; field_simp [hκ₁.ne']
    linarith [(abs_le.mp (hY q)).2, (abs_le.mp (hY p)).1]
  intro t₁ ht₁
  by_contra hlt₁
  push Not at hlt₁
  obtain ⟨t₂, ht₂_m, ht₂_ge⟩ := hno_stay t₁ 0 (by linarith) le_rfl (by linarith)
  have ht₁₂ : t₁ < t₂ := lt_of_le_of_ne ht₂_m.1 fun heq ↦ by linarith [heq ▸ ht₂_ge]
  obtain ⟨t₀, ht₀_m, ht₀_ge⟩ := hno_stay (t₁ - T) t₁ (by linarith) (by linarith) (by linarith)
  have ht₀₁ : t₀ < t₁ := lt_of_le_of_ne ht₀_m.2 fun heq ↦ by linarith [heq ▸ ht₀_ge]
  obtain ⟨ts, hts_m, hts_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₁, ht₀₁.le, ht₁₂.le⟩ hX_c.continuousOn
  have hXts_lt : (Φ ts).1 < u₁ - ρ := lt_of_le_of_lt (hts_min ⟨ht₀₁.le, ht₁₂.le⟩) hlt₁
  have hts_gt : t₀ < ts := lt_of_le_of_ne hts_m.1 fun heq ↦ by linarith [heq ▸ ht₀_ge]
  have hts_lt : ts < t₂ := lt_of_le_of_ne hts_m.2 fun heq ↦ by linarith [heq ▸ ht₂_ge]
  have hdX_zero : c' ^ 2 * ((Φ ts).1 - (Φ ts).2.1) = 0 := by
    rw [← (hX_d ts).deriv]
    exact IsLocalMin.deriv_eq_zero (hts_min.isLocalMin (Icc_mem_nhds hts_gt hts_lt))
  let dX : ℝ → ℝ := fun s ↦ c' ^ 2 * ((Φ s).1 - (Φ s).2.1)
  have hdX_d : HasDerivAt dX (-(c' ^ 2 * F₁ ((Φ ts).1, (Φ ts).2.2.1))) ts := by
    refine (((hX_d ts).sub (hY_d ts)).const_mul (c' ^ 2)).congr_deriv ?_
    rw [hdX_zero]; ring
  have hFts : κ₁ ≤ F₁ ((Φ ts).1, (Φ ts).2.2.1) :=
    hF₁_pos _ ⟨(hX ts).1, hXts_lt.le⟩ _ (hW_past ts (hts_lt.le.trans ht₂_m.2))
  have hneg : -(c' ^ 2 * F₁ ((Φ ts).1, (Φ ts).2.2.1)) < 0 := by
    have : 0 < c' ^ 2 * F₁ ((Φ ts).1, (Φ ts).2.2.1) :=
      mul_pos (sq_pos_of_pos hc') (hκ₁.trans_le hFts)
    linarith
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), dX (ts + h) < 0 := by
    filter_upwards [hdX_d.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg),
      self_mem_nhdsWithin] with h hh hpos
    have h0 : dX ts = 0 := hdX_zero
    rw [smul_eq_mul, h0, sub_zero] at hh
    have hmul : h * (h⁻¹ * dX (ts + h)) < 0 := mul_neg_of_pos_of_neg hpos hh
    rwa [mul_inv_cancel_left₀ hpos.ne'] at hmul
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let ε : ℝ := min (δ / 2) ((t₂ - ts) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hts_lt))
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (Φ s).1) dX
    (by linarith : ts < ts + ε) hX_c.continuousOn (fun s _ ↦ hX_d s)
  have hξ_neg : dX ξ < 0 := by
    have hdist : dist (ξ - ts) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2, min_le_left (δ / 2) ((t₂ - ts) / 2)]
    simpa only [add_sub_cancel] using hδ hdist (sub_pos.mpr hξ.1)
  have h1 : (ts + ε) - ts = ε := by ring
  rw [h1] at hξ_eq
  have h2 : (Φ (ts + ε)).1 - (Φ ts).1 = dX ξ * ε := by field_simp [hε_pos.ne'] at hξ_eq; linarith
  have h3 : dX ξ * ε < 0 := mul_neg_of_neg_of_pos hξ_neg hε_pos
  have hmem : ts + ε ∈ Icc t₀ t₂ :=
    ⟨by linarith, by linarith [min_le_right (δ / 2) ((t₂ - ts) / 2)]⟩
  have hmin_le : (Φ ts).1 ≤ (Φ (ts + ε)).1 := hts_min hmem
  linarith

private lemma exp_weighted_Z_hasDerivAt {F₁ g : ℝ × ℝ → ℝ} {d c' r : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c' d (Φ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-r * s) * (Φ s).2.2.2)
      (Real.exp (-r * t) * ((Φ t).2.2.1 * g ((Φ t).1, (Φ t).2.2.1) - r * (Φ t).2.2.2)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-r)).exp
  exact (hexp.mul (travWave4D_hasDerivAt_Z hΦ t)).congr_deriv (by ring)

/-- **Escape of `W` above the threshold `η`**. Any global positive wedge orbit of
`ODE.travWave4DField` satisfying the uniform `Y`-bound and sign conditions `F₁ ≥ κ₁ > 0` on
`[a, u₁ - ρ] × [0, η]` and `g ≥ γ₀ > 0` on `[u₁ - ρ, u₁] × [0, η]` must reach a time `t₀`
where `η < (Φ t₀).2.2.1`. -/
theorem huangWedge_exists_W_gt {F₁ g : ℝ × ℝ → ℝ} {d c' a u₁ m B₀ ρ η κ₁ γ₀ : ℝ}
    (hc' : 0 < c') (hm : 0 < m) (hB₀ : 0 ≤ B₀)
    (hκ₁ : 0 < κ₁) (hγ₀ : 0 < γ₀)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c' d (Φ t)) t)
    (hX : ∀ t : ℝ, (Φ t).1 ∈ Icc a u₁)
    (hY : ∀ t : ℝ, |(Φ t).2.1| ≤ B₀)
    (hW_pos : ∀ t : ℝ, 0 < (Φ t).2.2.1)
    (hZ : ∀ t : ℝ, (Φ t).2.2.2 ∈ Icc ((Φ t).2.2.1 / 2) (m * (Φ t).2.2.1))
    (hF₁_pos : ∀ X ∈ Icc a (u₁ - ρ), ∀ W ∈ Icc 0 η, κ₁ ≤ F₁ (X, W))
    (hg_pos : ∀ X ∈ Icc (u₁ - ρ) u₁, ∀ W ∈ Icc 0 η, γ₀ ≤ g (X, W)) :
    ∃ t₀ : ℝ, η < (Φ t₀).2.2.1 := by
  by_contra hle
  push Not at hle
  have hX_ge : ∀ t : ℝ, u₁ - ρ ≤ (Φ t).1 := fun t ↦ by
    let T : ℝ := 2 * B₀ / κ₁ + 1
    have hshift := huangWedge_X_ge_near_u1_past hc' hB₀ hκ₁ (travWave4D_shift hΦ (t + T))
      (fun s ↦ hX (s + (t + T))) (fun s ↦ hY (s + (t + T)))
      (fun s _ ↦ ⟨(hW_pos (s + (t + T))).le, hle (s + (t + T))⟩) hF₁_pos (-T) le_rfl
    have heq : -T + (t + T) = t := by ring
    rwa [heq] at hshift
  let r : ℝ := γ₀ / m
  have hr_pos : 0 < r := div_pos hγ₀ hm
  have hH_d := exp_weighted_Z_hasDerivAt (r := r) hΦ
  have hH_mono : Monotone (fun t ↦ Real.exp (-r * t) * (Φ t).2.2.2) := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hH_d t).differentiableAt) fun t ↦ ?_
    rw [(hH_d t).deriv]
    apply mul_nonneg (Real.exp_pos _).le
    have hgt : γ₀ ≤ g ((Φ t).1, (Φ t).2.2.1) :=
      hg_pos _ ⟨hX_ge t, (hX t).2⟩ _ ⟨(hW_pos t).le, hle t⟩
    have hW_ge : r * (Φ t).2.2.2 ≤ γ₀ * (Φ t).2.2.1 := by
      dsimp only [r]; rw [div_mul_eq_mul_div, div_le_iff₀ hm]; nlinarith [hγ₀, (hZ t).2]
    nlinarith [hW_pos t, hgt]
  have hZ0_pos : 0 < (Φ 0).2.2.2 := by linarith [(hZ 0).1, hW_pos 0]
  have htend : Tendsto (fun t : ℝ ↦ (Φ 0).2.2.2 * Real.exp (r * t)) atTop atTop :=
    Tendsto.const_mul_atTop hZ0_pos
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hr_pos tendsto_id))
  obtain ⟨t, ht0, hgt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (htend.eventually_gt_atTop (m * η))).exists
  have h0 := hH_mono ht0
  simp only [mul_zero, Real.exp_zero, one_mul] at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (r * t)).le
  have hcancel : Real.exp (r * t) * (Real.exp (-r * t) * (Φ t).2.2.2) = (Φ t).2.2.2 := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have hZ_up : (Φ t).2.2.2 ≤ m * η := (hZ t).2.trans (mul_le_mul_of_nonneg_left (hle t) hm.le)
  linarith

/-! ### 3. Compactness, Diagonalization, and Limit ODE Helpers -/

private lemma exists_pos_lower_bound_on_strip {F₁ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {a u₁ Wmax ρ η₀ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < u₁ - a) (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ Wmax)
    (hΩ_sub : Icc a u₁ ×ˢ Icc 0 Wmax ⊆ Ω)
    (hF₁_cont : ContinuousOn F₁ Ω)
    (hF₁_bot : ∀ X ∈ Ico a u₁, 0 < F₁ (X, 0)) :
    ∃ η ∈ Ioc 0 η₀, ∃ κ > 0, ∀ X ∈ Icc a (u₁ - ρ), ∀ W ∈ Icc 0 η, κ ≤ F₁ (X, W) := by
  let R : Set (ℝ × ℝ) := Icc a u₁ ×ˢ Icc 0 Wmax
  have hF₁_R : ContinuousOn F₁ R := hF₁_cont.mono hΩ_sub
  have hF₁_uc : UniformContinuousOn F₁ R :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF₁_R
  have hbot_cont : ContinuousOn (fun X ↦ F₁ (X, 0)) (Icc a (u₁ - ρ)) :=
    hF₁_R.comp (continuous_id.prodMk continuous_const).continuousOn
      fun X hX ↦ ⟨⟨hX.1, by linarith [hX.2]⟩, ⟨le_rfl, hη₀_pos.le.trans hη₀_le⟩⟩
  obtain ⟨X₀, hX₀_m, hX₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, le_rfl, by linarith⟩ hbot_cont
  have hμ_pos : 0 < F₁ (X₀, 0) := hF₁_bot X₀ ⟨hX₀_m.1, by linarith [hX₀_m.2]⟩
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp hF₁_uc (F₁ (X₀, 0) / 2) (half_pos hμ_pos)
  refine ⟨min η₀ (δ / 2), ⟨lt_min hη₀_pos (half_pos hδ_pos), min_le_left _ _⟩,
    F₁ (X₀, 0) / 2, half_pos hμ_pos, fun X hX W hW ↦ ?_⟩
  have hXR : (X, W) ∈ R :=
    ⟨⟨hX.1, by linarith [hX.2]⟩, ⟨hW.1, hW.2.trans ((min_le_left _ _).trans hη₀_le)⟩⟩
  have hX0R : (X, 0) ∈ R := ⟨⟨hX.1, by linarith [hX.2]⟩, ⟨le_rfl, hη₀_pos.le.trans hη₀_le⟩⟩
  have hdist : dist (X, W) (X, 0) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hW.1, max_eq_right hW.1]
    linarith [hW.2, min_le_right η₀ (δ / 2)]
  have hclose := hδ (X, W) hXR (X, 0) hX0R hdist
  rw [Real.dist_eq, abs_lt] at hclose
  have hmin : F₁ (X₀, 0) ≤ F₁ (X, 0) := hX₀_min hX
  linarith [hclose.1]

private lemma exists_subseq_tendsto_of_lipschitz_in_compact
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L)
    (f : ℕ → ℝ → E) (hf_mem : ∀ n t, f n t ∈ K)
    (hf_lip : ∀ n s t, dist (f n s) (f n t) ≤ L * |s - t|) :
    ∃ (σ : ℕ → ℕ) (g : ℝ → E), StrictMono σ ∧ (∀ t : ℝ, g t ∈ K) ∧
      (∀ s t : ℝ, dist (g s) (g t) ≤ L * |s - t|) ∧
      ∀ t : ℝ, Tendsto (fun k ↦ f (σ k) t) atTop (𝓝 (g t)) := by
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
  let r : ℕ → ℝ := fun i ↦ (q i : ℝ)
  have hr_dense : DenseRange r := by
    have hrng : range r = range ((↑) : ℚ → ℝ) := by
      simpa [r, Function.comp_def] using hq_surj.range_comp ((↑) : ℚ → ℝ)
    rw [DenseRange, hrng]; exact Rat.denseRange_cast
  have hsub : ∀ i (φ : ℕ → ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ y ∈ K, Tendsto (fun k ↦ f (φ (ψ k)) (r i)) atTop (𝓝 y) := fun i φ ↦ by
    obtain ⟨y, hyK, ψ, hψ_m, hψ_l⟩ := hK.tendsto_subseq fun k ↦ hf_mem (φ k) (r i)
    exact ⟨ψ, hψ_m, y, hyK, hψ_l⟩
  let step : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun i φ ↦ Classical.choose (hsub i φ)
  have hstep_m : ∀ i (φ : ℕ → ℕ), StrictMono (step i φ) :=
    fun i φ ↦ (Classical.choose_spec (hsub i φ)).1
  have hstep_t : ∀ i (φ : ℕ → ℕ), ∃ y ∈ K,
      Tendsto (fun k ↦ f (φ (step i φ k)) (r i)) atTop (𝓝 y) :=
    fun i φ ↦ (Classical.choose_spec (hsub i φ)).2
  let seq : ℕ → ℕ → ℕ := Nat.rec (step 0 id) (fun i prev ↦ prev ∘ step (i + 1) prev)
  have hseq_m : ∀ i, StrictMono (seq i) := fun i ↦ by
    induction i with
    | zero => exact hstep_m 0 id
    | succ i ih => exact ih.comp (hstep_m (i + 1) (seq i))
  have hseq_t : ∀ i, ∃ y ∈ K, Tendsto (fun k ↦ f (seq i k) (r i)) atTop (𝓝 y) := fun i ↦ by
    cases i with
    | zero => exact hstep_t 0 id
    | succ i => exact hstep_t (i + 1) (seq i)
  have hseq_fac : ∀ i d, ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq (i + d) = seq i ∘ τ := fun i d ↦ by
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ_m, hτ_eq⟩ := ih
      exact ⟨τ ∘ step (i + d + 1) (seq (i + d)), hτ_m.comp (hstep_m _ _), by
        change seq (i + d) ∘ step (i + d + 1) (seq (i + d)) = _; rw [hτ_eq]; rfl⟩
  let σ : ℕ → ℕ := fun k ↦ seq k k
  have hσ_m : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    hseq_m k (lt_of_lt_of_le (Nat.lt_succ_self k) ((hstep_m (k + 1) (seq k)).id_le (k + 1)))
  have hσ_rat : ∀ i, ∃ y ∈ K, Tendsto (fun k ↦ f (σ k) (r i)) atTop (𝓝 y) := fun i ↦ by
    obtain ⟨y, hyK, hyt⟩ := hseq_t i
    refine ⟨y, hyK, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hyt ε hε
    refine ⟨max i N, fun k hk ↦ ?_⟩
    obtain ⟨τ, hτ_m, hτ_eq⟩ := hseq_fac i (k - i)
    have hσk : σ k = seq i (τ k) := by
      dsimp only [σ]; rw [← Nat.add_sub_cancel' (le_of_max_le_left hk), hτ_eq]; rfl
    rw [hσk]; exact hN (τ k) ((le_of_max_le_right hk).trans (hτ_m.id_le k))
  have hcauchy : ∀ t : ℝ, CauchySeq (fun k ↦ f (σ k) t) := fun t ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
      Metric.mem_closure_iff.mp (hr_dense t) (ε / (3 * (L + 1))) (div_pos hε (by positivity))
    obtain ⟨_, _, hyt⟩ := hσ_rat i
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hyt.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hdist_r : |t - r i| < ε / (3 * (L + 1)) := by rwa [Real.dist_eq] at hi
    have hLip_lt : L * |t - r i| < ε / 3 := by
      have hL1 : L / (3 * (L + 1)) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc L * |t - r i| ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left hdist_r.le hL
        _ = ε * (L / (3 * (L + 1))) := by ring
        _ < ε * (1 / 3) := mul_lt_mul_of_pos_left hL1 hε
        _ = ε / 3 := by ring
    have h1 := hf_lip (σ j) t (r i)
    have h2 := hf_lip (σ k) (r i) t
    rw [abs_sub_comm] at h2
    have h3 := hN j hj k hk
    linarith [dist_triangle4 (f (σ j) t) (f (σ j) (r i)) (f (σ k) (r i)) (f (σ k) t)]
  have hlim_ex : ∀ t : ℝ, ∃ y : E, Tendsto (fun k ↦ f (σ k) t) atTop (𝓝 y) :=
    fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  let g : ℝ → E := fun t ↦ Classical.choose (hlim_ex t)
  have hg_t : ∀ t : ℝ, Tendsto (fun k ↦ f (σ k) t) atTop (𝓝 (g t)) :=
    fun t ↦ Classical.choose_spec (hlim_ex t)
  refine ⟨σ, g, hσ_m, fun t ↦ hK.isClosed.mem_of_tendsto (hg_t t)
    (Filter.Eventually.of_forall fun k ↦ hf_mem (σ k) t),
    fun s t ↦ le_of_tendsto ((hg_t s).dist (hg_t t))
      (Filter.Eventually.of_forall fun k ↦ hf_lip (σ k) s t), hg_t⟩

private lemma hasDerivAt_of_tendsto_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f df : ℕ → ℝ → E} {g dg : ℝ → E} {L : ℝ}
    (hf_d : ∀ k t, HasDerivAt (f k) (df k t) t) (hdf_c : ∀ k, Continuous (df k))
    (hdf_b : ∀ k t, ‖df k t‖ ≤ L)
    (hf_l : ∀ t, Tendsto (fun k ↦ f k t) atTop (𝓝 (g t)))
    (hdf_l : ∀ t, Tendsto (fun k ↦ df k t) atTop (𝓝 (dg t)))
    (hdg_c : Continuous dg) :
    ∀ t : ℝ, HasDerivAt g (dg t) t := by
  have hint : ∀ t : ℝ, g t = g 0 + ∫ s in (0 : ℝ)..t, dg s := fun t ↦ by
    have hfk : ∀ k, ∫ s in (0 : ℝ)..t, df k s = f k t - f k 0 := fun k ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hf_d k s) ((hdf_c k).intervalIntegrable 0 t)
    have hlhs : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, df k s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, dg s)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L)
        (Filter.Eventually.of_forall fun k ↦ (hdf_c k).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun s _ ↦ hdf_b k s)
        intervalIntegrable_const (Filter.Eventually.of_forall fun s _ ↦ hdf_l s)
    have heq := tendsto_nhds_unique hlhs (by simpa only [hfk] using (hf_l t).sub (hf_l 0))
    rw [heq, add_sub_cancel]
  intro t
  rw [show g = fun u ↦ g 0 + ∫ s in (0 : ℝ)..u, dg s from funext hint]
  exact (intervalIntegral.integral_hasDerivAt_right (hdg_c.intervalIntegrable 0 t)
    (hdg_c.stronglyMeasurableAtFilter volume (𝓝 t)) hdg_c.continuousAt).const_add (g 0)

private lemma huangWedge_W_pos_of_pos_zero {W Z : ℝ → ℝ} {c d m : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hW_d : ∀ t : ℝ, HasDerivAt W ((c ^ 2 / d) * (W t - Z t)) t)
    (hW0 : 0 < W 0) (hZ : ∀ t : ℝ, Z t ∈ Icc (W t / 2) (m * W t)) :
    ∀ t : ℝ, 0 < W t := by
  let A : ℝ := (c ^ 2 / d) * (m - 1)
  let B : ℝ := c ^ 2 / (2 * d)
  have hcd_pos : 0 < c ^ 2 / d := div_pos (sq_pos_of_pos hc) hd
  have hF_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (A * s) * W s)
      (Real.exp (A * t) * ((c ^ 2 / d) * (m * W t - Z t))) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (A * s)) (A * Real.exp (A * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul A).exp
    exact (hexp.mul (hW_d t)).congr_deriv (by dsimp only [A]; ring)
  have hF_mono : Monotone (fun s ↦ Real.exp (A * s) * W s) :=
    monotone_of_deriv_nonneg (fun t ↦ (hF_d t).differentiableAt) fun t ↦ by
      rw [(hF_d t).deriv]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hcd_pos.le (sub_nonneg.mpr (hZ t).2))
  have hG_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-B * s) * W s)
      (Real.exp (-B * t) * ((c ^ 2 / d) * (W t / 2 - Z t))) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-B * s)) (-B * Real.exp (-B * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-B)).exp
    exact (hexp.mul (hW_d t)).congr_deriv (by dsimp only [B]; field_simp [hd.ne']; ring)
  have hG_anti : Antitone (fun s ↦ Real.exp (-B * s) * W s) :=
    antitone_of_deriv_nonpos (fun t ↦ (hG_d t).differentiableAt) fun t ↦ by
      rw [(hG_d t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hcd_pos.le (sub_nonpos.mpr (hZ t).1))
  intro t
  rcases le_or_gt 0 t with ht | ht
  · have h := hF_mono ht; simp only [mul_zero, Real.exp_zero, one_mul] at h
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (A * t))).mp (hW0.trans_le h)
  · have h := hG_anti ht.le; simp only [mul_zero, Real.exp_zero, one_mul] at h
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (-B * t))).mp (hW0.trans_le h)

private lemma huangWedge_Y_tendsto_u1_atBot {F₁ g : ℝ × ℝ → ℝ} {d c u₁ : ℝ}
    (hc : 0 < c) (hF₁_zero : F₁ (u₁, 0) = 0) (hF₁_at : ContinuousAt F₁ (u₁, 0))
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t)
    (hX_lim : Tendsto (fun t ↦ (Φ t).1) atBot (𝓝 u₁))
    (hW_lim : Tendsto (fun t ↦ (Φ t).2.2.1) atBot (𝓝 0)) :
    Tendsto (fun t ↦ (Φ t).2.1) atBot (𝓝 u₁) := by
  have hF_lim : Tendsto (fun t ↦ F₁ ((Φ t).1, (Φ t).2.2.1)) atBot (𝓝 0) := by
    rw [← hF₁_zero]; exact hF₁_at.tendsto.comp (hX_lim.prodMk_nhds hW_lim)
  rw [tendsto_atBot_nhds_iff] at hX_lim hF_lim ⊢
  intro ε hε
  obtain ⟨T_F, hTF⟩ := hF_lim (ε / 3) (by positivity)
  obtain ⟨T_X, hTX⟩ := hX_lim (min (ε / 3) (c ^ 2 * ε / 6)) (lt_min (by positivity) (by positivity))
  refine ⟨min T_F T_X - 1, fun t ht ↦ ?_⟩
  have hXs : ∀ s ≤ t + 1, |(Φ s).1 - u₁| < ε / 3 ∧ |(Φ s).1 - u₁| < c ^ 2 * ε / 6 := fun s hs ↦
    have hlt := hTX s (by linarith [min_le_right T_F T_X])
    ⟨lt_of_lt_of_le hlt (min_le_left _ _), lt_of_lt_of_le hlt (min_le_right _ _)⟩
  have hFs : ∀ s ≤ t + 1, |F₁ ((Φ s).1, (Φ s).2.2.1)| < ε / 3 := fun s hs ↦ by
    simpa [sub_zero] using hTF s (by linarith [min_le_left T_F T_X])
  obtain ⟨ξ, hξ, ζ, hζ, hX_diff, hY_diff⟩ := huangWedge_Y_mvt_step hΦ t
  have hYX : |(Φ ξ).2.1 - (Φ ξ).1| < ε / 3 := by
    have hdiff : |(Φ (t + 1)).1 - (Φ t).1| < c ^ 2 * ε / 3 := by
      have htri : |(Φ (t + 1)).1 - (Φ t).1| ≤ |(Φ (t + 1)).1 - u₁| + |(Φ t).1 - u₁| := by
        simpa [abs_sub_comm] using abs_sub_le (Φ (t + 1)).1 u₁ (Φ t).1
      linarith [(hXs (t + 1) le_rfl).2, (hXs t (by linarith)).2]
    have hdiv : |(Φ ξ).2.1 - (Φ ξ).1| = |(Φ (t + 1)).1 - (Φ t).1| / c ^ 2 := by
      rw [abs_sub_comm, ← hX_diff, abs_mul, abs_of_pos (sq_pos_of_pos hc)]; field_simp [hc.ne']
    rw [hdiv, div_lt_iff₀ (sq_pos_of_pos hc)]; linarith
  have hYt : |(Φ t).2.1 - (Φ ξ).2.1| < ε / 3 := by
    rw [abs_sub_comm, hY_diff, abs_mul, abs_of_pos (sub_pos.mpr hξ.1)]
    calc |F₁ ((Φ ζ).1, (Φ ζ).2.2.1)| * (ξ - t)
        < (ε / 3) * (ξ - t) := mul_lt_mul_of_pos_right (hFs ζ (by linarith [hζ.2, hξ.2]))
          (sub_pos.mpr hξ.1)
      _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left (by linarith [hξ.2]) (by positivity)
      _ = ε / 3 := mul_one _
  linarith [abs_sub_le (Φ t).2.1 (Φ ξ).2.1 u₁, abs_sub_le (Φ ξ).2.1 (Φ ξ).1 u₁, (hXs ξ hξ.2.le).1]

/-! ### 4. Main Critical-Speed Limit Theorem -/

/-- **Critical-speed compactness limit for Huang's traveling-wave wedge**. Suppose `F₁, g` are `C¹`
on an open neighborhood `Ω` of `[a, u₁] × [0, 2 m W₀]` (with `m = huangWedgeSlope c d`), satisfy
`0 < F₁ (X, 0)` on `[a, u₁)`, `F₁ (u₁, 0) = 0`, and `0 < g (u₁, 0)`, and admit a global wedge
trajectory converging to `(u₁, u₁, 0, 0)` as `t → -∞` for every strictly supercritical wave speed
`c' > c`. Then there exists a global wedge trajectory at the boundary speed `c` itself with the
same bounds and backward limit `(u₁, u₁, 0, 0)`. -/
theorem huangWedge_critical_limit (F₁ g : ℝ × ℝ → ℝ) {d c a u₁ W₀ : ℝ}
    {Ω : Set (ℝ × ℝ)}
    (hd : 0 < d) (hc : 0 < c) (ha : 0 < a) (hau : a < u₁) (hW₀ : 0 < W₀)
    (hΩ_open : IsOpen Ω)
    (hΩ_sub : Icc a u₁ ×ˢ Icc 0 (2 * huangWedgeSlope c d * W₀) ⊆ Ω)
    (hF₁_cd : ContDiffOn ℝ 1 F₁ Ω) (hg_cd : ContDiffOn ℝ 1 g Ω)
    (hF₁_bot : ∀ X ∈ Ico a u₁, 0 < F₁ (X, 0))
    (hF₁_zero : F₁ (u₁, 0) = 0)
    (hg_pos : 0 < g (u₁, 0))
    (hstrict : ∀ c' : ℝ, c < c' →
      ∃ Φ : ℝ → ℝ × ℝ × ℝ × ℝ,
        (∀ t : ℝ, HasDerivAt Φ
          (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c' d (Φ t)) t) ∧
        (∀ t : ℝ, (Φ t).1 ∈ Icc a u₁ ∧
          (Φ t).2.2.1 ∈ Ioc 0 (2 * huangWedgeSlope c' d * W₀) ∧
          (Φ t).2.2.2 ∈ Icc ((Φ t).2.2.1 / 2) (huangWedgeSlope c' d * (Φ t).2.2.1)) ∧
        (∃ B : ℝ, ∀ t : ℝ, |(Φ t).2.1| ≤ B) ∧
        Tendsto Φ atBot (nhds (u₁, u₁, 0, 0))) :
    ∃ Φ : ℝ → ℝ × ℝ × ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt Φ
        (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t) ∧
      (∀ t : ℝ, (Φ t).1 ∈ Icc a u₁ ∧
        (Φ t).2.2.1 ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀) ∧
        (Φ t).2.2.2 ∈ Icc ((Φ t).2.2.1 / 2) (huangWedgeSlope c d * (Φ t).2.2.1)) ∧
      (∃ B : ℝ, ∀ t : ℝ, |(Φ t).2.1| ≤ B) ∧
      Tendsto Φ atBot (nhds (u₁, u₁, 0, 0)) := by
  set m : ℝ := huangWedgeSlope c d
  have hm_gt : 1 < m := one_lt_huangWedgeSlope hc hd
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hWmax_ge : W₀ ≤ 2 * m * W₀ := by nlinarith
  let R : Set (ℝ × ℝ) := Icc a u₁ ×ˢ Icc 0 (2 * m * W₀)
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hF₁_c : ContinuousOn F₁ Ω := hF₁_cd.continuousOn
  have hg_c : ContinuousOn g Ω := hg_cd.continuousOn
  have hu10_R : (u₁, (0 : ℝ)) ∈ R := ⟨⟨hau.le, le_rfl⟩, ⟨le_rfl, by positivity⟩⟩
  have hF₁_at0 : ContinuousAt F₁ (u₁, 0) := hF₁_c.continuousAt (hΩ_open.mem_nhds (hΩ_sub hu10_R))
  have hg_at0 : ContinuousAt g (u₁, 0) := hg_c.continuousAt (hΩ_open.mem_nhds (hΩ_sub hu10_R))
  obtain ⟨M₁, hM₁_le⟩ := hR_comp.exists_bound_of_continuousOn (hF₁_c.mono hΩ_sub)
  obtain ⟨M₂, hM₂_le⟩ := hR_comp.exists_bound_of_continuousOn (hg_c.mono hΩ_sub)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁_le _ hu10_R)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂_le _ hu10_R)
  -- Strip constants `ρ, η₀, η, κ₁, γ₀`.
  let γ₀ : ℝ := g (u₁, 0) / 2
  have hγ₀_pos : 0 < γ₀ := half_pos hg_pos
  obtain ⟨δg, hδg_pos, hδg⟩ := Metric.continuousAt_iff.mp hg_at0 γ₀ hγ₀_pos
  let ρ : ℝ := min ((u₁ - a) / 2) (δg / 2)
  let η₀ : ℝ := min W₀ (δg / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos (sub_pos.mpr hau)) (half_pos hδg_pos)
  have hρ_lt : ρ < u₁ - a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη₀_pos : 0 < η₀ := lt_min hW₀ (half_pos hδg_pos)
  have hg_strip : ∀ X ∈ Icc (u₁ - ρ) u₁, ∀ W ∈ Icc 0 η₀, γ₀ ≤ g (X, W) := fun X hX W hW ↦ by
    have hdist : dist (X, W) (u₁, 0) < δg := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hW.1]
      have h1 : |X - u₁| ≤ ρ := by rw [abs_le]; constructor <;> linarith [hX.1, hX.2]
      exact max_lt (by linarith [min_le_right ((u₁ - a) / 2) (δg / 2)])
        (by linarith [hW.2, min_le_right W₀ (δg / 2)])
    have hclose := hδg hdist; rw [Real.dist_eq, abs_lt] at hclose
    dsimp only [γ₀] at hclose ⊢; linarith [hclose.1]
  obtain ⟨η, hη_m, κ₁, hκ₁_pos, hF₁_strip⟩ := exists_pos_lower_bound_on_strip hρ_pos hρ_lt hη₀_pos
    ((min_le_left _ _).trans hWmax_ge) hΩ_sub hF₁_c hF₁_bot
  have hg_strip_η : ∀ X ∈ Icc (u₁ - ρ) u₁, ∀ W ∈ Icc 0 η, γ₀ ≤ g (X, W) :=
    fun X hX W hW ↦ hg_strip X hX W ⟨hW.1, hW.2.trans hη_m.2⟩
  -- Approximating sequence at `c_n = c + 1 / (n + 1)`.
  let cn : ℕ → ℝ := fun n ↦ c + 1 / ((n : ℝ) + 1)
  have hcn_gt : ∀ n, c < cn n := fun n ↦ by
    dsimp only [cn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hcn_le : ∀ n, cn n ≤ c + 1 := fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    dsimp only [cn]; linarith
  have hcn_lim : Tendsto cn atTop (𝓝 c) := by
    simpa only [cn, add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmn_lt : ∀ n, huangWedgeSlope (cn n) d < m :=
    fun n ↦ huangWedgeSlope_strictAnti_left hd hc (hcn_gt n)
  let B₀ : ℝ := u₁ + (u₁ - a) / c ^ 2 + M₁
  have hB₀_nn : 0 ≤ B₀ := by
    have : 0 ≤ (u₁ - a) / c ^ 2 := div_nonneg (sub_nonneg.mpr hau.le) (sq_nonneg c)
    dsimp only [B₀]; linarith
  let Φn : ℕ → ℝ → ℝ × ℝ × ℝ × ℝ := fun n ↦ Classical.choose (hstrict (cn n) (hcn_gt n))
  have hΦn : ∀ n,
      (∀ t : ℝ, HasDerivAt (Φn n)
        (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) (cn n) d (Φn n t)) t) ∧
      (∀ t : ℝ, (Φn n t).1 ∈ Icc a u₁ ∧
        (Φn n t).2.2.1 ∈ Ioc 0 (2 * huangWedgeSlope (cn n) d * W₀) ∧
        (Φn n t).2.2.2 ∈ Icc ((Φn n t).2.2.1 / 2)
          (huangWedgeSlope (cn n) d * (Φn n t).2.2.1)) ∧
      (∃ B : ℝ, ∀ t : ℝ, |(Φn n t).2.1| ≤ B) ∧ Tendsto (Φn n) atBot (𝓝 (u₁, u₁, 0, 0)) :=
    fun n ↦ Classical.choose_spec (hstrict (cn n) (hcn_gt n))
  have hΦn_W_le : ∀ n t, (Φn n t).2.2.1 ≤ 2 * m * W₀ := fun n t ↦
    ((hΦn n).2.1 t).2.1.2.trans (by nlinarith [hmn_lt n, hW₀])
  have hΦn_Z : ∀ n t, (Φn n t).2.2.2 ∈ Icc ((Φn n t).2.2.1 / 2) (m * (Φn n t).2.2.1) := fun n t ↦
    ⟨((hΦn n).2.1 t).2.2.1, ((hΦn n).2.1 t).2.2.2.trans
      (mul_le_mul_of_nonneg_right (hmn_lt n).le ((hΦn n).2.1 t).2.1.1.le)⟩
  have hΦn_Y : ∀ n t, |(Φn n t).2.1| ≤ B₀ := fun n ↦
    huangWedge_uniform_Y_bound hc (hcn_gt n).le ha.le hau.le hM₁_nn (hΦn n).1
      (fun t ↦ ((hΦn n).2.1 t).1) fun t ↦ by
        simpa [Real.norm_eq_abs] using hM₁_le _
          ⟨((hΦn n).2.1 t).1, ⟨((hΦn n).2.1 t).2.1.1.le, hΦn_W_le n t⟩⟩
  -- Shift each orbit to its first hitting time `tn n` of `W ≥ η`.
  let Sn : ℕ → Set ℝ := fun n ↦ {t : ℝ | η ≤ (Φn n t).2.2.1}
  have hSn_ne : ∀ n, (Sn n).Nonempty := fun n ↦ by
    obtain ⟨t₀, ht₀⟩ := huangWedge_exists_W_gt (hc.trans (hcn_gt n)) hm_pos hB₀_nn
      hκ₁_pos hγ₀_pos (hΦn n).1 (fun t ↦ ((hΦn n).2.1 t).1) (hΦn_Y n)
      (fun t ↦ ((hΦn n).2.1 t).2.1.1) (hΦn_Z n) hF₁_strip hg_strip_η
    exact ⟨t₀, ht₀.le⟩
  have hSn_bdd : ∀ n, BddBelow (Sn n) := fun n ↦ by
    have hW_bot : Tendsto (fun t ↦ (Φn n t).2.2.1) atBot (𝓝 0) :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
        (hΦn n).2.2.2
    obtain ⟨T₀, hT₀⟩ := (hW_bot.eventually (Iio_mem_nhds hη_m.1)).exists_forall_of_atBot
    exact ⟨T₀, fun t ht ↦ by by_contra hlt; push Not at hlt; exact not_le_of_gt (hT₀ t hlt.le) ht⟩
  let tn : ℕ → ℝ := fun n ↦ sInf (Sn n)
  let Ψn : ℕ → ℝ → ℝ × ℝ × ℝ × ℝ := fun n t ↦ Φn n (t + tn n)
  have hΨn_ode : ∀ n t, HasDerivAt (Ψn n)
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) (cn n) d (Ψn n t)) t :=
    fun n ↦ travWave4D_shift (hΦn n).1 (tn n)
  have hΨn_W_past : ∀ n, ∀ t ≤ (0 : ℝ), (Ψn n t).2.2.1 ≤ η := fun n t ht ↦ by
    have hlt_le : ∀ s < (0 : ℝ), (Ψn n s).2.2.1 ≤ η := fun s hs ↦
      le_of_not_ge fun hmem ↦ not_le_of_gt (by linarith : s + tn n < tn n)
        (csInf_le (hSn_bdd n) hmem)
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact hlt_le t hlt
    · have hW_c : Continuous (fun s ↦ (Ψn n s).2.2.1) :=
        continuous_iff_continuousAt.mpr fun s ↦
          (travWave4D_hasDerivAt_W (hΨn_ode n) s).continuousAt
      have hseq : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      refine le_of_tendsto (hW_c.continuousAt.tendsto.comp hseq)
        (Filter.Eventually.of_forall fun k ↦ hlt_le _ ?_)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hΨn_W0 : ∀ n, (Ψn n 0).2.2.1 = η := fun n ↦ by
    have hcl : IsClosed (Sn n) := isClosed_Ici.preimage
      (continuous_iff_continuousAt.mpr fun t ↦ (travWave4D_hasDerivAt_W (hΦn n).1 t).continuousAt)
    have hge : η ≤ (Ψn n 0).2.2.1 := by
      simpa [Ψn, Sn] using hcl.csInf_mem (hSn_ne n) (hSn_bdd n)
    exact le_antisymm (hΨn_W_past n 0 le_rfl) hge
  -- Uniform exponential decay of `Z` on `(-∞, T₁]`.
  let T₁ : ℝ := -(2 * B₀ / κ₁ + 1)
  have hT₁_neg : T₁ < 0 := by
    have : 0 ≤ 2 * B₀ / κ₁ := div_nonneg (by linarith) hκ₁_pos.le
    dsimp only [T₁]; linarith
  have hΨn_Z_decay : ∀ n, ∀ t ≤ T₁,
      (Ψn n t).2.2.2 ≤ m * η * Real.exp ((γ₀ / m) * (t - T₁)) := fun n t ht ↦ by
    have hX_p : ∀ s ≤ T₁, u₁ - ρ ≤ (Ψn n s).1 :=
      huangWedge_X_ge_near_u1_past (hc.trans (hcn_gt n)) hB₀_nn hκ₁_pos (hΨn_ode n)
        (fun s ↦ ((hΦn n).2.1 (s + tn n)).1) (fun s ↦ hΦn_Y n (s + tn n))
        (fun s hs ↦ ⟨((hΦn n).2.1 (s + tn n)).2.1.1.le, hΨn_W_past n s hs⟩) hF₁_strip
    let r : ℝ := γ₀ / m
    have hH_d := exp_weighted_Z_hasDerivAt (r := r) (hΨn_ode n)
    have hH_mono : MonotoneOn (fun s ↦ Real.exp (-r * s) * (Ψn n s).2.2.2) (Iic T₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic T₁)
        (continuous_iff_continuousAt.mpr fun s ↦ (hH_d s).continuousAt).continuousOn
        (fun s _ ↦ (hH_d s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Iic] at hs; rw [(hH_d s).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have hgs := hg_strip_η _ ⟨hX_p s hs.le, ((hΦn n).2.1 (s + tn n)).1.2⟩ _
        ⟨((hΦn n).2.1 (s + tn n)).2.1.1.le, hΨn_W_past n s (hs.le.trans hT₁_neg.le)⟩
      have hW_ge : r * (Ψn n s).2.2.2 ≤ γ₀ * (Ψn n s).2.2.1 := by
        dsimp only [r]; rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
        nlinarith [hγ₀_pos, (hΦn_Z n (s + tn n)).2]
      nlinarith [((hΦn n).2.1 (s + tn n)).2.1.1, hgs]
    have hmul := mul_le_mul_of_nonneg_left (hH_mono ht le_rfl ht) (Real.exp_pos (r * t)).le
    have hL : Real.exp (r * t) * (Real.exp (-r * t) * (Ψn n t).2.2.2) = (Ψn n t).2.2.2 := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hR : Real.exp (r * t) * (Real.exp (-r * T₁) * (Ψn n T₁).2.2.2) =
        (Ψn n T₁).2.2.2 * Real.exp (r * (t - T₁)) := by
      rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 1; ring_nf
    have hZT₁ : (Ψn n T₁).2.2.2 ≤ m * η :=
      (hΦn_Z n (T₁ + tn n)).2.trans
        (mul_le_mul_of_nonneg_left (hΨn_W_past n T₁ hT₁_neg.le) hm_pos.le)
    rw [hL, hR] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right hZT₁ (Real.exp_pos _).le)
  -- Compact box `K`, uniform derivative bound `L₀`, and subsequence extraction.
  let K : Set (ℝ × ℝ × ℝ × ℝ) :=
    Icc a u₁ ×ˢ Icc (-B₀) B₀ ×ˢ Icc 0 (2 * m * W₀) ×ˢ Icc 0 (2 * m ^ 2 * W₀)
  have hΨn_mem : ∀ n t, Ψn n t ∈ K := fun n t ↦
    ⟨((hΦn n).2.1 (t + tn n)).1, abs_le.mp (hΦn_Y n (t + tn n)),
      ⟨((hΦn n).2.1 (t + tn n)).2.1.1.le, hΦn_W_le n (t + tn n)⟩,
      ⟨by linarith [(hΦn_Z n (t + tn n)).1, ((hΦn n).2.1 (t + tn n)).2.1.1],
       by nlinarith [(hΦn_Z n (t + tn n)).2, hΦn_W_le n (t + tn n)]⟩⟩
  let L₀ : ℝ := max ((c + 1) ^ 2 * (u₁ + B₀))
    (max M₁ (max (((c + 1) ^ 2 / d) * (2 * m * W₀ + 2 * m ^ 2 * W₀)) ((2 * m * W₀) * M₂)))
  have hL₀_nn : 0 ≤ L₀ := hM₁_nn.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hV_bdd : ∀ n t,
      ‖travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) (cn n) d (Ψn n t)‖ ≤ L₀ := by
    intro n t
    have hm := hΨn_mem n t
    have hcsq : (cn n) ^ 2 ≤ (c + 1) ^ 2 := by nlinarith [hcn_gt n, hcn_le n]
    have h1 : |(cn n) ^ 2 * ((Ψn n t).1 - (Ψn n t).2.1)| ≤ (c + 1) ^ 2 * (u₁ + B₀) := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos (hc.trans (hcn_gt n)))]
      exact mul_le_mul hcsq (abs_le.mpr ⟨by linarith [hm.1.1, hm.2.1.2],
        by linarith [hm.1.2, hm.2.1.1]⟩) (abs_nonneg _) (by positivity)
    have h2 : |F₁ ((Ψn n t).1, (Ψn n t).2.2.1)| ≤ M₁ := by
      simpa [Real.norm_eq_abs] using hM₁_le _ ⟨hm.1, hm.2.2.1⟩
    have h3 : |((cn n) ^ 2 / d) * ((Ψn n t).2.2.1 - (Ψn n t).2.2.2)| ≤
        ((c + 1) ^ 2 / d) * (2 * m * W₀ + 2 * m ^ 2 * W₀) := by
      rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos (hc.trans (hcn_gt n))) hd)]
      exact mul_le_mul (div_le_div_of_nonneg_right hcsq hd.le)
        (abs_le.mpr ⟨by nlinarith [hm.2.2.1.1, hm.2.2.2.2, hm_pos, hW₀],
          by nlinarith [hm.2.2.1.2, hm.2.2.2.1, hm_pos, hW₀]⟩) (abs_nonneg _) (by positivity)
    have h4 : |(Ψn n t).2.2.1 * g ((Ψn n t).1, (Ψn n t).2.2.1)| ≤ (2 * m * W₀) * M₂ := by
      rw [abs_mul, abs_of_nonneg hm.2.2.1.1]
      exact mul_le_mul hm.2.2.1.2 (by simpa [Real.norm_eq_abs] using hM₂_le _ ⟨hm.1, hm.2.2.1⟩)
        (abs_nonneg _) (by positivity)
    simp only [travWave4DField_apply, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (h1.trans (le_max_left _ _)) (max_le
      (h2.trans ((le_max_left _ _).trans (le_max_right _ _))) (max_le
        (h3.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        (h4.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hΨn_lip : ∀ n s t, dist (Ψn n s) (Ψn n t) ≤ L₀ * |s - t| := fun n s t ↦ by
    simpa [dist_eq_norm, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hΨn_ode n u).hasDerivWithinAt) (fun u _ ↦ hV_bdd n u) convex_univ
      (mem_univ t) (mem_univ s)
  obtain ⟨σ, Φ, hσ_m, hΦ_mem, hΦ_lip, hΦ_lim⟩ := exists_subseq_tendsto_of_lipschitz_in_compact
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
    hL₀_nn Ψn hΨn_mem hΨn_lip
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (L₀ + 1), div_pos hε (by linarith), fun s hs ↦ by
      rw [Real.dist_eq] at hs
      calc dist (Φ s) (Φ t) ≤ L₀ * |s - t| := hΦ_lip s t
        _ ≤ (L₀ + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L₀ + 1) * (ε / (L₀ + 1)) := mul_lt_mul_of_pos_left hs (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  have hcnσ_lim : Tendsto (fun k ↦ cn (σ k)) atTop (𝓝 c) := hcn_lim.comp hσ_m.tendsto_atTop
  have hX_l := fun t ↦ continuous_fst.continuousAt.tendsto.comp (hΦ_lim t)
  have hY_l := fun t ↦ (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (hΦ_lim t)
  have hW_l := fun t ↦
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp (hΦ_lim t)
  have hZ_l := fun t ↦
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp (hΦ_lim t)
  have hfield_cont : ∀ (c' : ℝ) (γ : ℝ → ℝ × ℝ × ℝ × ℝ), Continuous γ → (∀ t, γ t ∈ K) →
      Continuous (fun t ↦ travWave4DField (fun u v ↦ F₁ (u, v))
        (fun u v ↦ v * g (u, v)) c' d (γ t)) := fun c' γ hγ hγK ↦ by
    have hXc := continuous_fst.comp hγ
    have hYc := continuous_fst.comp (continuous_snd.comp hγ)
    have hWc := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hγ))
    have hZc := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hγ))
    have hmem : ∀ t, ((γ t).1, (γ t).2.2.1) ∈ Ω := fun t ↦ hΩ_sub ⟨(hγK t).1, (hγK t).2.2.1⟩
    exact (continuous_const.mul (hXc.sub hYc)).prodMk
      ((hF₁_c.comp_continuous (hXc.prodMk hWc) hmem).prodMk
        ((continuous_const.mul (hWc.sub hZc)).prodMk
          (hWc.mul (hg_c.comp_continuous (hXc.prodMk hWc) hmem))))
  have hΦ_ode : ∀ t : ℝ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t :=
    hasDerivAt_of_tendsto_ode (fun k ↦ hΨn_ode (σ k))
      (fun k ↦ hfield_cont (cn (σ k)) (Ψn (σ k))
        (continuous_iff_continuousAt.mpr fun t ↦ (hΨn_ode (σ k) t).continuousAt) (hΨn_mem (σ k)))
      (fun k t ↦ hV_bdd (σ k) t) hΦ_lim
      (fun t ↦ by
        have hR : ((Φ t).1, (Φ t).2.2.1) ∈ R := ⟨(hΦ_mem t).1, (hΦ_mem t).2.2.1⟩
        have hF₁_at := hF₁_c.continuousAt (hΩ_open.mem_nhds (hΩ_sub hR))
        have hg_at := hg_c.continuousAt (hΩ_open.mem_nhds (hΩ_sub hR))
        exact ((hcnσ_lim.pow 2).mul ((hX_l t).sub (hY_l t))).prodMk_nhds
          ((hF₁_at.tendsto.comp ((hX_l t).prodMk_nhds (hW_l t))).prodMk_nhds
            ((((hcnσ_lim.pow 2).div_const d).mul ((hW_l t).sub (hZ_l t))).prodMk_nhds
              ((hW_l t).mul (hg_at.tendsto.comp ((hX_l t).prodMk_nhds (hW_l t)))))))
      (hfield_cont c Φ hΦ_cont hΦ_mem)
  have hΦ_Z : ∀ t, (Φ t).2.2.2 ∈ Icc ((Φ t).2.2.1 / 2) (m * (Φ t).2.2.1) := fun t ↦
    ⟨le_of_tendsto_of_tendsto ((hW_l t).div_const 2) (hZ_l t)
      (Filter.Eventually.of_forall fun k ↦ (hΦn_Z (σ k) (t + tn (σ k))).1),
     le_of_tendsto_of_tendsto (hZ_l t) ((hW_l t).const_mul m)
      (Filter.Eventually.of_forall fun k ↦ (hΦn_Z (σ k) (t + tn (σ k))).2)⟩
  have hΦ_W0 : (Φ 0).2.2.1 = η :=
    tendsto_nhds_unique (hW_l 0)
      (by simpa only [Function.comp_def, hΨn_W0] using
        (tendsto_const_nhds (x := η) (f := (atTop : Filter ℕ))))
  have hΦ_W_pos : ∀ t, 0 < (Φ t).2.2.1 :=
    huangWedge_W_pos_of_pos_zero hc hd (travWave4D_hasDerivAt_W hΦ_ode) (by linarith [hη_m.1]) hΦ_Z
  have hΦ_Y : ∀ t, |(Φ t).2.1| ≤ B₀ := fun t ↦ abs_le.mpr (hΦ_mem t).2.1
  have hZ_bot : Tendsto (fun t ↦ (Φ t).2.2.2) atBot (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ m * η * Real.exp ((γ₀ / m) * (t - T₁))) atBot (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (γ₀ / m) * (t - T₁)) atBot atBot :=
        Tendsto.const_mul_atBot (div_pos hγ₀_pos hm_pos) (tendsto_id.atBot_add tendsto_const_nhds)
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp h1).const_mul (m * η)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Filter.Eventually.of_forall fun t ↦ (hΦ_mem t).2.2.2.1)
      ((eventually_le_atBot T₁).mono fun t ht ↦ le_of_tendsto (hZ_l t)
        (Filter.Eventually.of_forall fun k ↦ hΨn_Z_decay (σ k) t ht))
  have hW_bot : Tendsto (fun t ↦ (Φ t).2.2.1) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hZ_bot.const_mul 2)
      (Filter.Eventually.of_forall fun t ↦ (hΦ_W_pos t).le)
      (Filter.Eventually.of_forall fun t ↦ by linarith [(hΦ_Z t).1])
  have hX_bot : Tendsto (fun t ↦ (Φ t).1) atBot (𝓝 u₁) := by
    rw [tendsto_atBot_nhds_iff]
    intro ε hε
    let ρ' : ℝ := min (ε / 2) ((u₁ - a) / 2)
    have hρ'_pos : 0 < ρ' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hau))
    have hρ'_lt : ρ' < u₁ - a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨η', hη'_m, κ', hκ'_pos, hF₁_strip'⟩ :=
      exists_pos_lower_bound_on_strip hρ'_pos hρ'_lt hW₀ hWmax_ge hΩ_sub hF₁_c hF₁_bot
    obtain ⟨T₂, hT₂⟩ := (hW_bot.eventually (Iio_mem_nhds hη'_m.1)).exists_forall_of_atBot
    have hshift := huangWedge_X_ge_near_u1_past hc hB₀_nn hκ'_pos
      (travWave4D_shift hΦ_ode T₂) (fun s ↦ (hΦ_mem (s + T₂)).1) (fun s ↦ hΦ_Y (s + T₂))
      (fun s hs ↦ ⟨(hΦ_W_pos (s + T₂)).le, (hT₂ (s + T₂) (by linarith)).le⟩) hF₁_strip'
    refine ⟨T₂ - (2 * B₀ / κ' + 1), fun t ht ↦ ?_⟩
    have hge : u₁ - ρ' ≤ (Φ t).1 := by
      simpa only [sub_add_cancel] using hshift (t - T₂) (by linarith)
    rw [abs_lt]; constructor <;> linarith [(hΦ_mem t).1.2, min_le_left (ε / 2) ((u₁ - a) / 2)]
  have hY_bot := huangWedge_Y_tendsto_u1_atBot hc hF₁_zero hF₁_at0 hΦ_ode hX_bot hW_bot
  exact ⟨Φ, hΦ_ode, fun t ↦ ⟨(hΦ_mem t).1, ⟨hΦ_W_pos t, (hΦ_mem t).2.2.1.2⟩, hΦ_Z t⟩,
    ⟨B₀, hΦ_Y⟩, hX_bot.prodMk_nhds (hY_bot.prodMk_nhds (hW_bot.prodMk_nhds hZ_bot))⟩

end PaperLib.ODE
