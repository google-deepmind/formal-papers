/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.EVIFunctional.Basic
public import PaperLib.Analysis.GradientFlow.EVIGeneration.Semigroup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Long-Time Asymptotics and Positive-Time EDI-to-EVI Equivalence for EVI Flows

This module develops the long-time asymptotic theory and maximal-slope characterization of
`TauCeti.IsEVISolution` and `TauCeti.eviFlow`: sharp `O(1/t)` energy and `O(1/t^2)` squared-slope
decay for `λ = 0`, global minimizer existence, uniqueness, and quadratic growth for `λ > 0`, the
metric Polyak–Łojasiewicz inequality, `e^{-2λt}` energy decay for `λ > 0`, full trajectory
convergence on compact spaces for `λ = 0`, the positive-time maximal slope characterization of
`EVI_λ` flows, and `[Nontrivial]` non-vacuity and sharpness witnesses.

## Main declarations

* `TauCeti.IsEVISolution.apply_sub_le_div_two_mul`,
  `TauCeti.IsEVISolution.tendsto_apply_iInf_of_zero`,
  `TauCeti.IsEVISolution.apply_sub_le_dist_sq_div_two_mul`,
  `TauCeti.IsEVISolution.tendsto_toReal_iInf_of_zero`,
  `TauCeti.GeodesicallyConvex.descendingSlope_sq_le_two_div_mul_sub`,
  `TauCeti.GeodesicallyConvex.descendingSlope_sq_le_of_zero`,
  `TauCeti.existsUnique_isMin_of_nonempty_eviDomain`, `TauCeti.mem_eviDomain_of_isMin`,
  `TauCeti.IsEVISolution.dist_le_exp_of_isMin`, `TauCeti.IsEVISolution.apply_sub_le_exp_of_isMin`,
  `TauCeti.GeodesicallyConvex.sub_le_descendingSlope_sq_div_two_mul`,
  `TauCeti.GeodesicallyConvex.toReal_sub_le_toReal_descendingSlope_sq_div`,
  `TauCeti.IsEVISolution.sub_le_exp_mul_sub`, `TauCeti.IsEVISolution.sub_le_exp_mul_sub_zero`,
  `TauCeti.IsEVISolution.tendsto_atTop_of_compactSpace_of_unique_min`,
  `TauCeti.eq_eviFlow_of_forall_pos_isCurveOfMaximalSlope`,
  `TauCeti.isEVISolution_of_forall_pos_isCurveOfMaximalSlope`,
  `TauCeti.exists_eviFlow_sub_eq_exp_mul_pos`,
  `TauCeti.not_isStrongUpperGradient_descendingSlope_ite_nonneg`,
  `TauCeti.exists_ne_eviFlow_of_forall_pos_isCurveOfMaximalSlope`.

## References

* Jean-Baptiste Casteras, Léonard Monsaingeon, *Hidden dissipation and convexity for Kimura
  equations*, arXiv:2209.15361 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace TauCeti

/-! ### Decay rates, Polyak–Łojasiewicz inequality, and compact trajectory convergence -/

section DecayRatesAndConvergence

variable {X : Type*}

/-- **`O(1/t)` energy decay for `EVI_0` solutions (sharp distance-difference form).** -/
theorem IsEVISolution.apply_sub_le_div_two_mul [PseudoMetricSpace X] {φ : X → EReal}
    {u : ℝ → X} (hu : IsEVISolution 0 φ u) (hlsc : LowerSemicontinuous φ)
    {y : X} (hy : φ y ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    (φ (u t)).toReal - (φ y).toReal ≤ (dist (u 0) y ^ 2 - dist (u t) y ^ 2) / (2 * t) := by
  have hy_bot : φ y ≠ ⊥ := ne_bot_of_nonempty_eviDomain hlsc ⟨u 0, hu.apply_mem_eviDomain le_rfl⟩ y
  have hle := hu.apply_le hlsc (y := y) ht
  simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one] at hle
  rw [← EReal.coe_toReal (hu.apply_ne_top ht) (hu.apply_ne_bot ht),
    ← EReal.coe_toReal hy hy_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle; linarith

/-- **`O(1/t)` energy decay for `EVI_0` solutions.** -/
theorem IsEVISolution.apply_sub_le_dist_sq_div_two_mul [PseudoMetricSpace X] {φ : X → EReal}
    {u : ℝ → X} (hu : IsEVISolution 0 φ u) (hlsc : LowerSemicontinuous φ)
    {y : X} (hy : φ y ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    (φ (u t)).toReal - (φ y).toReal ≤ dist (u 0) y ^ 2 / (2 * t) :=
  (hu.apply_sub_le_div_two_mul hlsc hy ht).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity))

/-- **Long-time energy convergence for `EVI_0` solutions.** Along an `EVI_0` solution `u` of a lower
semicontinuous energy `φ`, `φ (u t)` converges in `EReal` to `⨅ z, φ z` as `t → ∞`. -/
theorem IsEVISolution.tendsto_apply_iInf_of_zero [PseudoMetricSpace X] {φ : X → EReal}
    {u : ℝ → X} (hu : IsEVISolution 0 φ u) (hlsc : LowerSemicontinuous φ) :
    Tendsto (fun t ↦ φ (u t)) atTop (𝓝 (⨅ z, φ z)) := by
  set ψ : ℝ → EReal := fun t ↦ φ (u (max t 1))
  have hψ_anti : Antitone ψ := fun s t hst ↦ hu.antitoneOn hlsc
    (lt_of_lt_of_le one_pos (le_max_right s 1)) (lt_of_lt_of_le one_pos (le_max_right t 1))
    (max_le_max hst le_rfl)
  have hlim := (tendsto_atTop_iInf hψ_anti).congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ congrArg (fun r ↦ φ (u r)) (max_eq_left ht))
  suffices h_eq : (⨅ t, ψ t) = ⨅ z, φ z by rwa [← h_eq]
  refine le_antisymm (le_iInf fun z ↦ ?_) (le_iInf fun t ↦ iInf_le φ (u (max t 1)))
  rcases eq_or_ne (φ z) ⊤ with hz | hz
  · rw [hz]; exact le_top
  have hz_bot : φ z ≠ ⊥ := ne_bot_of_nonempty_eviDomain hlsc ⟨u 0, hu.apply_mem_eviDomain le_rfl⟩ z
  have h0 : Tendsto (fun t : ℝ ↦ (φ z).toReal + dist (u 0) z ^ 2 / (2 * t))
      atTop (𝓝 (φ z).toReal) := by
    have h1 : (fun t : ℝ ↦ (φ z).toReal + dist (u 0) z ^ 2 / (2 * t)) =
        fun t ↦ (φ z).toReal + (dist (u 0) z ^ 2 / 2) * t⁻¹ := by ext t; ring
    rw [h1]; simpa using
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have hlim_rhs : Tendsto (fun t : ℝ ↦ φ z + ((dist (u 0) z ^ 2 / (2 * t) : ℝ) : EReal))
      atTop (𝓝 (φ z)) := by
    rw [← EReal.coe_toReal hz hz_bot]
    exact ((continuous_coe_real_ereal.tendsto _).comp h0).congr fun _ ↦ by simp [EReal.coe_add]
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  have hsub := hu.apply_sub_le_dist_sq_div_two_mul hlsc hz ht; dsimp only
  rw [← EReal.coe_toReal (hu.apply_ne_top ht) (hu.apply_ne_bot ht),
    ← EReal.coe_toReal hz hz_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- Real-valued version of `IsEVISolution.tendsto_apply_iInf_of_zero` when `φ` is bounded below. -/
theorem IsEVISolution.tendsto_toReal_iInf_of_zero [PseudoMetricSpace X] {φ : X → EReal}
    {u : ℝ → X} (hu : IsEVISolution 0 φ u) (hlsc : LowerSemicontinuous φ)
    {c : ℝ} (hlow : ∀ z, (c : EReal) ≤ φ z) :
    Tendsto (fun t ↦ (φ (u t)).toReal) atTop (𝓝 ((⨅ z, φ z).toReal)) :=
  (EReal.tendsto_toReal (ne_top_of_le_ne_top (hu.apply_ne_top one_pos) (iInf_le φ (u 1)))
    (ne_of_gt ((EReal.bot_lt_coe c).trans_le (le_iInf hlow)))).comp
    (hu.tendsto_apply_iInf_of_zero hlsc)

/-- **Squared-slope bound by mid-interval energy drop (`λ = 0`).** -/
theorem GeodesicallyConvex.descendingSlope_sq_le_two_div_mul_sub [MetricSpace X] {φ : X → EReal}
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution 0 φ u) {t : ℝ} (ht : 0 < t) :
    (descendingSlope φ (u t)).toReal ^ 2 ≤
      2 / t * ((φ (u (t / 2))).toReal - (φ (u t)).toReal) := by
  have ht2 : 0 < t / 2 := half_pos ht; have hle : t / 2 ≤ t := half_le_self ht.le
  have heq := hu.apply_eq_add_dissipation hlsc ht2 hle
  have hStop : descendingSlope φ (u t) ≠ ⊤ := hu.descendingSlope_ne_top hlsc ht
  set S : ℝ := (descendingSlope φ (u t)).toReal; have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hdiss_ge : ENNReal.ofReal (t / 2 * S ^ 2) ≤
      dissipation 2 2 (descendingSlope φ) u (t / 2) t := by
    have hae : ∀ᵐ r ∂volume.restrict (Ι (t / 2) t), ENNReal.ofReal (S ^ 2) ≤
        metricDerivative u r ^ (2 : ℝ) / ENNReal.ofReal 2 +
          descendingSlope φ (u r) ^ (2 : ℝ) / ENNReal.ofReal 2 := by
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hle]
      filter_upwards [hu.ae_descendingSlope_eq_metricDerivative hlsc] with r hr hrI
      have hr0 : 0 < r := ht2.trans hrI.1
      rw [← hr hr0, Real.HolderConjugate.two_two.div_add_div_ennreal]
      have hmono := hconv.antitoneOn_descendingSlope_of_isEVISolution_zero hlsc hu hr0 ht hrI.2
      dsimp only at hmono; rw [← ENNReal.ofReal_toReal hStop] at hmono
      rw [ENNReal.ofReal_pow hS0, ← ENNReal.rpow_two (ENNReal.ofReal S)]
      exact ENNReal.rpow_le_rpow hmono zero_le_two
    rw [((hu.isCurveOfMaximalSlope hlsc).absolutelyContinuousOnInterval ht2
      ht).dissipation_eq_lintegral Real.HolderConjugate.two_two]
    calc ENNReal.ofReal (t / 2 * S ^ 2)
        = ∫⁻ _ in Ι (t / 2) t, ENNReal.ofReal (S ^ 2) := by
          rw [setLIntegral_const, uIoc_of_le hle, Real.volume_Ioc, show t - t / 2 = t / 2 by ring,
            ← ENNReal.ofReal_mul (sq_nonneg S), mul_comm]
      _ ≤ _ := lintegral_mono_ae hae
  have hD_ne_top : dissipation 2 2 (descendingSlope φ) u (t / 2) t ≠ ∞ := fun hinf ↦
    hu.apply_ne_top ht2 <| by
      rwa [hinf, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hu.apply_ne_bot ht)] at heq
  have hdiss_real : t / 2 * S ^ 2 ≤ (dissipation 2 2 (descendingSlope φ) u (t / 2) t).toReal := by
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ t / 2 * S ^ 2)] using
      ENNReal.toReal_mono hD_ne_top hdiss_ge
  rw [← EReal.coe_toReal (hu.apply_ne_top ht2) (hu.apply_ne_bot ht2),
    ← EReal.coe_toReal (hu.apply_ne_top ht) (hu.apply_ne_bot ht),
    ← EReal.coe_ennreal_toReal hD_ne_top, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith

/-- **`O(1/t^2)` squared-slope decay for `EVI_0` solutions.** -/
theorem GeodesicallyConvex.descendingSlope_sq_le_of_zero [MetricSpace X] {φ : X → EReal}
    (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution 0 φ u) {y : X} (hy : φ y ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    (descendingSlope φ (u t)).toReal ^ 2 ≤
      2 * dist (u 0) y ^ 2 / t ^ 2 + 2 / t * max ((φ y).toReal - (φ (u t)).toReal) 0 := by
  have h1 := hconv.descendingSlope_sq_le_two_div_mul_sub hlsc hu ht
  have h2 := hu.apply_sub_le_dist_sq_div_two_mul hlsc hy (half_pos ht)
  rw [show 2 * (t / 2) = t by ring] at h2
  have hdrop : (φ (u (t / 2))).toReal - (φ (u t)).toReal ≤
      dist (u 0) y ^ 2 / t + max ((φ y).toReal - (φ (u t)).toReal) 0 := by
    linarith [le_max_left ((φ y).toReal - (φ (u t)).toReal) 0]
  exact h1.trans ((mul_le_mul_of_nonneg_left hdrop (by positivity)).trans_eq (by field_simp))

/-- **Existence, uniqueness, and quadratic growth of global minimizers for `λ > 0`.** -/
theorem existsUnique_isMin_of_nonempty_eviDomain [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hne : (eviDomain lam φ).Nonempty) :
    ∃! x_star : X, (∀ y : X, φ x_star ≤ φ y) ∧
      x_star ∈ eviDomain lam φ ∧ φ x_star ≠ ⊤ ∧ φ x_star ≠ ⊥ ∧
      (∀ t : ℝ≥0, eviFlow lam φ t x_star = x_star) ∧
      ∀ y : X, φ y ≠ ⊤ → lam / 2 * dist y x_star ^ 2 ≤ (φ y).toReal - (φ x_star).toReal := by
  obtain ⟨x₀, hx₀⟩ := hne; have hbot := ne_bot_of_nonempty_eviDomain hlsc ⟨x₀, hx₀⟩
  obtain ⟨B, hB_bd⟩ : ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ≥0) 1, dist x₀ (eviFlow lam φ s x₀) ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      (continuous_const.dist (continuous_eviFlow (lam := lam) (φ := φ) x₀)).continuousOn
    exact ⟨max B 0, fun s hs ↦ (hB (mem_image_of_mem _ hs)).trans (le_max_left _ _)⟩
  have hcauchy_nat : CauchySeq (fun n : ℕ ↦ eviFlow lam φ n x₀) :=
    cauchySeq_of_le_geometric (Real.exp (-lam)) (dist x₀ (eviFlow lam φ 1 x₀))
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam)) fun n ↦ by
        rw [Nat.cast_add, Nat.cast_one, eviFlow_add hlsc]
        refine (dist_eviFlow_le hlsc hx₀ (mapsTo_eviFlow 1 hx₀) n).trans_eq ?_
        rw [NNReal.coe_natCast, mul_comm _ (dist _ _), ← Real.exp_natCast_mul]; congr 2; ring
  obtain ⟨x_star, hx_nat⟩ := cauchySeq_tendsto_of_complete hcauchy_nat
  have hx_lim : Tendsto (fun t : ℝ≥0 ↦ eviFlow lam φ t x₀) atTop (𝓝 x_star) := by
    have hfl_top : Tendsto (fun t : ℝ≥0 ↦ (⌊(t : ℝ)⌋₊ : ℕ)) atTop atTop := tendsto_atTop.2 fun n ↦
      (eventually_ge_atTop (n : ℝ≥0)).mono fun t ht ↦ Nat.le_floor (by exact_mod_cast ht)
    have hrem0 : Tendsto (fun t : ℝ≥0 ↦
        dist (eviFlow lam φ t x₀) (eviFlow lam φ (⌊(t : ℝ)⌋₊ : ℕ) x₀)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-lam) ^ n * B) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam))).mul_const B
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_) (hexp0.comp hfl_top)
      set N : ℕ := ⌊(t : ℝ)⌋₊
      have hN_le : (N : ℝ≥0) ≤ t := by exact_mod_cast Nat.floor_le t.val_nonneg
      have hδ_le : t - N ≤ 1 := by
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hN_le, NNReal.coe_natCast, NNReal.coe_one]
        exact (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one (t : ℝ))).le
      rw [dist_comm, ← add_tsub_cancel_of_le hN_le, eviFlow_add hlsc]
      refine (dist_eviFlow_le hlsc hx₀ (mapsTo_eviFlow (t - N) hx₀) N).trans ?_
      dsimp only [Function.comp_def]
      rw [add_tsub_cancel_of_le hN_le, NNReal.coe_natCast,
        show Real.exp (-(lam * (N : ℝ))) = Real.exp (-lam) ^ N by
          rw [← Real.exp_natCast_mul]; ring_nf]
      exact mul_le_mul_of_nonneg_left (hB_bd (t - N) ⟨zero_le, hδ_le⟩)
        (pow_nonneg (Real.exp_pos _).le _)
    exact tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun t ↦ dist_triangle _ (eviFlow lam φ (⌊(t : ℝ)⌋₊ : ℕ) x₀) _)
      (by simpa using hrem0.add (tendsto_iff_dist_tendsto_zero.1 (hx_nat.comp hfl_top)))
  have hx_mem : x_star ∈ eviDomain lam φ := (isClosed_eviDomain hlsc).mem_of_tendsto hx_lim
    (Eventually.of_forall fun t ↦ mapsTo_eviFlow t hx₀)
  have hx_fix (h : ℝ≥0) : eviFlow lam φ h x_star = x_star := by
    have h1 : Tendsto (fun t : ℝ≥0 ↦ eviFlow lam φ h (eviFlow lam φ t x₀)) atTop
        (𝓝 (eviFlow lam φ h x_star)) :=
      ((lipschitzOnWith_eviFlow hlsc h).continuousOn.continuousWithinAt hx_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
          (Eventually.of_forall fun t ↦ mapsTo_eviFlow t hx₀))
    have hadd_top : Tendsto (fun t : ℝ≥0 ↦ h + t) atTop atTop :=
      tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (b - h)).mono fun t ht ↦ tsub_le_iff_left.1 ht
    exact tendsto_nhds_unique h1 ((by ext t; rw [eviFlow_add hlsc] :
        (fun t : ℝ≥0 ↦ eviFlow lam φ h (eviFlow lam φ t x₀)) =
          fun t ↦ eviFlow lam φ (h + t) x₀) ▸ hx_lim.comp hadd_top)
  have hconst_evi : IsEVISolution lam φ (fun _ ↦ x_star) :=
    (isEVISolution_eviFlow hx_mem).congr fun t _ht ↦ by simp [hx_fix t.toNNReal]
  have hx_top : φ x_star ≠ ⊤ := hconst_evi.apply_ne_top one_pos
  have hx_bot : φ x_star ≠ ⊥ := hconst_evi.apply_ne_bot one_pos
  have hquad : ∀ y : X, φ y ≠ ⊤ →
      lam / 2 * dist y x_star ^ 2 ≤ (φ y).toReal - (φ x_star).toReal := fun y hy ↦ by
    have hle := hconst_evi.limsup_slope_add_le hy one_pos
    have hzero : (fun s ↦ ((slope (fun _ : ℝ ↦ dist x_star y ^ 2 / 2) 1 s : ℝ) : EReal)) =
        fun _ ↦ (0 : EReal) := by ext s; simp [slope_def_field]
    rw [hzero, limsup_const, zero_add, ← EReal.coe_toReal hy (hbot y),
      ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff, dist_comm] at hle
    linarith
  have hx_min : ∀ y : X, φ x_star ≤ φ y := fun y ↦ by
    rcases eq_or_ne (φ y) ⊤ with hy | hy
    · rw [hy]; exact le_top
    · rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy (hbot y), EReal.coe_le_coe_iff]
      nlinarith [hquad y hy, sq_nonneg (dist y x_star)]
  refine ⟨x_star, ⟨hx_min, hx_mem, hx_top, hx_bot, hx_fix, hquad⟩, fun z hz ↦ ?_⟩
  have hz_le : φ z ≤ φ x_star := hz.1 x_star
  have hz_top : φ z ≠ ⊤ := ne_top_of_le_ne_top hx_top hz_le; have hqz := hquad z hz_top
  rw [← EReal.coe_toReal hz_top (hbot z), ← EReal.coe_toReal hx_top hx_bot,
    EReal.coe_le_coe_iff] at hz_le
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))

/-- On a complete metric space with `0 < lam` and nonempty `eviDomain lam φ`, any global minimizer
`x_star` of a lower semicontinuous `φ` lies in `eviDomain lam φ`, is fixed by `eviFlow lam φ`, and
satisfies quadratic growth. -/
theorem mem_eviDomain_of_isMin [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hne : (eviDomain lam φ).Nonempty) {x_star : X} (hmin : ∀ y : X, φ x_star ≤ φ y) :
    x_star ∈ eviDomain lam φ ∧ (∀ t : ℝ≥0, eviFlow lam φ t x_star = x_star) ∧
      ∀ y : X, φ y ≠ ⊤ → lam / 2 * dist y x_star ^ 2 ≤ (φ y).toReal - (φ x_star).toReal := by
  obtain ⟨z, ⟨_, hz_mem, hz_top, -, hz_fix, hz_quad⟩, -⟩ :=
    existsUnique_isMin_of_nonempty_eviDomain hlam hlsc hne
  have hbot := ne_bot_of_nonempty_eviDomain hlsc hne; have hx_le : φ x_star ≤ φ z := hmin z
  have hx_top : φ x_star ≠ ⊤ := ne_top_of_le_ne_top hz_top hx_le; have hqx := hz_quad x_star hx_top
  rw [← EReal.coe_toReal hx_top (hbot x_star), ← EReal.coe_toReal hz_top (hbot z),
    EReal.coe_le_coe_iff] at hx_le
  obtain rfl : x_star = z :=
    dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
  exact ⟨hz_mem, hz_fix, hz_quad⟩

/-- **Exponential state convergence to the global minimizer for `λ > 0`.** -/
theorem IsEVISolution.dist_le_exp_of_isMin [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution lam φ u) {x_star : X} (hmin : ∀ y : X, φ x_star ≤ φ y)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (u t) x_star ≤ Real.exp (-(lam * t)) * dist (u 0) x_star := by
  obtain ⟨hx_mem, hx_fix, -⟩ :=
    mem_eviDomain_of_isMin hlam hlsc ⟨u 0, hu.apply_mem_eviDomain le_rfl⟩ hmin
  simpa using hu.dist_le ((isEVISolution_eviFlow hx_mem).congr (v := fun _ ↦ x_star)
    fun r _hr ↦ by simp [hx_fix r.toNNReal]) hlsc ht

/-- **Regularized exponential energy decay for `λ > 0`.** -/
theorem IsEVISolution.apply_sub_le_exp_of_isMin [MetricSpace X]
    {lam : ℝ} (hlam : 0 < lam) {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution lam φ u) {x_star : X} (hmin : ∀ y : X, φ x_star ≤ φ y)
    {t : ℝ} (ht : 0 < t) :
    (φ (u t)).toReal - (φ x_star).toReal ≤
      lam / (2 * (Real.exp (lam * t) - 1)) * dist (u 0) x_star ^ 2 := by
  have hbot := ne_bot_of_nonempty_eviDomain hlsc ⟨u 0, hu.apply_mem_eviDomain le_rfl⟩
  have hx_top : φ x_star ≠ ⊤ := ne_top_of_le_ne_top (hu.apply_ne_top ht) (hmin (u t))
  have hreg := hu.apply_le hlsc (y := x_star) ht
  have hint : ∫ r in 0..t, Real.exp (lam * r) = (Real.exp (lam * t) - 1) / lam := by
    rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) hlam.ne', integral_exp,
      mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
  have hexp_pos : 0 < Real.exp (lam * t) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hlam ht))
  rw [hint, ← EReal.coe_toReal (hu.apply_ne_top ht) (hu.apply_ne_bot ht),
    ← EReal.coe_toReal hx_top (hbot x_star), ← EReal.coe_add, EReal.coe_le_coe_iff] at hreg
  have hsub : (φ (u t)).toReal - (φ x_star).toReal ≤
      (dist (u 0) x_star ^ 2 - Real.exp (lam * t) * dist (u t) x_star ^ 2) /
        (2 * ((Real.exp (lam * t) - 1) / lam)) := by linarith
  exact hsub.trans
    ((div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans_eq
      (by field_simp))

/-- **Metric Polyak–Łojasiewicz inequality (`ℝ≥0∞` form).** If `0 < lam`, `φ` is `lam`-geodesically
convex, and `x_star` has finite energy, then for every `x` with `φ x ≠ ⊤` (in particular at any
global minimizer `x_star`), `(φ x - φ x_star).toENNReal ≤ descendingSlope φ x ^ 2 / (2 * lam)`. -/
theorem GeodesicallyConvex.sub_le_descendingSlope_sq_div_two_mul [MetricSpace X]
    {lam : ℝ} (hlam : 0 < lam) {φ : X → EReal} (hconv : GeodesicallyConvex lam φ)
    {x_star : X} (hx_top : φ x_star ≠ ⊤) (hx_bot : φ x_star ≠ ⊥) {x : X} (hx : φ x ≠ ⊤) :
    (φ x - φ x_star).toENNReal ≤ descendingSlope φ x ^ 2 / ENNReal.ofReal (2 * lam) := by
  rcases eq_or_ne (descendingSlope φ x) ⊤ with hS | hS
  · rw [hS, ENNReal.top_pow two_ne_zero, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  rcases eq_or_ne (φ x) ⊥ with hxb | hxb
  · simp [hxb]
  rcases eq_or_ne x x_star with rfl | hne
  · simp [EReal.sub_self hx_top hx_bot]
  have hmul := (ENNReal.div_le_iff (edist_pos.2 hne).ne' (edist_ne_top x x_star)).1
    (hconv.le_descendingSlope hx x_star)
  set S : ℝ := (descendingSlope φ x).toReal; have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  rw [← EReal.coe_toReal hx hxb, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub,
    ← EReal.coe_add, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hS, edist_dist,
    ← ENNReal.ofReal_mul hS0, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS0 dist_nonneg)] at hmul
  rw [← EReal.coe_toReal hx hxb, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub,
    EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_pow hS0,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2
    (by nlinarith [sq_nonneg (S - lam * dist x x_star)]))

/-- **Metric Polyak–Łojasiewicz inequality (real-valued form).** -/
theorem GeodesicallyConvex.toReal_sub_le_toReal_descendingSlope_sq_div [MetricSpace X]
    {lam : ℝ} (hlam : 0 < lam) {φ : X → EReal} (hconv : GeodesicallyConvex lam φ)
    {x_star : X} (hx_top : φ x_star ≠ ⊤) (hx_bot : φ x_star ≠ ⊥)
    {x : X} (hx : φ x ≠ ⊤) (hxb : φ x ≠ ⊥) (hS : descendingSlope φ x ≠ ⊤) :
    (φ x).toReal - (φ x_star).toReal ≤ (descendingSlope φ x).toReal ^ 2 / (2 * lam) := by
  have h := hconv.sub_le_descendingSlope_sq_div_two_mul hlam hx_top hx_bot hx
  rwa [← EReal.coe_toReal hx hxb, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub,
    EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hS,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

/-- **Exponential `e^{-2λ(t - t₀)}` energy decay along `EVI_λ` trajectories (`λ > 0`).** Notice that
geodesic convexity is *not* required: the `EVI_λ` differential inequality tested at `x_star`
directly implies the Polyak–Łojasiewicz differential inequality along the trajectory. -/
theorem IsEVISolution.sub_le_exp_mul_sub [MetricSpace X] {lam : ℝ} (hlam : 0 < lam)
    {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {u : ℝ → X} (hu : IsEVISolution lam φ u)
    {x_star : X} (hmin : ∀ y : X, φ x_star ≤ φ y) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (φ (u t)).toReal - (φ x_star).toReal ≤
      Real.exp (-(2 * lam * (t - t₀))) * ((φ (u t₀)).toReal - (φ x_star).toReal) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hx_top : φ x_star ≠ ⊤ := ne_top_of_le_ne_top (hu.apply_ne_top ht₀) (hmin (u t₀))
  have hx_bot := ne_bot_of_nonempty_eviDomain hlsc ⟨u 0, hu.apply_mem_eviDomain le_rfl⟩ x_star
  have hae_pl : ∀ᵐ r, 0 < r →
      2 * lam * ((φ (u r)).toReal - (φ x_star).toReal) ≤ (descendingSlope φ (u r)).toReal ^ 2 := by
    filter_upwards [hu.ae_descendingSlope_eq_metricDerivative hlsc] with r hsl hr0
    set S := (descendingSlope φ (u r)).toReal
    have hmd_eq : metricDerivative u r = ENNReal.ofReal S := by
      rw [← hsl hr0, ENNReal.ofReal_toReal (hu.descendingSlope_ne_top hlsc hr0)]
    have hpl_eps : ∀ ε > 0, (φ (u r)).toReal - (φ x_star).toReal ≤
        (S + ε) * dist (u r) x_star - lam / 2 * dist (u r) x_star ^ 2 := fun ε hε ↦ by
      have hlim_lt : limsup (fun σ ↦ edist (u σ) (u r) / edist σ r) (𝓝[>] r) <
          ENNReal.ofReal (S + ε) := (limsup_le_limsup_of_le (nhdsGT_le_nhdsNE r)).trans_lt
        (metricDerivative_def u r ▸ hmd_eq ▸
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
      have hK_ev : ∀ᶠ σ in 𝓝[>] r, dist (u σ) (u r) ≤ (S + ε) * (σ - r) := by
        filter_upwards [eventually_lt_of_limsup_lt hlim_lt, self_mem_nhdsWithin] with σ hσ
          (hσr : r < σ)
        rw [edist_dist, edist_dist, Real.dist_eq, abs_of_pos (sub_pos.2 hσr),
          ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.2 (sub_pos.2 hσr)).ne')
            (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity : 0 ≤ S + ε),
          ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) (sub_pos.2 hσr))] at hσ
        exact hσ.le
      have hsub := hu.apply_sub_le_of_eventually_dist_le hr0 hK_ev x_star
      rw [← EReal.coe_toReal (hu.apply_ne_top hr0) (hu.apply_ne_bot hr0),
        ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
      linarith
    have hc : ContinuousAt
        (fun ε : ℝ ↦ (S + ε) * dist (u r) x_star - lam / 2 * dist (u r) x_star ^ 2) 0 := by fun_prop
    have hpl_lim : (φ (u r)).toReal - (φ x_star).toReal ≤
        S * dist (u r) x_star - lam / 2 * dist (u r) x_star ^ 2 :=
      ge_of_tendsto (by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
        (eventually_nhdsWithin_of_forall fun ε hε ↦ hpl_eps ε hε)
    nlinarith [sq_nonneg (S - lam * dist (u r) x_star)]
  set g : ℝ → ℝ := fun s ↦ (φ (u (-s))).toReal - (φ x_star).toReal
  have hg_mono : MonotoneOn g (Icc (-t) (-t₀)) := fun a ha b hb hab ↦ sub_le_sub_right
    (EReal.toReal_le_toReal
      (hu.antitoneOn hlsc (mem_Ioi.2 (by linarith [hb.2])) (mem_Ioi.2 (by linarith [ha.2]))
        (neg_le_neg hab))
      (hu.apply_ne_bot (by linarith [ha.2])) (hu.apply_ne_top (by linarith [hb.2]))) _
  have hg_nonneg : 0 ≤ g (-t) := by
    dsimp [g]; rw [neg_neg]
    exact sub_nonneg.2 (EReal.toReal_le_toReal (hmin (u t)) hx_bot (hu.apply_ne_top ht_pos))
  have hae_neg : ∀ᵐ s, s ∈ Ioo (-t) (-t₀) → 2 * lam * g s ≤ deriv g s := by
    have hmp : MeasurePreserving (fun s : ℝ ↦ -s) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self _⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae (hu.ae_hasDerivAt_toReal hlsc),
      hmp.quasiMeasurePreserving.ae hae_pl] with s hs_der hs_pl hsI
    have hs_pos : 0 < -s := by linarith [hsI.2]
    have hd_comp : HasDerivAt g ((descendingSlope φ (u (-s))).toReal ^ 2) s := by
      simpa [g] using ((hs_der hs_pos).comp s (hasDerivAt_neg s)).sub_const (φ x_star).toReal
    rw [hd_comp.deriv]; exact hs_pl hs_pos
  have hgr := mul_exp_integral_le_of_mul_le_deriv (neg_le_neg ht) hg_mono hg_nonneg hae_neg
  simp only [g, neg_neg, intervalIntegral.integral_const, smul_eq_mul] at hgr
  rw [show (-t₀ - -t) * (2 * lam) = 2 * lam * (t - t₀) by ring] at hgr
  have hmul := mul_le_mul_of_nonneg_left hgr (Real.exp_pos (-(2 * lam * (t - t₀)))).le
  rwa [← mul_assoc, mul_comm (Real.exp _) (_ - _), mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one] at hmul

/-- **Exponential `e^{-2λt}` energy decay from `t = 0` when `φ (u 0) ≠ ⊤`.** -/
theorem IsEVISolution.sub_le_exp_mul_sub_zero [MetricSpace X] {lam : ℝ} (hlam : 0 < lam)
    {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {u : ℝ → X} (hu : IsEVISolution lam φ u)
    {x_star : X} (hmin : ∀ y : X, φ x_star ≤ φ y) (hu0 : φ (u 0) ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    (φ (u t)).toReal - (φ x_star).toReal ≤
      Real.exp (-(2 * lam * t)) * ((φ (u 0)).toReal - (φ x_star).toReal) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hc : Continuous fun ε : ℝ ↦
      Real.exp (-(2 * lam * (t - ε))) * ((φ (u 0)).toReal - (φ x_star).toReal) := by fun_prop
  refine ge_of_tendsto
    (by simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
  filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε ⟨hε0, hεt⟩
  exact (hu.sub_le_exp_mul_sub hlam hlsc hmin hε0 hεt.le).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hu.toReal_apply_le_zero hlsc hu0 hε0) _)
      (Real.exp_pos _).le)

/-- **Full trajectory convergence for `λ = 0` on compact metric spaces.** -/
theorem IsEVISolution.tendsto_atTop_of_compactSpace_of_unique_min [PseudoMetricSpace X]
    [CompactSpace X] {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution 0 φ u) {x_star : X}
    (huniq : ∀ y : X, y ≠ x_star → φ x_star < φ y) :
    Tendsto u atTop (𝓝 x_star) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun w hw ↦ ?_
  by_contra hne; obtain ⟨r, hxr, hrw⟩ := EReal.lt_iff_exists_real_btwn.1 (huniq w hne)
  obtain ⟨t, ht_lt, ht_gt⟩ := (((hu.tendsto_apply_iInf_of_zero hlsc).eventually
    (gt_mem_nhds ((iInf_le φ x_star).trans_lt hxr))).and_frequently
    (hw.frequently ((hlsc.isOpen_preimage (r : EReal)).mem_nhds hrw))).exists
  exact (ht_lt.trans ht_gt).false

end DecayRatesAndConvergence

/-! ### Positive-time maximal slope characterization of EVI_λ flows -/

section EDIToEVI

variable {X : Type*} [MetricSpace X]

private lemma tendsto_dist_eviFlow_div_zero {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    {γ : ℝ → X} {r : ℝ} (hdom : γ r ∈ eviDomain lam φ) (hφr : φ (γ r) ≠ ⊤)
    (hφ_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), φ (γ (r + h)) ≠ ⊤) (hStop : descendingSlope φ (γ r) ≠ ⊤)
    (hmd : Tendsto (fun h : ℝ ↦ dist (γ r) (γ (r + h)) / h) (𝓝[>] 0)
      (𝓝 ((descendingSlope φ (γ r)).toReal)))
    (hder : Tendsto (fun h : ℝ ↦ ((φ (γ (r + h))).toReal - (φ (γ r)).toReal) / h) (𝓝[>] 0)
      (𝓝 (-(descendingSlope φ (γ r)).toReal ^ 2))) :
    Tendsto (fun h : ℝ ↦ dist (eviFlow lam φ h.toNNReal (γ r)) (γ (r + h)) / h) (𝓝[>] 0)
      (𝓝 0) := by
  set S : ℝ := (descendingSlope φ (γ r)).toReal; have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  set v : ℝ → X := fun s ↦ eviFlow lam φ s.toNNReal (γ r)
  have hv_evi : IsEVISolution lam φ v := isEVISolution_eviFlow hdom
  have hv0 : v 0 = γ r := by simp [v]
  set C : ℝ := max (-lam) 0 / 2; have hC0 : 0 ≤ C := div_nonneg (le_max_right _ _) zero_le_two
  have hstep_drop {s : ℝ} (hs : 0 < s) (hlam_s : 0 < 1 + lam * s / 2) :
      (φ (γ r)).toReal - (φ (v s)).toReal ≤
        S ^ 2 / (1 + lam * s / 2) * s + C * (S / (1 + lam * s / 2)) ^ 2 * s ^ 2 := by
    have hd : dist (γ r) (v s) ≤ S / (1 + lam * s / 2) * s := by
      simpa [hv0] using hconv.dist_add_le_of_isEVISolution hlsc hv_evi le_rfl hs
        (hv0 ▸ hφr) (hv0 ▸ hStop) hlam_s
    rcases eq_or_ne (γ r) (v s) with heq | hne
    · rw [← heq, sub_self]; positivity
    have hmul := (ENNReal.div_le_iff (edist_pos.2 hne).ne' (edist_ne_top _ _)).1
      (hconv.le_descendingSlope hφr (v s))
    rw [← EReal.coe_toReal hφr (hbot _), ← EReal.coe_toReal (hv_evi.apply_ne_top hs) (hbot _),
      ← EReal.coe_sub, ← EReal.coe_add, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hStop,
      edist_dist, ← ENNReal.ofReal_mul hS0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS0 dist_nonneg)] at hmul
    calc (φ (γ r)).toReal - (φ (v s)).toReal
        ≤ S * (S / (1 + lam * s / 2) * s) + C * dist (γ r) (v s) ^ 2 := by
          dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left hd hS0, le_max_left (-lam) 0,
            sq_nonneg (dist (γ r) (v s))]
      _ ≤ S * (S / (1 + lam * s / 2) * s) + C * (S / (1 + lam * s / 2) * s) ^ 2 := by gcongr
      _ = S ^ 2 / (1 + lam * s / 2) * s + C * (S / (1 + lam * s / 2)) ^ 2 * s ^ 2 := by ring
  set K : ℝ → ℝ := fun h ↦ Real.exp (|lam| * h) * (S ^ 2 / (1 - |lam| * h / 2) +
    C * (S / (1 - |lam| * h / 2)) ^ 2 * h)
  have hsq_bd : ∀ᶠ h in 𝓝[>] (0 : ℝ), Real.exp (lam * h) * (dist (v h) (γ (r + h)) ^ 2 /
      (2 * h ^ 2)) ≤ (dist (γ r) (γ (r + h)) / h) ^ 2 / 2 +
      ((∫ τ in 0..h, Real.exp (lam * τ)) / h) * (((φ (γ (r + h))).toReal - (φ (γ r)).toReal) / h) +
      K h / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (|lam| + 1)⁻¹), hφ_ev] with h
      ⟨hh0, hh1⟩ hφrh
    have hmul_abs := mul_lt_mul_of_pos_left hh1 (by positivity : (0 : ℝ) < |lam| + 1)
    rw [mul_inv_cancel₀ (by positivity)] at hmul_abs
    have hden_pos : 0 < 1 - |lam| * h / 2 := by nlinarith [abs_nonneg lam, hh0]
    set y := γ (r + h); set Δ := (φ y).toReal - (φ (γ r)).toReal
    set F : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * (dist (v s) y ^ 2 / 2)
    have hF_eps {ε : ℝ} (hε0 : 0 < ε) (hεh : ε < h) :
        F h - F ε ≤ (∫ s in ε..h, Real.exp (lam * s)) * Δ + K h * (h ^ 2 - ε ^ 2) / 2 := by
      have hv_ac : AbsolutelyContinuousOnInterval v ε h :=
        (hv_evi.locallyLipschitzOn hlsc).comp_absolutelyContinuousOnInterval
          (fun s hs ↦ by rw [uIcc_of_le hεh.le] at hs; exact hε0.trans_le hs.1)
          (ContDiff.contDiffOn contDiff_id).absolutelyContinuousOnInterval
      have hd_ac : AbsolutelyContinuousOnInterval (fun s ↦ dist (v s) y) ε h := by
        simpa only [Function.comp_def, dist_comm y] using
          (LipschitzWith.dist_right y).comp_absolutelyContinuousOnInterval hv_ac
      have hsq_ac : AbsolutelyContinuousOnInterval (fun s ↦ dist (v s) y ^ 2 / 2) ε h :=
        hd_ac.comp_of_contDiffAt (φ := fun x : ℝ ↦ x ^ 2 / 2) fun _ _ ↦
          ((contDiffAt_id.pow 2).div_const 2)
      have hF_ac : AbsolutelyContinuousOnInterval F ε h :=
        (Real.contDiff_exp.comp (contDiff_const.mul
          contDiff_id)).contDiffOn.absolutelyContinuousOnInterval.mul hsq_ac
      have hae_le : deriv F ≤ᵐ[volume.restrict (Ioc ε h)]
          fun s ↦ Real.exp (lam * s) * Δ + K h * s := by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hsq_ac.ae_differentiableAt] with s hsq_d hsI
        have hs_pos : 0 < s := hε0.trans hsI.1
        have hd_sq : HasDerivAt (fun σ ↦ dist (v σ) y ^ 2 / 2)
            (deriv (fun σ ↦ dist (v σ) y ^ 2 / 2) s) s :=
          (hsq_d (uIcc_of_le hεh.le ▸ Ioc_subset_Icc_self hsI)).hasDerivAt
        have hexp_d : HasDerivAt (fun σ ↦ Real.exp (lam * σ)) (lam * Real.exp (lam * s)) s := by
          simpa [mul_comm] using (hasDerivAt_id s |>.const_mul lam).exp
        have hF_d : deriv F s = Real.exp (lam * s) *
            (deriv (fun σ ↦ dist (v σ) y ^ 2 / 2) s + lam * (dist (v s) y ^ 2 / 2)) := by
          have hFd : HasDerivAt F (lam * Real.exp (lam * s) * (dist (v s) y ^ 2 / 2) +
              Real.exp (lam * s) * deriv (fun σ ↦ dist (v σ) y ^ 2 / 2) s) s := hexp_d.mul hd_sq
          rw [hFd.deriv]; ring
        have hsl_tend : Tendsto (fun σ ↦ ((slope (fun τ ↦ dist (v τ) y ^ 2 / 2) s σ : ℝ) : EReal))
            (𝓝[>] s) (𝓝 ((deriv (fun σ ↦ dist (v σ) y ^ 2 / 2) s : ℝ) : EReal)) :=
          (continuous_coe_real_ereal.tendsto _).comp
            ((hasDerivAt_iff_tendsto_slope.1 hd_sq).mono_left (nhdsGT_le_nhdsNE s))
        have hevi_s := hv_evi.limsup_slope_add_le hφrh hs_pos
        rw [hsl_tend.limsup_eq, ← EReal.coe_add, ← EReal.coe_toReal hφrh (hbot y),
          ← EReal.coe_toReal (hv_evi.apply_ne_top hs_pos) (hbot _), ← EReal.coe_sub,
          EReal.coe_le_coe_iff] at hevi_s
        have hlam_s : 1 - |lam| * h / 2 ≤ 1 + lam * s / 2 := by
          linarith [mul_le_mul_of_nonneg_right (neg_abs_le lam) hs_pos.le,
            mul_le_mul_of_nonneg_left hsI.2 (abs_nonneg lam)]
        have hdrop := hstep_drop hs_pos (hden_pos.trans_le hlam_s)
        have hSdiv : S / (1 + lam * s / 2) ≤ S / (1 - |lam| * h / 2) :=
          div_le_div_of_nonneg_left hS0 hden_pos hlam_s
        have hS2div : S ^ 2 / (1 + lam * s / 2) ≤ S ^ 2 / (1 - |lam| * h / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg S) hden_pos hlam_s
        set Q : ℝ := S ^ 2 / (1 - |lam| * h / 2) + C * (S / (1 - |lam| * h / 2)) ^ 2 * h
        have hdrop' : (φ (γ r)).toReal - (φ (v s)).toReal ≤ Q * s := by
          have hs2 : s ^ 2 ≤ h * s := by rw [sq]; exact mul_le_mul_of_nonneg_right hsI.2 hs_pos.le
          have hpow : (S / (1 + lam * s / 2)) ^ 2 ≤ (S / (1 - |lam| * h / 2)) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hS0 (hden_pos.trans_le hlam_s).le) hSdiv 2
          dsimp [Q]; nlinarith [mul_le_mul_of_nonneg_right hS2div hs_pos.le,
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0) (sq_nonneg s),
            mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ C * (S / (1 - |lam| * h / 2)) ^ 2)]
        have hexp_le : Real.exp (lam * s) ≤ Real.exp (|lam| * h) := Real.exp_le_exp.2
          ((mul_le_mul_of_nonneg_right (le_abs_self lam) hs_pos.le).trans
            (mul_le_mul_of_nonneg_left hsI.2 (abs_nonneg lam)))
        rw [hF_d]
        have h1 : deriv (fun σ ↦ dist (v σ) y ^ 2 / 2) s + lam * (dist (v s) y ^ 2 / 2) ≤
            Δ + Q * s := by dsimp [Δ] at *; linarith
        calc Real.exp (lam * s) *
              (deriv (fun σ ↦ dist (v σ) y ^ 2 / 2) s + lam * (dist (v s) y ^ 2 / 2))
            ≤ Real.exp (lam * s) * Δ + Real.exp (lam * s) * (Q * s) := by
              linarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * s)).le]
          _ ≤ Real.exp (lam * s) * Δ + Real.exp (|lam| * h) * (Q * s) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hexp_le (by dsimp [Q]; positivity))
          _ = Real.exp (lam * s) * Δ + K h * s := by dsimp [K, Q]; ring
      have hexp_ii : IntervalIntegrable (fun s ↦ Real.exp (lam * s)) volume ε h :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable ε h
      have hid_ii : IntervalIntegrable (fun s : ℝ ↦ s) volume ε h :=
        continuous_id.intervalIntegrable ε h
      have hint : ∫ s in ε..h, deriv F s ≤ ∫ s in ε..h, (Real.exp (lam * s) * Δ + K h * s) := by
        rw [intervalIntegral.integral_of_le hεh.le, intervalIntegral.integral_of_le hεh.le]
        exact integral_mono_ae hF_ac.intervalIntegrable_deriv.1
          ((hexp_ii.mul_const Δ).add (hid_ii.const_mul (K h))).1 hae_le
      rw [hF_ac.integral_deriv_eq_sub,
        intervalIntegral.integral_add (hexp_ii.mul_const Δ) (hid_ii.const_mul (K h)),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        integral_id] at hint
      linarith
    have hF_c0 : ContinuousWithinAt (fun ε ↦ F h - F ε) (Ioi 0) 0 :=
      continuousWithinAt_const.sub
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt).mul
          ((((((hv_evi.continuousOn.continuousWithinAt (mem_Ici.2 le_rfl)).mono
            Ioi_subset_Ici_self).dist continuousWithinAt_const).pow 2)).div_const 2))
    have hint_c : Continuous fun ε ↦ ∫ s in ε..h, Real.exp (lam * s) := by
      simpa [intervalIntegral.integral_symm h] using (intervalIntegral.continuous_primitive
        (fun a b ↦ (Real.continuous_exp.comp (continuous_const.mul
          continuous_id)).intervalIntegrable a b) h).neg
    have hR_c0 : ContinuousWithinAt (fun ε ↦ (∫ s in ε..h, Real.exp (lam * s)) * Δ +
        K h * (h ^ 2 - ε ^ 2) / 2) (Ioi 0) 0 := (hint_c.continuousWithinAt.mul
      continuousWithinAt_const).add ((continuousWithinAt_const.mul
        (continuousWithinAt_const.sub (continuousWithinAt_id.pow 2))).div_const 2)
    have hF0 : F h - F 0 ≤ (∫ s in 0..h, Real.exp (lam * s)) * Δ + K h * h ^ 2 / 2 := by
      simpa using le_of_tendsto_of_tendsto hF_c0.tendsto hR_c0.tendsto
        (Filter.Eventually.mono (Ioo_mem_nhdsGT hh0) fun ε ⟨hε0, hεh⟩ ↦ hF_eps hε0 hεh)
    have hF_le : Real.exp (lam * h) * (dist (v h) y ^ 2 / 2) ≤
        dist (γ r) y ^ 2 / 2 + (∫ s in 0..h, Real.exp (lam * s)) * Δ + K h * h ^ 2 / 2 := by
      dsimp [F] at hF0; rw [mul_zero, Real.exp_zero, one_mul, hv0] at hF0; linarith
    have hdiv := div_le_div_of_nonneg_right hF_le (sq_nonneg h)
    rw [← show Real.exp (lam * h) * (dist (v h) y ^ 2 / (2 * h ^ 2)) =
        Real.exp (lam * h) * (dist (v h) y ^ 2 / 2) / h ^ 2 by ring] at hdiv
    refine hdiv.trans_eq ?_; dsimp [y, Δ]; field_simp [hh0.ne']
  have hE_lim : Tendsto (fun h : ℝ ↦ (∫ τ in 0..h, Real.exp (lam * τ)) / h) (𝓝[>] 0) (𝓝 1) :=
    ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (lt_irrefl 0)).1
      (hasDerivAt_integral_exp_mul_sub lam 0).hasDerivWithinAt).congr'
      (eventually_nhdsWithin_of_forall fun h _ ↦ by
        simp [slope_def_field, intervalIntegral.integral_same])
  have hden_c : ContinuousAt (fun h : ℝ ↦ 1 - |lam| * h / 2) 0 :=
    continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const 2)
  have hK_cont : ContinuousAt K 0 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      ((continuousAt_const.div hden_c (by norm_num)).add
        ((continuousAt_const.mul ((continuousAt_const.div hden_c (by norm_num)).pow 2)).mul
          continuousAt_id))
  have hK_lim : Tendsto (fun h ↦ K h / 2) (𝓝[>] 0) (𝓝 (S ^ 2 / 2)) := by
    simpa [K] using (hK_cont.tendsto.div_const 2).mono_left nhdsWithin_le_nhds
  have hrhs_lim : Tendsto (fun h : ℝ ↦ (dist (γ r) (γ (r + h)) / h) ^ 2 / 2 +
      ((∫ τ in 0..h, Real.exp (lam * τ)) / h) * (((φ (γ (r + h))).toReal - (φ (γ r)).toReal) / h) +
      K h / 2) (𝓝[>] 0) (𝓝 0) := by
    convert ((hmd.pow 2).div_const 2 |>.add (hE_lim.mul hder)).add hK_lim using 2; ring
  have hexp_sq_lim : Tendsto (fun h : ℝ ↦ Real.exp (lam * h) * (dist (v h) (γ (r + h)) ^ 2 /
      (2 * h ^ 2))) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by positivity) hsq_bd
      hrhs_lim
  have hm : Tendsto (fun h : ℝ ↦ 2 * Real.exp (-(lam * h))) (𝓝[>] 0) (𝓝 2) := by
    simpa using ((by fun_prop : Continuous fun h : ℝ ↦ 2 * Real.exp (-(lam * h))).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hsq_lim : Tendsto (fun h : ℝ ↦ (dist (v h) (γ (r + h)) / h) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((by simpa using hm.mul hexp_sq_lim : Tendsto (fun h : ℝ ↦ 2 * Real.exp (-(lam * h)) *
        (Real.exp (lam * h) * (dist (v h) (γ (r + h)) ^ 2 / (2 * h ^ 2))))
        (𝓝[>] 0) (𝓝 0))).congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by
      rw [Real.exp_neg]; field_simp [hh.ne', (Real.exp_pos (lam * h)).ne'])
  exact (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_lim :
      Tendsto (fun h ↦ √((dist (v h) (γ (r + h)) / h) ^ 2)) (𝓝[>] 0) (𝓝 0)).congr'
    (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦
      Real.sqrt_sq (div_nonneg dist_nonneg hh.le))

private lemma ae_tendsto_dist_eviFlow_div_zero {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    {γ : ℝ → X} {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    (hdom : ∀ t ≥ 0, γ t ∈ eviDomain lam φ)
    (hcms : IsCurveOfMaximalSlope 2 2 φ (descendingSlope φ) γ (Ici t₀)) :
    AbsolutelyContinuousOnInterval γ t₀ (T + 1) ∧ ∀ᵐ r, r ∈ Ioo t₀ T →
      Tendsto (fun h : ℝ ↦ dist (eviFlow lam φ h.toNNReal (γ r)) (γ (r + h)) / h) (𝓝[>] 0)
        (𝓝 0) := by
  set g_ext : X → ℝ≥0∞ := fun x ↦ if φ x = ⊤ then ⊤ else descendingSlope φ x
  have hSUG : IsStrongUpperGradient φ g_ext :=
    hconv.isStrongUpperGradient_ite_descendingSlope hlsc hbot
  set T' := T + 1; have hTT' : T < T' := lt_add_one T; have ht₀T' : t₀ < T' := ht₀T.trans hTT'
  have hcms_t₀ := isCurveOfMaximalSlope_iff.1 hcms
  have hcms_ext : IsCurveOfMaximalSlope 2 2 φ g_ext γ (Icc t₀ T') :=
    isCurveOfMaximalSlope_iff.2 ⟨fun s hs ↦ hcms_t₀.1 (mem_Ici.2 hs.1), fun s hs u hu hsu ↦ by
      obtain ⟨hAC, hdiss⟩ := hcms_t₀.2 (mem_Ici.2 hs.1) (mem_Ici.2 hu.1) hsu
      refine ⟨hAC, ?_⟩
      have heq_d : dissipation 2 2 g_ext γ s u = dissipation 2 2 (descendingSlope φ) γ s u := by
        simp only [dissipation_def]; congr 2
        refine setLIntegral_congr_fun measurableSet_uIoc fun r hr ↦ ?_
        rw [uIoc_of_le hsu] at hr; simp [g_ext, hcms.apply_ne_top (mem_Ici.2 (hs.1.trans hr.1.le))]
      rwa [heq_d]⟩
  have hγ_ac : AbsolutelyContinuousOnInterval γ t₀ T' :=
    hcms_ext.absolutelyContinuousOnInterval (left_mem_Icc.2 ht₀T'.le) (right_mem_Icc.2 ht₀T'.le)
  refine ⟨hγ_ac, ?_⟩
  have hγ_ext_cont : Continuous (IccExtend ht₀T'.le ((Icc t₀ T').domRestrict γ)) :=
    continuous_IccExtend_iff.2 (uIcc_of_le ht₀T'.le ▸ hγ_ac.continuousOn').domRestrict
  have hgu_meas : AEMeasurable (fun r ↦ g_ext (γ r)) (volume.restrict (Ι t₀ T')) := by
    refine (hconv.measurable_ite_descendingSlope_comp hlsc hγ_ext_cont).aemeasurable.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht₀T'.le]
    exact ae_of_all _ fun r hr ↦ by
      simp [g_ext, IccExtend_of_mem ht₀T'.le _ (Ioc_subset_Icc_self hr)]
  have hae_rpow := hcms_ext.ae_metricDerivative_rpow_eq hSUG Real.HolderConjugate.two_two
    (left_mem_Icc.2 ht₀T'.le) (right_mem_Icc.2 ht₀T'.le) hgu_meas
  rw [uIoc_of_le ht₀T'.le, ae_restrict_iff' measurableSet_Ioc] at hae_rpow
  have heq_int := hcms_ext.apply_eq_add_lintegral_rpow hSUG Real.HolderConjugate.two_two
    (left_mem_Icc.2 ht₀T'.le) (right_mem_Icc.2 ht₀T'.le) ht₀T'.le hgu_meas
  have hInt_fin : (∫⁻ r in Ι t₀ T', g_ext (γ r) ^ (2 : ℝ)) ≠ ∞ := fun hinf ↦
    hcms.apply_ne_top (mem_Ici.2 le_rfl) <| by
      rwa [hinf, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot _)] at heq_int
  have hae_fin : ∀ᵐ r, r ∈ Ioc t₀ T' → g_ext (γ r) ^ (2 : ℝ) < ∞ := by
    have hlt := ae_lt_top' (hgu_meas.pow_const 2) hInt_fin
    rwa [uIoc_of_le ht₀T'.le, ae_restrict_iff' measurableSet_Ioc] at hlt
  have hsq_int : IntervalIntegrable (fun r ↦ (descendingSlope φ (γ r)).toReal ^ 2) volume t₀ T' :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀T'.le).2 <|
      IntegrableOn.congr_fun
        (integrable_toReal_of_lintegral_ne_top (uIoc_of_le ht₀T'.le ▸ hgu_meas.pow_const 2)
          (uIoc_of_le ht₀T'.le ▸ hInt_fin))
        (fun r hr ↦ by simp [g_ext, hcms.apply_ne_top (mem_Ici.2 hr.1.le)]) measurableSet_Ioc
  have hprim_eq : ∀ s ∈ Icc t₀ T', (φ (γ s)).toReal =
      (φ (γ t₀)).toReal - ∫ r in t₀..s, (descendingSlope φ (γ r)).toReal ^ 2 := fun s hs ↦ by
    have hid := hcms_ext.apply_eq_add_lintegral_rpow hSUG Real.HolderConjugate.two_two
      (left_mem_Icc.2 ht₀T'.le) hs hs.1 (hgu_meas.mono_measure (Measure.restrict_mono
        (uIoc_of_le hs.1 ▸ uIoc_of_le ht₀T'.le ▸ Ioc_subset_Ioc_right hs.2) le_rfl))
    have hfin_s : (∫⁻ r in Ioc t₀ s, g_ext (γ r) ^ (2 : ℝ)) ≠ ∞ :=
      ne_top_of_le_ne_top (uIoc_of_le ht₀T'.le ▸ hInt_fin)
        (lintegral_mono_set (Ioc_subset_Ioc_right hs.2))
    have hm_s : AEMeasurable (fun r ↦ g_ext (γ r) ^ (2 : ℝ)) (volume.restrict (Ioc t₀ s)) :=
      (uIoc_of_le ht₀T'.le ▸ (hgu_meas.pow_const 2)).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl)
    rw [uIoc_of_le hs.1, ← EReal.coe_toReal (hcms.apply_ne_top (mem_Ici.2 le_rfl)) (hbot _),
      ← EReal.coe_toReal (hcms.apply_ne_top (mem_Ici.2 hs.1)) (hbot _),
      ← EReal.coe_ennreal_toReal hfin_s, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      ← integral_toReal hm_s (ae_lt_top' hm_s hfin_s),
      ← intervalIntegral.integral_of_le hs.1] at hid
    have hcongr : ∫ r in t₀..s, ((g_ext (γ r)) ^ (2 : ℝ)).toReal =
        ∫ r in t₀..s, (descendingSlope φ (γ r)).toReal ^ 2 :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ by
        rw [uIoc_of_le hs.1] at hr; simp [g_ext, hcms.apply_ne_top (mem_Ici.2 hr.1.le)])
    linarith
  filter_upwards [hae_rpow, hae_fin, hγ_ac.ae_tendsto_metricDerivative,
    hsq_int.ae_hasDerivAt_integral] with r hr_eq hr_fin hr_md hr_int hrI
  have hr_uIcc : r ∈ uIcc t₀ T' := uIcc_of_le ht₀T'.le ▸ ⟨hrI.1.le, hrI.2.le.trans hTT'.le⟩
  have hr_Ioc : r ∈ Ioc t₀ T' := ⟨hrI.1, hrI.2.le.trans hTT'.le⟩
  have htop_r : φ (γ r) ≠ ⊤ := hcms.apply_ne_top (mem_Ici.2 hrI.1.le)
  have hg_eq : g_ext (γ r) = descendingSlope φ (γ r) := by simp [g_ext, htop_r]
  have hStop : descendingSlope φ (γ r) ≠ ⊤ := fun hinf ↦ by
    have := hr_fin hr_Ioc; simp [hg_eq, hinf] at this
  have hmd_eq : metricDerivative γ r = descendingSlope φ (γ r) := by
    have h2 := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2⁻¹ : ℝ)) (hg_eq ▸ hr_eq hr_Ioc)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2; norm_num at h2; exact h2
  have hmap_add : Tendsto (fun h : ℝ ↦ r + h) (𝓝[>] 0) (𝓝[≠] r) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.add continuous_id).tendsto' 0 r (add_zero r)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) (heq : r + h = r) ↦ hh.ne' (by linarith))
  have hmd_real : Tendsto (fun h : ℝ ↦ dist (γ r) (γ (r + h)) / h) (𝓝[>] 0)
      (𝓝 ((descendingSlope φ (γ r)).toReal)) := by
    have h1 := (ENNReal.tendsto_toReal (hmd_eq ▸ hStop)).comp ((hr_md hr_uIcc).comp hmap_add)
    rw [Function.comp_def, hmd_eq] at h1
    exact h1.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by
      simp [edist_dist, dist_comm (γ (r + h)), Real.dist_eq, abs_of_pos hh,
        ENNReal.toReal_div, ENNReal.toReal_ofReal hh.le])
  have hder_φ : HasDerivAt (fun s ↦ (φ (γ s)).toReal) (-(descendingSlope φ (γ r)).toReal ^ 2) r :=
    ((hr_int hr_uIcc t₀ left_mem_uIcc).const_sub (φ (γ t₀)).toReal).congr_of_eventuallyEq
      (Filter.Eventually.mono (Icc_mem_nhds hrI.1 (hrI.2.trans hTT')) fun s hs ↦ hprim_eq s hs)
  have hder_r : Tendsto (fun h : ℝ ↦ ((φ (γ (r + h))).toReal - (φ (γ r)).toReal) / h) (𝓝[>] 0)
      (𝓝 (-(descendingSlope φ (γ r)).toReal ^ 2)) :=
    ((hasDerivAt_iff_tendsto_slope.1 hder_φ).comp hmap_add).congr'
      (eventually_nhdsWithin_of_forall fun h _ ↦ by simp [slope_def_field])
  exact tendsto_dist_eviFlow_div_zero hconv hlsc hbot (hdom r (by linarith [ht₀, hrI.1])) htop_r
    (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦
      hcms.apply_ne_top (mem_Ici.2 (by linarith [hrI.1]))) hStop hmd_real hder_r

private lemma eq_eviFlow_sub_of_isCurveOfMaximalSlope {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    {γ : ℝ → X} (hdom : ∀ t ≥ 0, γ t ∈ eviDomain lam φ) {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    (hcms : IsCurveOfMaximalSlope 2 2 φ (descendingSlope φ) γ (Ici t₀)) :
    γ T = eviFlow lam φ (T - t₀).toNNReal (γ t₀) := by
  obtain ⟨hγ_ac, hae_step⟩ :=
    ae_tendsto_dist_eviFlow_div_zero hconv hlsc hbot ht₀ ht₀T hdom hcms
  have ht₀T' : t₀ < T + 1 := ht₀T.trans (lt_add_one T)
  set w : ℝ → X := fun r ↦ eviFlow lam φ (r - t₀).toNNReal (γ t₀)
  set g : ℝ → ℝ := fun r ↦ Real.exp (lam * (r - t₀)) * dist (γ r) (w r)
  have hg_le_a {a : ℝ} (ht₀a : t₀ < a) (haT : a < T) : g T ≤ g a := by
    have hw_ac : AbsolutelyContinuousOnInterval w a T := by
      have hu_lip := (isEVISolution_eviFlow (hdom t₀ ht₀.le)).locallyLipschitzOn hlsc
      have htr_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ r - t₀) a T :=
        (contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval
      exact (hu_lip.comp_absolutelyContinuousOnInterval (fun r hr ↦ by
        rw [uIcc_of_le haT.le] at hr; exact sub_pos.2 (ht₀a.trans_le hr.1)) htr_ac).congr
        fun _ _ ↦ rfl
    have hγ_ac_aT : AbsolutelyContinuousOnInterval γ a T := hγ_ac.mono (by
      rw [uIcc_of_le haT.le, uIcc_of_le ht₀T'.le]; exact Icc_subset_Icc ht₀a.le (lt_add_one T).le)
    have hlip_d : LipschitzWith 2 (fun p : X × X ↦ dist p.1 p.2) :=
      LipschitzWith.of_dist_le_mul fun p q ↦ by
        rw [NNReal.coe_ofNat, Real.dist_eq, Prod.dist_eq]
        have h1 := dist_triangle4 p.1 q.1 q.2 p.2; have h2 := dist_triangle4 q.1 p.1 p.2 q.2
        rw [dist_comm q.2 p.2] at h1; rw [dist_comm q.1 p.1] at h2
        have hml := le_max_left (dist p.1 q.1) (dist p.2 q.2)
        have hmr := le_max_right (dist p.1 q.1) (dist p.2 q.2)
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hd_ac : AbsolutelyContinuousOnInterval (fun r ↦ dist (γ r) (w r)) a T :=
      (hlip_d.comp_absolutelyContinuousOnInterval (hγ_ac_aT.prodMk hw_ac)).congr fun _ _ ↦ rfl
    have hexp_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (lam * (r - t₀))) a T :=
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
        |>.absolutelyContinuousOnInterval
    have hg_ac : AbsolutelyContinuousOnInterval g a T := hexp_ac.mul hd_ac
    have hae_der_nonpos : ∀ᵐ r, r ∈ Ioo a T → deriv g r ≤ 0 := by
      filter_upwards [hg_ac.ae_differentiableAt, hae_step] with r hrd hr_step hrI
      have hd_g : HasDerivAt g (deriv g r) r :=
        (hrd (uIcc_of_le haT.le ▸ Ioo_subset_Icc_self hrI)).hasDerivAt
      have hmap_add : Tendsto (fun h : ℝ ↦ r + h) (𝓝[>] 0) (𝓝[>] r) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_const.add continuous_id).tendsto' 0 r (add_zero r)).mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ lt_add_of_pos_right r hh)
      have hsl_g : Tendsto (fun h : ℝ ↦ (g (r + h) - g r) / h) (𝓝[>] 0) (𝓝 (deriv g r)) :=
        ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi r) (lt_irrefl r)).1
          hd_g.hasDerivWithinAt).comp hmap_add |>.congr'
          (eventually_nhdsWithin_of_forall fun h _ ↦ by simp [slope_def_field])
      have hrhs0 : Tendsto (fun h : ℝ ↦ Real.exp (lam * (r + h - t₀)) *
          (dist (eviFlow lam φ h.toNNReal (γ r)) (γ (r + h)) / h)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((by fun_prop : Continuous fun h : ℝ ↦ Real.exp (lam * (r + h - t₀))).tendsto
          0).mono_left nhdsWithin_le_nhds).mul (hr_step ⟨ht₀a.trans hrI.1, hrI.2⟩)
      refine le_of_tendsto_of_tendsto hsl_g hrhs0 ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hw_sem : w (r + h) = eviFlow lam φ h.toNNReal (w r) := by
        dsimp [w]; rw [show r + h - t₀ = h + (r - t₀) by ring,
          Real.toNNReal_add hh.le (sub_pos.2 (ht₀a.trans hrI.1)).le, eviFlow_add hlsc]
      have hcontr := dist_eviFlow_le hlsc (hdom r (ht₀.le.trans (ht₀a.le.trans hrI.1.le)))
        (mapsTo_eviFlow (r - t₀).toNNReal (hdom t₀ ht₀.le)) h.toNNReal
      rw [Real.coe_toNNReal h hh.le] at hcontr
      have htri : dist (γ (r + h)) (w (r + h)) ≤ dist (eviFlow lam φ h.toNNReal (γ r))
          (γ (r + h)) + Real.exp (-(lam * h)) * dist (γ r) (w r) := by
        rw [hw_sem, dist_comm (eviFlow _ _ _ _)]
        exact (dist_triangle _ (eviFlow lam φ h.toNNReal (γ r)) _).trans (add_le_add le_rfl hcontr)
      have hmul_exp := mul_le_mul_of_nonneg_left htri (Real.exp_pos (lam * (r + h - t₀))).le
      rw [mul_add, ← mul_assoc, ← Real.exp_add,
        show lam * (r + h - t₀) + -(lam * h) = lam * (r - t₀) by ring] at hmul_exp
      exact (div_le_div_of_nonneg_right (by dsimp [g]; linarith : g (r + h) - g r ≤ _)
        hh.le).trans_eq (mul_div_assoc _ _ _)
    have hint_nonpos : ∫ r in a..T, deriv g r ≤ 0 := by
      rw [intervalIntegral.integral_of_le haT.le]
      exact integral_nonpos_of_ae <| (ae_restrict_iff' measurableSet_Ioc).2 <| by
        filter_upwards [hae_der_nonpos, volume.ae_ne T] with r hr hne hrI
        exact hr ⟨hrI.1, lt_of_le_of_ne hrI.2 hne⟩
    linarith [hg_ac.integral_deriv_eq_sub]
  have hg_tend_t₀ : Tendsto g (𝓝[>] t₀) (𝓝 (g t₀)) := by
    have hγ_c : Tendsto γ (𝓝[>] t₀) (𝓝 (γ t₀)) :=
      (hγ_ac.continuousOn' t₀ left_mem_uIcc).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀T') fun r hr ↦ by
          rw [uIcc_of_le ht₀T'.le]; exact ⟨hr.1.le, hr.2.le⟩)
    have hw_c : Continuous w := (continuous_eviFlow (lam := lam) (φ := φ) (γ t₀)).comp
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
    have hexp_c : Continuous fun r : ℝ ↦ Real.exp (lam * (r - t₀)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
    exact ((hexp_c.tendsto t₀).mono_left nhdsWithin_le_nhds).mul
      (hγ_c.dist ((hw_c.tendsto t₀).mono_left nhdsWithin_le_nhds))
  have hgT_le : g T ≤ g t₀ := ge_of_tendsto hg_tend_t₀ <| by
    filter_upwards [Ioo_mem_nhdsGT ht₀T] with a ha using hg_le_a ha.1 ha.2
  have hgt₀ : g t₀ = 0 := by simp [g, w]
  exact dist_eq_zero.1 ((mul_eq_zero.1 (le_antisymm (hgt₀ ▸ hgT_le)
    (mul_nonneg (Real.exp_pos _).le dist_nonneg))).resolve_left (Real.exp_pos _).ne')

/-- **Positive-time maximal slope characterization of `EVI_λ` flows.** If `φ` is lower
semicontinuous, never `⊥`, and `lam`-geodesically convex, and `γ : ℝ → X` maps `[0, ∞)` into
`eviDomain lam φ`, is right-continuous at `0`, and is a `2`-curve of maximal slope for `φ` with
respect to `descendingSlope φ` on `[t₀, ∞)` for every `t₀ > 0`, then `γ t = eviFlow lam φ t (γ 0)`
for all `t ≥ 0`. -/
theorem eq_eviFlow_of_forall_pos_isCurveOfMaximalSlope {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    {γ : ℝ → X} (hdom : ∀ t ≥ 0, γ t ∈ eviDomain lam φ) (hcont0 : ContinuousWithinAt γ (Ici 0) 0)
    (hcms : ∀ t₀ > 0, IsCurveOfMaximalSlope 2 2 φ (descendingSlope φ) γ (Ici t₀))
    {t : ℝ} (ht : 0 ≤ t) : γ t = eviFlow lam φ t.toNNReal (γ 0) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hv0 : Tendsto (fun s : ℝ ↦ eviFlow lam φ s.toNNReal (γ 0)) (𝓝[>] 0) (𝓝 (γ 0)) := by
    simpa [Function.comp_def] using
      (((continuous_eviFlow (γ 0)).comp continuous_real_toNNReal).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hexp_c : Continuous fun s : ℝ ↦ Real.exp (-(lam * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg
  have hlim0 : Tendsto (fun s : ℝ ↦ Real.exp (-(lam * (t - s))) *
      dist (γ s) (eviFlow lam φ s.toNNReal (γ 0))) (𝓝[>] 0) (𝓝 0) := by
    simpa [dist_self] using ((hexp_c.tendsto 0).mono_left nhdsWithin_le_nhds).mul
      ((hcont0.mono Ioi_subset_Ici_self).dist hv0)
  have hd_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (γ t) (eviFlow lam φ t.toNNReal (γ 0)) ≤
      Real.exp (-(lam * (t - s))) * dist (γ s) (eviFlow lam φ s.toNNReal (γ 0)) := by
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with s ⟨hs0, hst⟩
    rw [eq_eviFlow_sub_of_isCurveOfMaximalSlope hconv hlsc hbot hdom hs0 hst (hcms s hs0),
      show t.toNNReal = (t - s).toNNReal + s.toNNReal by
        rw [← Real.toNNReal_add (sub_pos.2 hst).le hs0.le, sub_add_cancel], eviFlow_add hlsc]
    simpa [Real.coe_toNNReal (t - s) (sub_pos.2 hst).le] using dist_eviFlow_le hlsc
      (hdom s hs0.le) (mapsTo_eviFlow s.toNNReal (hdom 0 le_rfl)) (t - s).toNNReal
  exact dist_eq_zero.1 (le_antisymm (ge_of_tendsto hlim0 hd_le) dist_nonneg)

/-- **Positive-time maximal slope curves are `EVI_λ` solutions.** Under the hypotheses of
`eq_eviFlow_of_forall_pos_isCurveOfMaximalSlope`, `γ` is an `EVI_λ` solution on `[0, ∞)`. -/
theorem isEVISolution_of_forall_pos_isCurveOfMaximalSlope {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    {γ : ℝ → X} (hdom : ∀ t ≥ 0, γ t ∈ eviDomain lam φ) (hcont0 : ContinuousWithinAt γ (Ici 0) 0)
    (hcms : ∀ t₀ > 0, IsCurveOfMaximalSlope 2 2 φ (descendingSlope φ) γ (Ici t₀)) :
    IsEVISolution lam φ γ :=
  (isEVISolution_eviFlow (hdom 0 le_rfl)).congr fun _ ht ↦
    (eq_eviFlow_of_forall_pos_isCurveOfMaximalSlope hconv hlsc hbot hdom hcont0 hcms ht).symm

end EDIToEVI

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness for `e^{-2λt}` energy decay.** On any nontrivial real inner product space,
the quadratic energy `φ y = ‖y‖^2 / 2` admits a nonzero initial state `x₀` whose `EVI_1` flow has
strictly positive energy gap decaying at the exact rate `e^{-2t}`, demonstrating sharpness of the
exponent `2λ` in `IsEVISolution.sub_le_exp_mul_sub_zero`. -/
theorem exists_eviFlow_sub_eq_exp_mul_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    let φ : E → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    ∃ x₀ : E, x₀ ≠ 0 ∧ ∀ t : ℝ≥0,
      (φ (eviFlow 1 φ t x₀)).toReal - (φ 0).toReal =
        Real.exp (-(2 * (t : ℝ))) * ((φ x₀).toReal - (φ 0).toReal) ∧
      0 < (φ (eviFlow 1 φ t x₀)).toReal - (φ 0).toReal := by
  intro φ; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E); refine ⟨x₀, hx₀, fun t ↦ ?_⟩
  have hval : (φ (eviFlow 1 φ t x₀)).toReal - (φ 0).toReal =
      Real.exp (-(2 * (t : ℝ))) * (‖x₀‖ ^ 2 / 2) := by
    simp only [φ, eviFlow_half_norm_sq t x₀, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), norm_zero, EReal.toReal_coe]
    rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  refine ⟨?_, hval ▸ mul_pos (Real.exp_pos _) (div_pos (pow_pos (norm_pos_iff.2 hx₀) 2) two_pos)⟩
  simp only [φ, norm_zero, EReal.toReal_coe] at hval ⊢; linarith

/-- **Sharpness of the `φ x ≠ ⊤` guard in `isStrongUpperGradient_descendingSlope`.** The indicator
energy `φ x = 0` on `[0, ∞)` and `⊤` on `(-∞, 0)` is `0`-geodesically convex, lower semicontinuous,
and never `⊥`, yet `descendingSlope φ` (without extending to `⊤` off `{x | φ x ≠ ⊤}`) is *not* a
strong upper gradient for `φ`. -/
theorem not_isStrongUpperGradient_descendingSlope_ite_nonneg :
    let φ : ℝ → EReal := fun x ↦ if 0 ≤ x then 0 else ⊤
    GeodesicallyConvex 0 φ ∧ LowerSemicontinuous φ ∧ (∀ x, φ x ≠ ⊥) ∧
      ¬ IsStrongUpperGradient φ (descendingSlope φ) := by
  intro φ
  refine ⟨geodesicallyConvex_def.2 fun x y hx hy ↦ ?_, ?_,
    fun x ↦ by dsimp [φ]; split_ifs <;> simp, fun hSUG ↦ ?_⟩
  · have hx0 : 0 ≤ x := not_lt.1 fun h ↦ by simp [φ, h.not_ge] at hx
    have hy0 : 0 ≤ y := not_lt.1 fun h ↦ by simp [φ, h.not_ge] at hy
    refine ⟨AffineMap.lineMap x y, isGeodesicSegment_lineMap x y, convexAlong_def.2 fun t ht ↦ ?_⟩
    have hline : 0 ≤ AffineMap.lineMap x y t := by
      rw [AffineMap.lineMap_apply_ring]; nlinarith [ht.1, ht.2]
    simp [φ, hx0, hy0, hline]
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    rcases eq_or_ne a ⊤ with rfl | ha
    · convert isClosed_univ; ext x; simp
    · rcases lt_or_ge a 0 with ha0 | ha0
      · convert isClosed_empty; ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, φ]
        split_ifs <;> simp [not_le_of_gt ha0, not_le_of_gt (ha0.trans_le le_top)]
      · convert isClosed_Ici (a := (0 : ℝ)); ext x; simp only [mem_preimage, mem_Iic, mem_Ici, φ]
        split_ifs with hx <;> simp [hx, ha0, ha]
  · have hslope0 : ∀ x : ℝ, descendingSlope φ x = 0 := fun x ↦
      le_antisymm (descendingSlope_le_of_eventually_le <| by
        by_cases hx : 0 ≤ x
        · rcases hx.eq_or_lt with rfl | hx_pos
          · exact Eventually.of_forall fun y ↦ by dsimp [φ]; split_ifs <;> simp
          · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos)] with y (hy : 0 < y)
            simp [φ, hx, hy.le]
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hx))] with y (hy : y < 0)
          simp [φ, hx, not_le.2 hy]) bot_le
    have hbad := hSUG.le_add_lintegral (γ := id) (a := -1) (b := 0)
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    simp [φ, hslope0, (by norm_num : ¬ (0 : ℝ) ≤ -1)] at hbad

/-- **Sharpness of right-continuity at `0` in `eq_eviFlow_of_forall_pos_isCurveOfMaximalSlope`.**
On any nontrivial real inner product space, for `φ ≡ 0`, there exists a curve `γ` into
`eviDomain 0 φ` that is a `2`-curve of maximal slope on `[t₀, ∞)` for every `t₀ > 0` (failing only
right-continuity at `0`) yet satisfies `γ 1 ≠ eviFlow 0 φ 1 (γ 0)`. -/
theorem exists_ne_eviFlow_of_forall_pos_isCurveOfMaximalSlope {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    let φ : E → EReal := fun _ ↦ 0
    ∃ γ : ℝ → E, (∀ t ≥ 0, γ t ∈ eviDomain 0 φ) ∧
      (∀ t₀ > 0, IsCurveOfMaximalSlope 2 2 φ (descendingSlope φ) γ (Ici t₀)) ∧
      γ 1 ≠ eviFlow 0 φ 1 (γ 0) := by
  intro φ; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have heq_iff (x : E) := (eviFlow_zero_eq_self_iff (φ := φ) lowerSemicontinuous_const
    (x_star := x)).2 ⟨by simp [φ], by simp [φ], fun _ ↦ le_rfl⟩
  set γ : ℝ → E := fun t ↦ if t ≤ 0 then x₀ else 0
  refine ⟨γ, fun _ _ ↦ (heq_iff _).1, fun t₀ ht₀ ↦ isCurveOfMaximalSlope_iff.2 ?_, ?_⟩
  · refine ⟨fun _ _ ↦ ⟨by simp [φ], by simp [φ]⟩, fun s hs t ht hst ↦ ?_⟩
    have hAC : AbsolutelyContinuousOnInterval γ s t :=
      ((LipschitzWith.const' (0 : E) (K := 0)).lipschitzOnWith).absolutelyContinuousOnInterval.congr
        fun r hr ↦ by
          rw [uIcc_of_le hst] at hr
          simp [γ, not_le.2 (lt_of_lt_of_le ht₀ (le_trans (mem_Ici.1 hs) hr.1))]
    have hmd0 : ∀ r ∈ Ι s t, metricDerivative γ r = 0 := fun r hr ↦ by
      rw [uIoc_of_le hst] at hr
      have hloc : γ =ᶠ[𝓝 r] fun _ ↦ (0 : E) := Filter.Eventually.mono
        (Ioi_mem_nhds (lt_trans (lt_of_lt_of_le ht₀ (mem_Ici.1 hs)) hr.1))
        fun u (hu : 0 < u) ↦ by simp [γ, not_le.2 hu]
      simp [((hasDerivAt_const r (0 : E)).congr_of_eventuallyEq hloc).metricDerivative_eq]
    have hact0 : curveAction 2 γ s t = 0 := by
      rw [curveAction_def]
      exact (setLIntegral_congr_fun measurableSet_uIoc fun r hr ↦ by simp [hmd0 r hr]).trans
        lintegral_zero
    exact ⟨hAC, by simp [φ, dissipation_def, hact0, descendingSlope_const 0]⟩
  · simp [γ, (heq_iff x₀).2 1, hx₀.symm]

end Witnesses

end TauCeti
