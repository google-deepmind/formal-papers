/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.EVIGeneration.Semigroup
public import TauCeti.Analysis.GradientFlow.EVI.MaximalSlope
public import TauCeti.Analysis.GradientFlow.EVI.Semigroup
public import TauCeti.Analysis.GradientFlow.GeodesicConvex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Equilibrium Characterization, Slope Monotonicity, and Strong Upper Gradients

This module develops the foundational slope and regularity estimates for `TauCeti.IsEVISolution`
and `TauCeti.GeodesicallyConvex` functionals: equilibrium characterizations for `λ = 0`,
`λ`-weighted monotonicity of the descending slope along `EVI_λ` solutions, local speed/step bounds,
and the strong upper gradient property of the descending slope under geodesic `λ`-convexity.

## Main declarations

* `TauCeti.isEVISolution_const_zero_iff`, `TauCeti.eviFlow_zero_eq_self_iff`,
  `TauCeti.GeodesicallyConvex.descendingSlope_eq_zero_iff`,
  `TauCeti.IsEVISolution.apply_sub_le_of_eventually_dist_le`,
  `TauCeti.IsEVISolution.toReal_apply_le_zero`,
  `TauCeti.GeodesicallyConvex.dist_add_le_of_isEVISolution`,
  `TauCeti.GeodesicallyConvex.descendingSlope_le_exp_mul_of_isEVISolution`,
  `TauCeti.GeodesicallyConvex.toReal_descendingSlope_le_exp_mul_of_isEVISolution`,
  `TauCeti.GeodesicallyConvex.antitoneOn_descendingSlope_of_isEVISolution_zero`,
  `TauCeti.GeodesicallyConvex.measurable_ite_descendingSlope_comp`,
  `TauCeti.GeodesicallyConvex.isStrongUpperGradient_ite_descendingSlope`,
  `TauCeti.GeodesicallyConvex.le_add_lintegral_descendingSlope`,
  `TauCeti.GeodesicallyConvex.isStrongUpperGradient_descendingSlope`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace TauCeti

/-! ### Equilibrium characterization and λ-weighted slope monotonicity -/

section EquilibriumAndSlope

variable {X : Type*}

/-- A constant curve `t ↦ x_star` is an `EVI_0` solution for `φ` if and only if `x_star` has
finite energy and globally minimizes `φ`. -/
theorem isEVISolution_const_zero_iff [PseudoMetricSpace X] {φ : X → EReal} {x_star : X} :
    IsEVISolution 0 φ (fun _ ↦ x_star) ↔
      φ x_star ≠ ⊤ ∧ φ x_star ≠ ⊥ ∧ ∀ y : X, φ x_star ≤ φ y := by
  have hzero (y : X) (t : ℝ) :
      (fun s ↦ ((slope (fun _ : ℝ ↦ dist x_star y ^ 2 / 2) t s : ℝ) : EReal)) = fun _ ↦ 0 := by
    ext s; simp [slope_def_field]
  refine ⟨fun h ↦ ⟨h.apply_ne_top one_pos, h.apply_ne_bot one_pos, fun y ↦ ?_⟩,
    fun ⟨htop, hbot, hmin⟩ ↦ ⟨continuousOn_const, fun _ ↦ htop, fun _ ↦ hbot, fun {y} _ {t} _ ↦ ?_⟩⟩
  · rcases eq_or_ne (φ y) ⊤ with hy | hy
    · simp [hy]
    · have hle := h.limsup_slope_add_le hy one_pos
      rw [hzero y 1, limsup_const, zero_mul, EReal.coe_zero, add_zero] at hle
      exact (EReal.sub_nonneg (.inr (h.apply_ne_top one_pos)) (.inr (h.apply_ne_bot one_pos))).1 hle
  · rw [hzero y t, limsup_const, zero_mul, EReal.coe_zero, add_zero]
    exact (EReal.sub_nonneg (.inr htop) (.inr hbot)).2 (hmin y)

/-- For a lower semicontinuous energy `φ`, a point `x_star` lies in `eviDomain 0 φ` and is fixed by
`eviFlow 0 φ` if and only if `x_star` has finite energy and globally minimizes `φ`. -/
theorem eviFlow_zero_eq_self_iff [MetricSpace X] {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    {x_star : X} :
    (x_star ∈ eviDomain 0 φ ∧ ∀ t : ℝ≥0, eviFlow 0 φ t x_star = x_star) ↔
      φ x_star ≠ ⊤ ∧ φ x_star ≠ ⊥ ∧ ∀ y : X, φ x_star ≤ φ y :=
  ⟨fun ⟨hx, hfix⟩ ↦ isEVISolution_const_zero_iff.1
    ((isEVISolution_eviFlow hx).congr fun t _ht ↦ by simp [hfix t.toNNReal]),
    fun h ↦ let hc := isEVISolution_const_zero_iff.2 h
      ⟨mem_eviDomain.2 ⟨fun _ ↦ x_star, hc, rfl⟩, fun t ↦ hc.eviFlow_eq hlsc t⟩⟩

/-- For a `0`-geodesically convex energy `φ`, a point `x_star` of finite energy has zero descending
slope if and only if it globally minimizes `φ`. -/
theorem GeodesicallyConvex.descendingSlope_eq_zero_iff [MetricSpace X] {φ : X → EReal}
    (hconv : GeodesicallyConvex 0 φ) {x_star : X} (htop : φ x_star ≠ ⊤) (hbot : φ x_star ≠ ⊥) :
    descendingSlope φ x_star = 0 ↔ ∀ y : X, φ x_star ≤ φ y := by
  rw [hconv.descendingSlope_eq_iSup htop]
  simp only [zero_mul, zero_div, EReal.coe_zero, add_zero]
  rw [← ENNReal.bot_eq_zero, iSup_eq_bot]
  simp only [ENNReal.bot_eq_zero, ENNReal.div_eq_zero_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · rcases eq_or_ne y x_star with rfl | _
    · exact le_rfl
    · exact EReal.sub_nonpos.1 (EReal.toENNReal_eq_zero_iff.1
        ((h y).resolve_right (edist_ne_top x_star y)))
  · rcases eq_or_ne y x_star with rfl | _
    · simp [EReal.sub_self htop hbot]
    · exact .inl (EReal.toENNReal_of_nonpos (EReal.sub_nonpos.2 (h y)))

/-- Along an `EVI_lam` solution `u`, a right-hand linear distance growth bound
`dist (u σ) (u t) ≤ K * (σ - t)` yields the energy difference bound
`φ (u t) - φ y ≤ K * dist (u t) y - lam * dist (u t) y ^ 2 / 2`. -/
theorem IsEVISolution.apply_sub_le_of_eventually_dist_le [MetricSpace X] {lam : ℝ} {φ : X → EReal}
    {u : ℝ → X} (hu : IsEVISolution lam φ u) {t K : ℝ} (ht : 0 < t)
    (hK : ∀ᶠ σ in 𝓝[>] t, dist (u σ) (u t) ≤ K * (σ - t)) (y : X) :
    φ (u t) - φ y ≤ ((K * dist (u t) y - lam * (dist (u t) y ^ 2 / 2) : ℝ) : EReal) := by
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · rw [hy, EReal.sub_top]; exact bot_le
  set D := dist (u t) y; have hD : 0 ≤ D := dist_nonneg
  have hL : ((-(K * D) : ℝ) : EReal) ≤
      limsup (fun σ ↦ ((slope (fun r ↦ dist (u r) y ^ 2 / 2) t σ : ℝ) : EReal)) (𝓝[>] t) := by
    refine le_limsup_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [hK, self_mem_nhdsWithin] with σ hσ (hσt : t < σ)
    rw [EReal.coe_le_coe_iff, slope_def_field, le_div_iff₀ (sub_pos.2 hσt)]
    have h₁ : D ≤ dist (u σ) (u t) + dist (u σ) y := dist_comm (u t) (u σ) ▸ dist_triangle _ _ _
    have hsq : D ^ 2 - 2 * D * dist (u σ) (u t) ≤ dist (u σ) y ^ 2 := by
      rcases le_total D (dist (u σ) (u t)) with hle | hle
      · nlinarith [mul_le_mul_of_nonneg_left hle hD, sq_nonneg (dist (u σ) y)]
      · exact (by nlinarith [sq_nonneg (dist (u σ) (u t))] :
          D ^ 2 - 2 * D * dist (u σ) (u t) ≤ (D - dist (u σ) (u t)) ^ 2).trans
          (pow_le_pow_left₀ (sub_nonneg.2 hle) (by linarith) 2)
    nlinarith [mul_le_mul_of_nonneg_left hσ hD]
  have hEVI := (add_le_add hL le_rfl).trans (hu.limsup_slope_add_le hy ht)
  rw [← EReal.coe_toReal (hu.apply_ne_top ht) (hu.apply_ne_bot ht)] at hEVI ⊢
  induction hφy : φ y using EReal.rec with
  | bot =>
    rw [hφy, EReal.bot_sub, ← EReal.coe_add] at hEVI
    exact absurd hEVI (not_le.2 (EReal.bot_lt_coe _))
  | top => exact absurd hφy hy
  | coe q =>
    rw [hφy, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hEVI
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith

private theorem descendingSlope_le_of_eventually_dist_le [MetricSpace X] {lam : ℝ} {φ : X → EReal}
    {u : ℝ → X} (hu : IsEVISolution lam φ u) {t K : ℝ} (ht : 0 < t)
    (hK : ∀ᶠ σ in 𝓝[>] t, dist (u σ) (u t) ≤ K * (σ - t)) :
    descendingSlope φ (u t) ≤ ENNReal.ofReal K := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ descendingSlope_le_of_eventually_le ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (u t)
    (div_pos (NNReal.coe_pos.2 hε) (by positivity : (0 : ℝ) < |lam| + 1)))] with y hy
  rw [Metric.mem_ball, dist_comm, lt_div_iff₀ (by positivity)] at hy
  obtain ⟨σ, hσ, hσt⟩ := (hK.and self_mem_nhdsWithin).exists
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left (dist_nonneg.trans hσ) (sub_pos.2 hσt)
  refine (EReal.toENNReal_le_toENNReal (hu.apply_sub_le_of_eventually_dist_le ht hK y)).trans ?_
  rw [EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add hK0 ε.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  have h₁ : |lam| * dist (u t) y ≤ ε := by nlinarith [dist_nonneg (x := u t) (y := y)]
  have h₂ : -lam * dist (u t) y ^ 2 ≤ |lam| * dist (u t) y ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le_abs lam) (sq_nonneg _)
  have h₃ : |lam| * dist (u t) y ^ 2 ≤ (ε : ℝ) * dist (u t) y := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ (dist_nonneg (x := u t) (y := y))]
  exact ENNReal.ofReal_le_ofReal (by
    nlinarith [mul_nonneg (NNReal.coe_nonneg ε) (dist_nonneg (x := u t) (y := y))])

/-- Along an `EVI_lam` solution `u` of a lower semicontinuous energy `φ` starting in
`{x | φ x ≠ ⊤}`, the real-valued energy at any `t > 0` does not exceed `(φ (u 0)).toReal`. -/
theorem IsEVISolution.toReal_apply_le_zero [PseudoMetricSpace X] {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {u : ℝ → X} (hu : IsEVISolution lam φ u)
    (hu0 : φ (u 0) ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    (φ (u t)).toReal ≤ (φ (u 0)).toReal := by
  have hbot := ne_bot_of_nonempty_eviDomain hlsc ⟨u 0, hu.apply_mem_eviDomain le_rfl⟩
  have hreg := hu.apply_le hlsc (y := u 0) ht
  rw [dist_self, zero_pow two_ne_zero, zero_sub] at hreg
  have hneg : -(Real.exp (lam * t) * dist (u t) (u 0) ^ 2) /
      (2 * ∫ r in 0..t, Real.exp (lam * r)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
      (mul_nonneg zero_le_two (integral_exp_mul_pos lam ht).le)
  exact EReal.toReal_le_toReal (hreg.trans ((add_le_add_right (EReal.coe_le_coe_iff.2 hneg)
    (φ (u 0))).trans_eq (add_zero _))) (hbot _) hu0

/-- Quantitative forward step bound along an `EVI_lam` solution of a lower semicontinuous
`lam`-geodesically convex energy `φ`. -/
theorem GeodesicallyConvex.dist_add_le_of_isEVISolution [MetricSpace X] {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution lam φ u) {s h : ℝ} (hs : 0 ≤ s) (hh0 : 0 < h)
    (hu_top : φ (u s) ≠ ⊤) (hStop : descendingSlope φ (u s) ≠ ⊤)
    (hlam_h : 0 < 1 + lam * h / 2) :
    dist (u s) (u (s + h)) ≤ (descendingSlope φ (u s)).toReal / (1 + lam * h / 2) * h := by
  have hbot := ne_bot_of_nonempty_eviDomain hlsc ⟨u 0, hu.apply_mem_eviDomain le_rfl⟩
  set S : ℝ := (descendingSlope φ (u s)).toReal; have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hsh : 0 < s + h := add_pos_of_nonneg_of_pos hs hh0
  have hge_cs : dist (u s) (u (s + h)) ^ 2 / h ≤ (φ (u s)).toReal - (φ (u (s + h))).toReal := by
    have hfor_eps {ε : ℝ} (hε0 : 0 < ε) (hεh : ε < h) : dist (u (s + ε)) (u (s + h)) ^ 2 /
        (h - ε) ≤ (φ (u s)).toReal - (φ (u (s + h))).toReal := by
      have hsε : 0 < s + ε := add_pos_of_nonneg_of_pos hs hε0
      have hle : s + ε ≤ s + h := by linarith
      have hAC := (hu.isCurveOfMaximalSlope hlsc).absolutelyContinuousOnInterval hsε hsh
      have hae : ∀ᵐ r ∂volume.restrict (Ι (s + ε) (s + h)),
          descendingSlope φ (u r) ^ (2 : ℝ) = metricDerivative u r ^ (2 : ℝ) := by
        rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hle]
        filter_upwards [hu.ae_descendingSlope_eq_metricDerivative hlsc] with r hr hrI
        rw [hr (hsε.trans hrI.1)]
      have heq := hu.apply_eq_add_dissipation hlsc hsε hle
      rw [dissipation_def, curveAction_def, lintegral_congr_ae hae,
        Real.HolderConjugate.two_two.div_add_div_ennreal, ← curveAction_def] at heq
      have hD_fin : curveAction 2 u (s + ε) (s + h) ≠ ∞ := fun hinf ↦ hu.apply_ne_top hsε <| by
        rwa [hinf, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hu.apply_ne_bot hsh)] at heq
      have hcs := hAC.dist_rpow_le_mul_toReal_curveAction (by norm_num : (1 : ℝ) ≤ 2)
        left_mem_uIcc right_mem_uIcc hle hD_fin
      rw [← EReal.coe_toReal (hu.apply_ne_top hsε) (hu.apply_ne_bot hsε),
        ← EReal.coe_toReal (hu.apply_ne_top hsh) (hu.apply_ne_bot hsh),
        ← EReal.coe_ennreal_toReal hD_fin, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
      have hdrop : (φ (u (s + ε))).toReal ≤ (φ (u s)).toReal := by
        simpa [add_comm] using (hu.comp_add_const hs).toReal_apply_le_zero hlsc
          (by simpa using hu_top) hε0
      norm_num at hcs
      exact (div_le_iff₀ (sub_pos.2 hεh)).2 (by nlinarith [sub_pos.2 hεh])
    have hu_cont : ContinuousWithinAt (fun ε : ℝ ↦ u (s + ε)) (Ioi 0) 0 :=
      (hu.continuousOn.continuousWithinAt (mem_Ici.2 hs)).comp_of_eq
        (continuous_const.add continuous_id).continuousWithinAt
        (fun ε (hε : 0 < ε) ↦ mem_Ici.2 (add_nonneg hs hε.le)) (add_zero s)
    have hq_cont : ContinuousWithinAt (fun ε : ℝ ↦ dist (u (s + ε)) (u (s + h)) ^ 2 / (h - ε))
        (Ioi 0) 0 := ((hu_cont.dist continuousWithinAt_const).pow 2).div
      (continuous_const.sub continuous_id).continuousWithinAt (by linarith)
    refine le_of_tendsto (by simpa using hq_cont.tendsto) ?_
    filter_upwards [Ioo_mem_nhdsGT hh0] with ε ⟨hε0, hεh⟩ using hfor_eps hε0 hεh
  set D := dist (u s) (u (s + h))
  rcases eq_or_ne D 0 with hD0 | hD0
  · simp only [D] at hD0 ⊢; rw [hD0]; positivity
  have hDpos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
  have hmul := (ENNReal.div_le_iff (edist_pos.2 (dist_pos.1 hDpos)).ne'
    (edist_ne_top _ _)).1 (hconv.le_descendingSlope hu_top (u (s + h)))
  rw [← EReal.coe_toReal hu_top (hbot _),
    ← EReal.coe_toReal (hu.apply_ne_top hsh) (hu.apply_ne_bot hsh),
    ← EReal.coe_sub, ← EReal.coe_add, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hStop,
    edist_dist, ← ENNReal.ofReal_mul hS0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS0 dist_nonneg)] at hmul
  have hquad2 : (1 + lam * h / 2) * D ^ 2 ≤ S * h * D := by
    have := mul_le_mul_of_nonneg_right
      (hge_cs.trans (by linarith : (φ (u s)).toReal - (φ (u (s + h))).toReal ≤
        S * D - lam / 2 * D ^ 2)) hh0.le
    rw [div_mul_cancel₀ _ hh0.ne'] at this; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam_h]
  nlinarith [mul_le_mul_of_nonneg_left hquad2 (inv_pos.2 hDpos).le, mul_inv_cancel₀ hDpos.ne']

/-- **`λ`-weighted monotonicity of descending slope.** Along an `EVI_lam` solution `u` of a lower
semicontinuous `lam`-geodesically convex energy `φ`, for all `0 < s ≤ t`, `descendingSlope φ (u t)`
is bounded by `ENNReal.ofReal (Real.exp (-(lam * (t - s)))) * descendingSlope φ (u s)`. -/
theorem GeodesicallyConvex.descendingSlope_le_exp_mul_of_isEVISolution [MetricSpace X] {lam : ℝ}
    {φ : X → EReal} (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution lam φ u) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    descendingSlope φ (u t) ≤
      ENNReal.ofReal (Real.exp (-(lam * (t - s)))) * descendingSlope φ (u s) := by
  have hStop : descendingSlope φ (u s) ≠ ⊤ := hu.descendingSlope_ne_top hlsc hs
  set S : ℝ := (descendingSlope φ (u s)).toReal
  rw [← ENNReal.ofReal_toReal hStop, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set K : ℝ := Real.exp (-(lam * (t - s))) * S + ε
  have hK_gt : Real.exp (-(lam * (t - s))) * S < K := by dsimp [K]; linarith [NNReal.coe_pos.2 hε]
  have hstep_s : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (u s) (u (s + h)) ≤ S / (1 + lam * h / 2) * h := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (|lam| + 1)⁻¹)] with h ⟨hh0, hh1⟩
    have hmul := mul_lt_mul_of_pos_left hh1 (by positivity : (0 : ℝ) < |lam| + 1)
    rw [mul_inv_cancel₀ (by positivity)] at hmul
    exact hconv.dist_add_le_of_isEVISolution hlsc hu hs.le hh0 (hu.apply_ne_top hs) hStop
      (by nlinarith [neg_abs_le lam, hh0])
  have hc : ContinuousAt (fun h : ℝ ↦ Real.exp (-(lam * (t - s))) * (S / (1 + lam * h / 2))) 0 :=
    continuousAt_const.mul (continuousAt_const.div (by fun_prop) (by norm_num))
  have hlim : Tendsto (fun h : ℝ ↦ Real.exp (-(lam * (t - s))) * (S / (1 + lam * h / 2)))
      (𝓝[>] 0) (𝓝 (Real.exp (-(lam * (t - s))) * S)) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun σ : ℝ ↦ σ - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_sub_right t).tendsto' t 0 (sub_self t) |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun σ (hσ : t < σ) ↦ sub_pos.2 hσ)
  have hK_ev : ∀ᶠ σ in 𝓝[>] t, dist (u σ) (u t) ≤ K * (σ - t) := by
    filter_upwards [hmap.eventually (hstep_s.and (hlim.eventually (gt_mem_nhds hK_gt))),
      self_mem_nhdsWithin] with σ ⟨hstep, hlt⟩ (hσt : t < σ)
    have hcontr := (hu.comp_add_const hs.le).dist_le
      (hu.comp_add_const (by linarith : 0 ≤ s + (σ - t))) hlsc (sub_nonneg.2 hst)
    simp only [zero_add] at hcontr
    rw [show t - s + s = t by ring, show t - s + (s + (σ - t)) = σ by ring] at hcontr
    rw [dist_comm]
    calc dist (u t) (u σ) ≤ Real.exp (-(lam * (t - s))) * dist (u s) (u (s + (σ - t))) := hcontr
      _ ≤ Real.exp (-(lam * (t - s))) * (S / (1 + lam * (σ - t) / 2) * (σ - t)) := by gcongr
      _ = Real.exp (-(lam * (t - s))) * (S / (1 + lam * (σ - t) / 2)) * (σ - t) := by ring
      _ ≤ K * (σ - t) := by gcongr
  refine (descendingSlope_le_of_eventually_dist_le hu (hs.trans_le hst) hK_ev).trans ?_
  dsimp [K]; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_add_le

/-- Real-valued version of `GeodesicallyConvex.descendingSlope_le_exp_mul_of_isEVISolution`. -/
theorem GeodesicallyConvex.toReal_descendingSlope_le_exp_mul_of_isEVISolution [MetricSpace X]
    {lam : ℝ} {φ : X → EReal} (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution lam φ u) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (descendingSlope φ (u t)).toReal ≤
      Real.exp (-(lam * (t - s))) * (descendingSlope φ (u s)).toReal := by
  have h := hconv.descendingSlope_le_exp_mul_of_isEVISolution hlsc hu hs hst
  rwa [← ENNReal.ofReal_toReal (hu.descendingSlope_ne_top hlsc hs),
    ← ENNReal.ofReal_toReal (hu.descendingSlope_ne_top hlsc (hs.trans_le hst)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)] at h

/-- Along an `EVI_0` solution of a lower semicontinuous `0`-geodesically convex energy, the
descending slope is nonincreasing on `(0, ∞)`. -/
theorem GeodesicallyConvex.antitoneOn_descendingSlope_of_isEVISolution_zero [MetricSpace X]
    {φ : X → EReal} (hconv : GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ)
    {u : ℝ → X} (hu : IsEVISolution 0 φ u) :
    AntitoneOn (fun t ↦ descendingSlope φ (u t)) (Ioi 0) :=
  fun _ hs _ _ hst ↦ by simpa using hconv.descendingSlope_le_exp_mul_of_isEVISolution hlsc hu hs hst

end EquilibriumAndSlope

/-! ### Strong upper gradient property under geodesic convexity -/

section StrongUpperGradient

variable {X : Type*} [MetricSpace X]

private lemma metricDerivative_le_comp_neg (γ : ℝ → X) (r : ℝ) :
    metricDerivative (fun t ↦ γ (-t)) r ≤ metricDerivative γ (-r) := by
  rw [metricDerivative_def, metricDerivative_def]
  have hmap : Tendsto (fun s : ℝ ↦ -s) (𝓝[≠] r) (𝓝[≠] (-r)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto r).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hs ↦ neg_inj.ne.2 hs)
  calc limsup (fun s ↦ edist (γ (-s)) (γ (-r)) / edist s r) (𝓝[≠] r)
      = limsup (fun s ↦ edist (γ (-s)) (γ (-r)) / edist (-s) (-r)) (𝓝[≠] r) := by
        congr 1 with s; simp [edist_neg_neg]
    _ = limsup (fun y ↦ edist (γ y) (γ (-r)) / edist y (-r)) (map (fun s ↦ -s) (𝓝[≠] r)) :=
        limsup_comp (fun y ↦ edist (γ y) (γ (-r)) / edist y (-r)) (fun s ↦ -s) (𝓝[≠] r)
    _ ≤ limsup (fun y ↦ edist (γ y) (γ (-r)) / edist y (-r)) (𝓝[≠] (-r)) :=
        limsup_le_limsup_of_le hmap

private lemma metricDerivative_comp_neg (γ : ℝ → X) (r : ℝ) :
    metricDerivative (fun t ↦ γ (-t)) r = metricDerivative γ (-r) :=
  le_antisymm (metricDerivative_le_comp_neg γ r)
    (by simpa [neg_neg] using metricDerivative_le_comp_neg (fun t ↦ γ (-t)) (-r))

private lemma setLIntegral_comp_neg_Ioo (f : ℝ → ℝ≥0∞) (u v : ℝ) :
    ∫⁻ r in Ioo (-v) (-u), f (-r) = ∫⁻ r in Ioo u v, f r := by
  have hmp : MeasurePreserving (fun r : ℝ ↦ -r) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self _⟩
  have hpre : (fun r : ℝ ↦ -r) ⁻¹' Ioo u v = Ioo (-v) (-u) := by
    ext r; simp only [mem_preimage, mem_Ioo, neg_lt, lt_neg]; exact and_comm
  simpa [hpre] using
    hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding f (Ioo u v)

private lemma setLIntegral_comp_neg_uIoc (f : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ r in Ι (-a) (-b), f (-r) = ∫⁻ r in Ι a b, f r := by
  rw [uIoc, uIoc, ← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc,
    min_neg_neg, max_neg_neg, setLIntegral_comp_neg_Ioo]

private lemma absolutelyContinuousOnInterval_comp_neg {γ : ℝ → X} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ γ (-t)) (-a) (-b) := by
  refine absolutelyContinuousOnInterval_of_edist_le_lintegral
    (m := fun r ↦ metricDerivative γ (-r)) ?_ fun s hs u hu ↦ ?_
  · rw [setLIntegral_comp_neg_uIoc (metricDerivative γ) a b]
    exact hγ.lintegral_metricDerivative_lt_top.ne
  · have hmem {z : ℝ} (hz : z ∈ uIcc (-a) (-b)) : -z ∈ uIcc a b := by
      simp only [mem_uIcc] at hz ⊢
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨by linarith, by linarith⟩
    refine (hγ.edist_le_lintegral_metricDerivative (hmem hs) (hmem hu)).trans_eq ?_
    rw [← setLIntegral_comp_neg_uIoc (metricDerivative γ) (-s) (-u)]; simp

private lemma linteg_toReal_eq {m : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b)
    (hm : AEMeasurable m (volume.restrict (Ioc a b))) (hfin : ∫⁻ r in Ioc a b, m r ≠ ∞) :
    ∫ r in a..b, (m r).toReal = (∫⁻ r in Ioc a b, m r).toReal := by
  have hae : ∀ᵐ r ∂volume.restrict (Ioc a b), m r ≠ ∞ := (ae_lt_top' hm hfin).mono fun _ h ↦ h.ne
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hm.ennreal_toReal.aestronglyMeasurable]
  congr 1; refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hae] with r hr hr_mem
  exact ENNReal.ofReal_toReal (hr hr_mem)

private lemma sub_le_mul_abs_sub_add_sq {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hbot : ∀ x, φ x ≠ ⊥) {γ : ℝ → X} (hγ : LipschitzWith 1 γ)
    {σ τ : ℝ} (hφσ : φ (γ σ) ≠ ⊤) (hφτ : φ (γ τ) ≠ ⊤) (hS : descendingSlope φ (γ σ) ≠ ⊤) :
    (φ (γ σ)).toReal - (φ (γ τ)).toReal ≤
      (descendingSlope φ (γ σ)).toReal * |σ - τ| + (max (-lam) 0 / 2) * |σ - τ| ^ 2 := by
  rcases eq_or_ne (γ σ) (γ τ) with heq | hne
  · rw [heq, sub_self]; positivity
  have hmul := (ENNReal.div_le_iff (edist_pos.2 hne).ne' (edist_ne_top _ _)).1
    (hconv.le_descendingSlope hφσ (γ τ))
  rw [← EReal.coe_toReal hφσ (hbot _), ← EReal.coe_toReal hφτ (hbot _), ← EReal.coe_sub,
    ← EReal.coe_add, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hS, edist_dist,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)] at hmul
  have hdist : dist (γ σ) (γ τ) ≤ |σ - τ| := by simpa [Real.dist_eq] using hγ.dist_le_mul σ τ
  have hC0 : 0 ≤ max (-lam) 0 / 2 := div_nonneg (le_max_right _ _) zero_le_two
  calc (φ (γ σ)).toReal - (φ (γ τ)).toReal
      ≤ (descendingSlope φ (γ σ)).toReal * dist (γ σ) (γ τ) - lam / 2 * dist (γ σ) (γ τ) ^ 2 :=
        by linarith
    _ ≤ (descendingSlope φ (γ σ)).toReal * |σ - τ| - lam / 2 * dist (γ σ) (γ τ) ^ 2 := by gcongr
    _ ≤ (descendingSlope φ (γ σ)).toReal * |σ - τ| + (max (-lam) 0 / 2) * dist (γ σ) (γ τ) ^ 2 :=
        by nlinarith [le_max_left (-lam) 0, sq_nonneg (dist (γ σ) (γ τ))]
    _ ≤ (descendingSlope φ (γ σ)).toReal * |σ - τ| + (max (-lam) 0 / 2) * |σ - τ| ^ 2 := by gcongr

private lemma sum_one_div_pow_le_one {r : ℝ} (hr : 2 ≤ r) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / r ^ (k + 1)) ≤ 1 := by
  have hrpos : 0 < r := by linarith
  suffices ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / r ^ (k + 1)) ≤ 1 - 1 / r ^ n from
    (this N).trans (sub_le_self _ (by positivity))
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ r n]
    have hpos : 0 < r ^ n := pow_pos hrpos n
    have hpow : 1 / (r ^ n * r) + 1 / (r ^ n * r) ≤ 1 / r ^ n :=
      calc 1 / (r ^ n * r) + 1 / (r ^ n * r) = 2 / (r ^ n * r) := by ring
        _ ≤ r / (r ^ n * r) := div_le_div_of_nonneg_right hr (by positivity)
        _ = 1 / r ^ n := by field_simp
    linarith

private lemma dyadic_chain_bound {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ)
    (hbot : ∀ x, φ x ≠ ⊥) {γ : ℝ → X} (hγ : LipschitzWith 1 γ) {u v δ : ℝ} (huv : u < v)
    (hφv : φ (γ v) ≠ ⊤)
    (hI : ∫⁻ σ in Ioo u v, (if φ (γ σ) = ⊤ then ⊤ else descendingSlope φ (γ σ)) ≠ ∞)
    (hδ : 0 < δ) :
    φ (γ u) ≤ φ (γ v) + ((3 * (∫⁻ σ in Ioo u v,
        (if φ (γ σ) = ⊤ then ⊤ else descendingSlope φ (γ σ))).toReal +
      9 * (max (-lam) 0 / 2) * (v - u) ^ 2 + δ : ℝ) : EReal) := by
  set δ' : ℝ := δ / 3; have hδ' : 0 < δ' := by positivity
  set g : X → ℝ≥0∞ := fun x ↦ if φ x = ⊤ then ⊤ else descendingSlope φ x
  set I := ∫⁻ σ in Ioo u v, g (γ σ)
  set C : ℝ := max (-lam) 0 / 2; have hC0 : 0 ≤ C := div_nonneg (le_max_right _ _) zero_le_two
  set J : ℕ → Set ℝ := fun k ↦ Ioo (u + (v - u) / 2 ^ (k + 1)) (u + (v - u) / 2 ^ k)
  have hJ_sub (k : ℕ) : J k ⊆ Ioo u v := fun x hx ↦
    ⟨lt_trans (lt_add_of_pos_right u (div_pos (sub_pos.2 huv) (by positivity))) hx.1,
      hx.2.trans_le (by
        linarith [div_le_self (sub_pos.2 huv).le (one_le_pow₀ one_le_two (n := k))])⟩
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
    intro m n hmn; wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)).symm
    rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
    have hdiv : (v - u) / 2 ^ n ≤ (v - u) / 2 ^ (m + 1) :=
      div_le_div_of_nonneg_left (sub_pos.2 huv).le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hlt))
    linarith [hxm.1, hxn.2, hdiv]
  have hJ_vol (k : ℕ) : volume (J k) = ENNReal.ofReal ((v - u) / 2 ^ (k + 1)) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hJ_vol_pos (k : ℕ) : 0 < volume (J k) := by
    rw [hJ_vol, ENNReal.ofReal_pos]; exact div_pos (sub_pos.2 huv) (by positivity)
  have hJ_vol_ne_top (k : ℕ) : volume (J k) ≠ ∞ := by rw [hJ_vol]; exact ENNReal.ofReal_ne_top
  have hpick (k : ℕ) : ∃ τ ∈ J k, g (γ τ) ≠ ∞ ∧ (g (γ τ)).toReal * ((v - u) / 2 ^ (k + 1)) ≤
      (∫⁻ σ in J k, g (γ σ)).toReal + δ' / 2 ^ (k + 1) := by
    set Ik := ∫⁻ σ in J k, g (γ σ)
    have hIk_ne : Ik ≠ ∞ := ne_top_of_le_ne_top hI (lintegral_mono_set (hJ_sub k))
    set c : ℝ≥0∞ := (Ik + ENNReal.ofReal (δ' / 2 ^ (k + 1))) / volume (J k)
    have hc_ne : c ≠ ∞ := ENNReal.div_ne_top
      (ENNReal.add_ne_top.2 ⟨hIk_ne, ENNReal.ofReal_ne_top⟩) (hJ_vol_pos k).ne'
    have hnot : ¬ ∀ τ ∈ J k, c < g (γ τ) := fun hall ↦ by
      have hge : c * volume (J k) ≤ Ik := (setLIntegral_const (J k) c).symm.trans_le <|
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
          (ae_of_all _ fun τ hτ ↦ (hall τ hτ).le))
      rw [ENNReal.div_mul_cancel (hJ_vol_pos k).ne' (hJ_vol_ne_top k)] at hge
      exact (ENNReal.lt_add_right hIk_ne
        (ENNReal.ofReal_pos.2 (div_pos hδ' (by positivity))).ne').not_ge hge
    push Not at hnot; obtain ⟨τ, hτJ, hτc⟩ := hnot
    refine ⟨τ, hτJ, ne_top_of_le_ne_top hc_ne hτc, ?_⟩
    have hmul : g (γ τ) * volume (J k) ≤ Ik + ENNReal.ofReal (δ' / 2 ^ (k + 1)) :=
      (mul_le_mul_left hτc _).trans (ENNReal.div_mul_cancel (hJ_vol_pos k).ne' (hJ_vol_ne_top k)).le
    rw [hJ_vol] at hmul
    have hmul_r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hIk_ne, ENNReal.ofReal_ne_top⟩) hmul
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (sub_pos.2 huv).le (by positivity)),
      ENNReal.toReal_add hIk_ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg hδ'.le (by positivity))] at hmul_r
  choose τ hτJ hτ_fin hτ_bd using hpick
  have hτ_ne_top (k : ℕ) : φ (γ (τ k)) ≠ ⊤ := fun htop ↦ by have := hτ_fin k; simp [g, htop] at this
  have hτ_slope (k : ℕ) : descendingSlope φ (γ (τ k)) = g (γ (τ k)) := by simp [g, hτ_ne_top k]
  set τ' : ℕ → ℝ := fun k ↦ match k with | 0 => v | k + 1 => τ k
  have hτ'_ne_top (k : ℕ) : φ (γ (τ' k)) ≠ ⊤ := by cases k <;> [exact hφv; exact hτ_ne_top _]
  have hstep (k : ℕ) : (φ (γ (τ' (k + 1)))).toReal - (φ (γ (τ' k))).toReal ≤
      3 * (∫⁻ σ in J k, g (γ σ)).toReal + 3 * (δ' / 2 ^ (k + 1)) +
        9 * C * (v - u) ^ 2 / 4 ^ (k + 1) := by
    have hd_bd : |τ k - τ' k| ≤ 3 * ((v - u) / 2 ^ (k + 1)) := by
      cases k with
      | zero =>
        have hmem := hτJ 0; simp only [J, pow_zero, div_one, add_sub_cancel] at hmem
        have h1 : u + (v - u) / 2 < τ 0 := by simpa using hmem.1
        rw [abs_of_nonpos (by dsimp [τ']; linarith [hmem.2])]; dsimp [τ']; linarith
      | succ m =>
        have hm := hτJ m; have hm1 := hτJ (m + 1); simp only [J, τ'] at hm hm1 ⊢
        rw [abs_of_nonpos (sub_nonpos.2 (hm1.2.trans hm.1).le)]
        have heq : (v - u) / 2 ^ m - (v - u) / 2 ^ (m + 1 + 1) =
            3 * ((v - u) / 2 ^ (m + 1 + 1)) := by
          rw [show m + 1 + 1 = m + 2 from rfl,
            show (2 : ℝ) ^ (m + 2) = 4 * 2 ^ m by rw [pow_add]; norm_num; ring]; ring
        linarith [hm.2, hm1.1, heq]
    have hloc := sub_le_mul_abs_sub_add_sq hconv hbot hγ (hτ_ne_top k) (hτ'_ne_top k)
      (by simpa only [hτ_slope k] using hτ_fin k)
    rw [hτ_slope k] at hloc
    have hmul1 : (g (γ (τ k))).toReal * |τ k - τ' k| ≤
        3 * ((g (γ (τ k))).toReal * ((v - u) / 2 ^ (k + 1))) :=
      (mul_le_mul_of_nonneg_left hd_bd ENNReal.toReal_nonneg).trans_eq (by ring)
    have heq4 : (3 * ((v - u) / 2 ^ (k + 1))) ^ 2 = 9 * (v - u) ^ 2 / 4 ^ (k + 1) := by
      rw [mul_pow, div_pow, ← pow_mul,
        show (2 : ℝ) ^ ((k + 1) * 2) = 4 ^ (k + 1) by rw [mul_comm, pow_mul]; norm_num]; ring
    have hmul2 : C * |τ k - τ' k| ^ 2 ≤ 9 * C * (v - u) ^ 2 / 4 ^ (k + 1) :=
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hd_bd 2).trans_eq heq4)
        hC0).trans_eq (by ring)
    have hτ_bd' := hτ_bd k; dsimp [C] at hmul2 ⊢
    change (φ (γ (τ k))).toReal - (φ (γ (τ' k))).toReal ≤ _; linarith
  have htele (N : ℕ) : (φ (γ (τ' N))).toReal - (φ (γ v)).toReal ≤
      3 * I.toReal + 9 * C * (v - u) ^ 2 + δ := by
    have hsum_step := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hstep k
    rw [Finset.sum_range_sub (fun k ↦ (φ (γ (τ' k))).toReal) N] at hsum_step
    have hsum_J : ∑ k ∈ Finset.range N, (∫⁻ σ in J k, g (γ σ)).toReal ≤ I.toReal := by
      rw [← ENNReal.toReal_sum fun k _ ↦ ne_top_of_le_ne_top hI (lintegral_mono_set (hJ_sub k))]
      refine ENNReal.toReal_mono hI ?_
      rw [← lintegral_biUnion_finset (fun m _ n _ hmn ↦ hJ_disj hmn) (fun _ _ ↦ measurableSet_Ioo)]
      exact lintegral_mono_set (iUnion₂_subset fun k _ ↦ hJ_sub k)
    have hsum_rhs : ∑ k ∈ Finset.range N, (3 * (∫⁻ σ in J k, g (γ σ)).toReal +
          3 * (δ' / 2 ^ (k + 1)) + 9 * C * (v - u) ^ 2 / 4 ^ (k + 1)) =
        3 * (∑ k ∈ Finset.range N, (∫⁻ σ in J k, g (γ σ)).toReal) +
          3 * δ' * (∑ k ∈ Finset.range N, 1 / (2 : ℝ) ^ (k + 1)) +
          9 * C * (v - u) ^ 2 * (∑ k ∈ Finset.range N, 1 / (4 : ℝ) ^ (k + 1)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
      · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_rhs] at hsum_step
    have h4bd := mul_le_mul_of_nonneg_left (sum_one_div_pow_le_one (by norm_num : (2 : ℝ) ≤ 4) N)
      (by positivity : 0 ≤ 9 * C * (v - u) ^ 2)
    have h2bd := mul_le_mul_of_nonneg_left (sum_one_div_pow_le_one (le_refl (2 : ℝ)) N)
      (by positivity : 0 ≤ 3 * δ')
    dsimp [τ', δ'] at hsum_step h2bd ⊢; linarith
  have htele' (N : ℕ) :
      φ (γ (τ N)) ≤ φ (γ v) + ((3 * I.toReal + 9 * C * (v - u) ^ 2 + δ : ℝ) : EReal) := by
    have h1 := htele (N + 1); dsimp [τ'] at h1
    rw [← EReal.coe_toReal (hτ_ne_top N) (hbot _), ← EReal.coe_toReal hφv (hbot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  have hup : Tendsto (fun k : ℕ ↦ u + (v - u) / 2 ^ k) atTop (𝓝 u) := by
    have : (fun k : ℕ ↦ u + (v - u) / 2 ^ k) = fun k ↦ u + (v - u) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [one_div_pow]; ring
    rw [this]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)))
  have hτ_lim : Tendsto τ atTop (𝓝 u) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hup.comp (tendsto_add_atTop_nat 1)) hup (fun k ↦ (hτJ k).1.le) (fun k ↦ (hτJ k).2.le)
  by_contra! hgt
  obtain ⟨k, hk⟩ := (((hγ.continuous.tendsto u).comp hτ_lim).eventually (hlsc (γ u) _ hgt)).exists
  exact (hk.trans_le (htele' k)).false

/-- Measurability of the extended descending slope
`σ ↦ if φ (γ σ) = ⊤ then ⊤ else descendingSlope φ (γ σ)` along a continuous curve `γ` when `φ`
is lower semicontinuous and `lam`-geodesically convex. -/
theorem GeodesicallyConvex.measurable_ite_descendingSlope_comp {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ)
    {γ : ℝ → X} (hγ : Continuous γ) :
    Measurable fun σ ↦ if φ (γ σ) = ⊤ then ⊤ else descendingSlope φ (γ σ) :=
  measurable_of_Ioi fun c ↦ by
    rcases eq_or_ne c ⊤ with rfl | hc
    · simp
    set S_top : Set ℝ := {σ | φ (γ σ) = ⊤}
    have hS_top_eq : S_top = ⋂ n : ℕ, (fun σ ↦ φ (γ σ)) ⁻¹' Ioi (n : EReal) := by
      ext σ; simp only [S_top, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi]
      exact ⟨fun h n ↦ h.symm ▸ EReal.coe_lt_top n, fun h ↦ by
        by_contra hne; obtain ⟨n, hn⟩ := exists_nat_gt (φ (γ σ)).toReal; have hlt := h n
        induction hφ : φ (γ σ) using EReal.rec with
        | bot => simp [hφ] at hlt
        | top => exact hne hφ
        | coe r =>
          rw [hφ, EReal.toReal_coe] at hn; rw [hφ] at hlt
          linarith [show (n : ℝ) < r by exact_mod_cast hlt]⟩
    have hS_top_meas : MeasurableSet S_top := hS_top_eq ▸ MeasurableSet.iInter fun n ↦
      ((hlsc.comp hγ).isOpen_preimage (n : EReal)).measurableSet
    have hlsc_slope : LowerSemicontinuousOn (fun σ ↦ descendingSlope φ (γ σ)) S_topᶜ :=
      (hconv.lowerSemicontinuousOn_descendingSlope (hlsc.lowerSemicontinuousOn _)).comp
        hγ.continuousOn fun _ hσ ↦ hσ
    obtain ⟨U, hU_open, hU_eq⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.1 hlsc_slope c
    have hpre_eq : (fun σ ↦ if φ (γ σ) = ⊤ then ⊤ else descendingSlope φ (γ σ)) ⁻¹' Ioi c =
        S_top ∪ (S_topᶜ ∩ U) := by
      rw [← hU_eq]; ext σ; by_cases hσ : φ (γ σ) = ⊤ <;> simp [S_top, hσ, hc.lt_top]
    exact hpre_eq ▸ hS_top_meas.union (hS_top_meas.compl.inter hU_open.measurableSet)

private lemma arclength_reparam_of_ac {γ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    (γ a = γ b) ∨ ∃ (L : ℝ) (γ' : ℝ → X), 0 < L ∧ LipschitzWith 1 γ' ∧ γ' 0 = γ a ∧ γ' L = γ b ∧
      ∀ h : X → ℝ≥0∞, Measurable (fun σ ↦ h (γ' σ)) →
        ∫⁻ σ in Ioc 0 L, h (γ' σ) = ∫⁻ r in Ι a b, h (γ r) * metricDerivative γ r := by
  have hmd_meas : AEMeasurable (metricDerivative γ) (volume.restrict (Ioc a b)) :=
    uIoc_of_le hab.le ▸ hγ.aemeasurable_metricDerivative
  have hmd_lt : ∫⁻ r in Ioc a b, metricDerivative γ r ≠ ∞ :=
    uIoc_of_le hab.le ▸ hγ.lintegral_metricDerivative_lt_top.ne
  have hmd_int : IntegrableOn (fun r ↦ (metricDerivative γ r).toReal) (Ioc a b) :=
    integrable_toReal_of_lintegral_ne_top hmd_meas hmd_lt
  have hmd_ii : IntervalIntegrable (fun r ↦ (metricDerivative γ r).toReal) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hmd_int
  set s : ℝ → ℝ := fun t ↦ ∫ r in a..(max a (min b t)), (metricDerivative γ r).toReal
  have hs_cont_on :
      ContinuousOn (fun t ↦ ∫ r in a..t, (metricDerivative γ r).toReal) (Icc a b) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (uIcc_of_le hab.le ▸ hmd_int.congr_set_ae Ioc_ae_eq_Icc.symm)
    rwa [uIcc_of_le hab.le] at hcont
  have hs_cont : Continuous s :=
    hs_cont_on.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hs_eq_on {t : ℝ} (ht : t ∈ Icc a b) : s t = ∫ r in a..t, (metricDerivative γ r).toReal := by
    dsimp [s]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hs_a : s a = 0 := by rw [hs_eq_on (left_mem_Icc.2 hab.le), intervalIntegral.integral_same]
  set L : ℝ := s b
  have hs_sub {t₁ t₂ : ℝ} (ha : a ≤ t₁) (h12 : t₁ ≤ t₂) (hb : t₂ ≤ b) :
      s t₂ - s t₁ = ∫ r in t₁..t₂, (metricDerivative γ r).toReal := by
    rw [hs_eq_on ⟨ha, h12.trans hb⟩, hs_eq_on ⟨ha.trans h12, hb⟩]
    exact intervalIntegral.integral_interval_sub_left
      (hmd_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨ha.trans h12, hb⟩)))
      (hmd_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨ha, h12.trans hb⟩)))
  have hs_mono : MonotoneOn s (Icc a b) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    linarith [hs_sub ht₁.1 h12 ht₂.2, intervalIntegral.integral_nonneg (μ := volume) h12 fun r _ ↦
      (ENNReal.toReal_nonneg (a := metricDerivative γ r))]
  have hs_ennreal {t₁ t₂ : ℝ} (ha : a ≤ t₁) (h12 : t₁ ≤ t₂) (hb : t₂ ≤ b) :
      ENNReal.ofReal (s t₂ - s t₁) = ∫⁻ r in Ioc t₁ t₂, metricDerivative γ r := by
    rw [hs_sub ha h12 hb]; have hsub : Ioc t₁ t₂ ⊆ Ioc a b := Ioc_subset_Ioc ha hb
    have hfin' := ne_top_of_le_ne_top hmd_lt (lintegral_mono_set hsub)
    rw [linteg_toReal_eq h12 (hmd_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) hfin',
      ENNReal.ofReal_toReal hfin']
  have hL0 : 0 ≤ L := by
    simpa [L, hs_a] using hs_mono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
  rcases hL0.eq_or_lt with hL_zero | hL_pos
  · left; have h1 := hs_ennreal le_rfl hab.le le_rfl
    dsimp [L] at hL_zero; rw [hs_a, sub_zero, ← hL_zero, ENNReal.ofReal_zero] at h1
    exact edist_eq_zero.1 (le_antisymm ((hγ.edist_le_lintegral_metricDerivative left_mem_uIcc
      right_mem_uIcc).trans_eq (uIoc_of_le hab.le ▸ h1.symm)) bot_le)
  right
  set τ : ℝ → ℝ := fun σ ↦ sInf {t ∈ Icc a b | σ ≤ s t}
  set κ : ℝ → ℝ := fun σ ↦ if σ ≤ 0 then a else if L ≤ σ then b else τ σ
  set γ' : ℝ → X := fun σ ↦ γ (κ σ)
  have hs_ivt {σ : ℝ} (hσ0 : 0 ≤ σ) (hσL : σ ≤ L) : ∃ t₀ ∈ Icc a b, s t₀ = σ :=
    intermediate_value_Icc hab.le hs_cont.continuousOn ⟨by simpa [hs_a] using hσ0, hσL⟩
  have hτ_eq {σ : ℝ} (hσ0 : 0 ≤ σ) (hσL : σ ≤ L) : τ σ ∈ Icc a b ∧ s (τ σ) = σ := by
    set E : Set ℝ := {t ∈ Icc a b | σ ≤ s t}; have hE_bdd : BddBelow E := ⟨a, fun _ ht ↦ ht.1.1⟩
    have hτ_mem : τ σ ∈ E := (isClosed_Icc.inter (isClosed_Ici.preimage hs_cont)).csInf_mem
      ⟨b, right_mem_Icc.2 hab.le, hσL⟩ hE_bdd
    obtain ⟨t₀, ht₀, hst₀⟩ := hs_ivt hσ0 hσL
    exact ⟨hτ_mem.1, le_antisymm
      (hst₀ ▸ hs_mono hτ_mem.1 ht₀ (csInf_le hE_bdd ⟨ht₀, hst₀.ge⟩)) hτ_mem.2⟩
  have hκ_mem (σ : ℝ) : κ σ ∈ Icc a b := by
    dsimp [κ]; split_ifs with h1 h2
    · exact left_mem_Icc.2 hab.le
    · exact right_mem_Icc.2 hab.le
    · exact (hτ_eq (not_le.1 h1).le (not_le.1 h2).le).1
  have hs_κ (σ : ℝ) : s (κ σ) = max 0 (min L σ) := by
    dsimp [κ]; split_ifs with h1 h2
    · rw [hs_a, min_eq_right (h1.trans hL_pos.le), max_eq_left h1]
    · rw [show s b = L from rfl, min_eq_left h2, max_eq_right hL_pos.le]
    · rw [(hτ_eq (not_le.1 h1).le (not_le.1 h2).le).2, min_eq_right (not_le.1 h2).le,
        max_eq_right (not_le.1 h1).le]
  have hγ'_lip : LipschitzWith 1 γ' := LipschitzWith.of_edist_le fun σ₁ σ₂ ↦ by
    have hclamp : |max 0 (min L σ₁) - max 0 (min L σ₂)| ≤ |σ₁ - σ₂| := by
      simpa [Real.dist_eq] using ((LipschitzWith.id.const_min L).const_max 0).dist_le_mul σ₁ σ₂
    have hκ1 := hκ_mem σ₁; have hκ2 := hκ_mem σ₂
    rcases le_total (κ σ₁) (κ σ₂) with h12 | h21
    · refine (hγ.edist_le_lintegral_metricDerivative (Icc_subset_uIcc hκ1)
        (Icc_subset_uIcc hκ2)).trans ?_
      rw [uIoc_of_le h12, ← hs_ennreal hκ1.1 h12 hκ2.2, edist_dist, Real.dist_eq, hs_κ, hs_κ]
      rw [abs_sub_comm (max 0 (min L σ₁)) _, abs_sub_comm σ₁ σ₂] at hclamp
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_sub_comm σ₁ σ₂ ▸ hclamp))
    · rw [edist_comm]; refine (hγ.edist_le_lintegral_metricDerivative (Icc_subset_uIcc hκ2)
        (Icc_subset_uIcc hκ1)).trans ?_
      rw [uIoc_of_le h21, ← hs_ennreal hκ2.1 h21 hκ1.2, edist_dist, Real.dist_eq, hs_κ, hs_κ]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hclamp)
  have hγ'_s {t : ℝ} (ht : t ∈ Icc a b) : γ' (s t) = γ t := by
    have h0 : 0 ≤ s t := by simpa [hs_a] using hs_mono (left_mem_Icc.2 hab.le) ht ht.1
    have hL : s t ≤ L := hs_mono ht (right_mem_Icc.2 hab.le) ht.2; have hκt := hκ_mem (s t)
    have hs_eq : s (κ (s t)) = s t := by rw [hs_κ, min_eq_right hL, max_eq_right h0]
    refine edist_eq_zero.1 (le_antisymm ?_ bot_le)
    rcases le_total (κ (s t)) t with hle | hle
    · refine (hγ.edist_le_lintegral_metricDerivative (Icc_subset_uIcc hκt)
        (Icc_subset_uIcc ht)).trans_eq ?_
      rw [uIoc_of_le hle, ← hs_ennreal hκt.1 hle ht.2, hs_eq, sub_self, ENNReal.ofReal_zero]
    · rw [edist_comm]; refine (hγ.edist_le_lintegral_metricDerivative (Icc_subset_uIcc ht)
        (Icc_subset_uIcc hκt)).trans_eq ?_
      rw [uIoc_of_le hle, ← hs_ennreal ht.1 hle hκt.2, hs_eq, sub_self, ENNReal.ofReal_zero]
  set μ : Measure ℝ := (volume.restrict (Ioc a b)).withDensity (metricDerivative γ)
  have hL_enn : ENNReal.ofReal L = ∫⁻ r in Ioc a b, metricDerivative γ r := by
    simpa [L, hs_a] using hs_ennreal le_rfl hab.le le_rfl
  have : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ, ← hL_enn]
    exact ENNReal.ofReal_lt_top⟩
  have hmap_s : Measure.map s μ = volume.restrict (Ioc 0 L) := Measure.ext_of_Iic _ _ fun c ↦ by
    rw [Measure.map_apply hs_cont.measurable measurableSet_Iic,
      withDensity_apply _ (measurableSet_Iic.preimage hs_cont.measurable),
      Measure.restrict_restrict (measurableSet_Iic.preimage hs_cont.measurable),
      Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge c 0 with hc0 | hc0
    · have hempty1 : (s ⁻¹' Iic c) ∩ Ioc a b = ∅ := eq_empty_iff_forall_notMem.2 fun r hr ↦ by
        have h0 : 0 ≤ s r := by
          simpa [hs_a] using hs_mono (left_mem_Icc.2 hab.le) ⟨hr.2.1.le, hr.2.2⟩ hr.2.1.le
        have hrc : s r ≤ c := hr.1
        linarith
      have hempty2 : Iic c ∩ Ioc 0 L = ∅ := eq_empty_iff_forall_notMem.2 fun r hr ↦ by
        have h1 : r ≤ c := hr.1
        have h2 : 0 < r := hr.2.1
        linarith
      rw [hempty1, hempty2, Measure.restrict_empty, lintegral_zero_measure, measure_empty]
    · rcases le_or_gt L c with hLc | hcL
      · rw [inter_eq_right.2 fun r (hr : r ∈ Ioc a b) ↦
          (hs_mono ⟨hr.1.le, hr.2⟩ (right_mem_Icc.2 hab.le) hr.2).trans hLc,
          inter_eq_right.2 fun r (hr : r ∈ Ioc 0 L) ↦ hr.2.trans hLc, Real.volume_Ioc, sub_zero,
          hL_enn]
      · set F : Set ℝ := {t ∈ Icc a b | s t ≤ c}; have hF_bdd : BddAbove F := ⟨b, fun _ ht ↦ ht.1.2⟩
        set t_c := sSup F
        have ht_mem : t_c ∈ F := (isClosed_Icc.inter (isClosed_Iic.preimage hs_cont)).csSup_mem
          ⟨a, left_mem_Icc.2 hab.le, by simpa [hs_a] using hc0⟩ hF_bdd
        have htc_lt_b : t_c < b := lt_of_le_of_ne ht_mem.1.2 fun h ↦ by
          linarith [show L ≤ c by simpa [L, h] using ht_mem.2]
        obtain ⟨t₀, ht₀, hst₀⟩ := hs_ivt hc0 hcL.le
        have hstc : s t_c = c := le_antisymm ht_mem.2
          (hst₀ ▸ hs_mono ht₀ ht_mem.1 (le_csSup hF_bdd ⟨ht₀, hst₀.le⟩))
        have hinter1 : (s ⁻¹' Iic c) ∩ Ioc a b = Ioc a t_c := by
          ext r; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨hsr, hra, hrb⟩ ↦ ⟨hra, le_csSup hF_bdd ⟨⟨hra.le, hrb⟩, hsr⟩⟩,
            fun ⟨hra, hrtc⟩ ↦ ⟨(hs_mono ⟨hra.le, hrtc.trans ht_mem.1.2⟩ ht_mem.1 hrtc).trans
              hstc.le, hra, hrtc.trans htc_lt_b.le⟩⟩
        have hinter2 : Iic c ∩ Ioc 0 L = Ioc 0 c := by
          ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨hrc, hr0, _⟩ ↦ ⟨hr0, hrc⟩, fun ⟨hr0, hrc⟩ ↦ ⟨hrc, hr0, hrc.trans hcL.le⟩⟩
        rw [hinter1, hinter2, Real.volume_Ioc, sub_zero]
        simpa [hs_a, hstc] using (hs_ennreal le_rfl ht_mem.1.1 ht_mem.1.2).symm
  refine ⟨L, γ', hL_pos, hγ'_lip, hs_a ▸ hγ'_s (left_mem_Icc.2 hab.le),
    hγ'_s (right_mem_Icc.2 hab.le), fun h hh_meas ↦ ?_⟩
  calc ∫⁻ σ in Ioc 0 L, h (γ' σ) = ∫⁻ σ, h (γ' σ) ∂Measure.map s μ := by rw [hmap_s]
    _ = ∫⁻ r, h (γ' (s r)) ∂μ := lintegral_map hh_meas hs_cont.measurable
    _ = ∫⁻ r in Ioc a b, metricDerivative γ r * h (γ' (s r)) :=
        lintegral_withDensity_eq_lintegral_mul₀ hmd_meas
          (hh_meas.comp hs_cont.measurable).aemeasurable
    _ = ∫⁻ r in Ioc a b, h (γ r) * metricDerivative γ r :=
        setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          rw [mul_comm, hγ'_s (Ioc_subset_Icc_self hr)]
    _ = ∫⁻ r in Ι a b, h (γ r) * metricDerivative γ r := by rw [uIoc_of_le hab.le]

private theorem apply_le_add_lintegral_of_lt {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ)
    (hbot : ∀ x, φ x ≠ ⊥) {γ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    φ (γ a) ≤ φ (γ b) + ∫⁻ r in Ι a b,
      (if φ (γ r) = ⊤ then ⊤ else descendingSlope φ (γ r)) * metricDerivative γ r := by
  set g : X → ℝ≥0∞ := fun x ↦ if φ x = ⊤ then ⊤ else descendingSlope φ x
  set I : ℝ≥0∞ := ∫⁻ r in Ι a b, g (γ r) * metricDerivative γ r
  rcases eq_or_ne I ∞ with hI | hI
  · rw [hI, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot _)]; exact le_top
  rcases eq_or_ne (φ (γ b)) ⊤ with hφb | hφb
  · rw [hφb, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]; exact le_top
  rcases arclength_reparam_of_ac hab hγ with heq | ⟨L, γ', hL_pos, hγ'_lip, hγ'0, hγ'L, hrep⟩
  · rw [heq]; exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  have hg_meas : Measurable fun σ ↦ g (γ' σ) :=
    hconv.measurable_ite_descendingSlope_comp hlsc hγ'_lip.continuous
  have hI_reparam : ∫⁻ σ in Ioc 0 L, g (γ' σ) = I := hrep g hg_meas
  have hI_oo_ne : ∫⁻ σ in Ioo 0 L, g (γ' σ) ≠ ∞ :=
    ne_top_of_le_ne_top (hI_reparam ▸ hI) (lintegral_mono_set Ioo_subset_Ioc_self)
  have hφ_reparam_ne_top : ∀ σ ∈ Icc 0 L, φ (γ' σ) ≠ ⊤ := fun σ ⟨hσ0, hσL⟩ ↦ by
    rcases hσL.eq_or_lt with rfl | hσL'
    · rw [hγ'L]; exact hφb
    · have hbd := dyadic_chain_bound hconv hlsc hbot hγ'_lip hσL' (hγ'L ▸ hφb)
        (ne_top_of_le_ne_top hI_oo_ne (lintegral_mono_set (Ioo_subset_Ioo hσ0 le_rfl))) one_pos
      rw [hγ'L] at hbd; exact ne_top_of_le_ne_top (EReal.add_ne_top hφb (EReal.coe_ne_top _)) hbd
  set f : ℝ → ℝ := fun σ ↦ (φ (γ' σ)).toReal
  set C : ℝ := max (-lam) 0 / 2; have hC0 : 0 ≤ C := div_nonneg (le_max_right _ _) zero_le_two
  have hf_edist : ∀ ⦃u⦄, u ∈ uIcc 0 L → ∀ ⦃v⦄, v ∈ uIcc 0 L →
      edist (f u) (f v) ≤ ∫⁻ σ in Ι u v, (3 * g (γ' σ) + ENNReal.ofReal (9 * C * L)) := by
    rw [uIcc_of_le hL_pos.le]; intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · rw [edist_comm, uIoc_comm]; exact this hv hu (le_of_not_ge huv)
    rcases huv.eq_or_lt with rfl | huv_lt
    · simp
    have hI_uv : ∫⁻ σ in Ioo u v, g (γ' σ) ≠ ∞ :=
      ne_top_of_le_ne_top hI_oo_ne (lintegral_mono_set (Ioo_subset_Ioo hu.1 hv.2))
    have hbd1 : f u - f v ≤ 3 * (∫⁻ σ in Ioo u v, g (γ' σ)).toReal + 9 * C * (v - u) ^ 2 :=
      le_of_forall_pos_le_add fun δ hδ ↦ by
        have hd := dyadic_chain_bound hconv hlsc hbot hγ'_lip huv_lt (hφ_reparam_ne_top v hv)
          hI_uv hδ
        rw [← EReal.coe_toReal (hφ_reparam_ne_top u hu) (hbot _),
          ← EReal.coe_toReal (hφ_reparam_ne_top v hv) (hbot _), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hd; dsimp [f, C]; linarith
    have hbd2 : f v - f u ≤ 3 * (∫⁻ σ in Ioo u v, g (γ' σ)).toReal + 9 * C * (v - u) ^ 2 :=
      le_of_forall_pos_le_add fun δ hδ ↦ by
        have hlip_neg : LipschitzWith 1 (fun σ ↦ γ' (-σ)) := by
          simpa [Function.comp_def] using
            hγ'_lip.comp (LipschitzWith.of_edist_le fun x y ↦ by rw [edist_neg_neg])
        have hd := dyadic_chain_bound hconv hlsc hbot hlip_neg (neg_lt_neg huv_lt)
          (by simpa using hφ_reparam_ne_top u hu)
          (by rw [setLIntegral_comp_neg_Ioo (fun σ ↦ g (γ' σ)) u v]; exact hI_uv) hδ
        rw [setLIntegral_comp_neg_Ioo (fun σ ↦ g (γ' σ)) u v] at hd; simp only [neg_neg] at hd
        rw [← EReal.coe_toReal (hφ_reparam_ne_top v hv) (hbot _),
          ← EReal.coe_toReal (hφ_reparam_ne_top u hu) (hbot _), ← EReal.coe_add,
          EReal.coe_le_coe_iff, show (-u - -v) ^ 2 = (v - u) ^ 2 by ring] at hd
        dsimp [f, C]; linarith
    have hv_u : v - u ≤ L := by linarith [hu.1, hv.2]
    have h9CL : 9 * C * (v - u) ^ 2 ≤ 9 * C * L * (v - u) := by
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hC0)
        (mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 hv_u))]
    have hvol : ENNReal.ofReal (9 * C * L * (v - u)) =
        ∫⁻ _ in Ι u v, ENNReal.ofReal (9 * C * L) := by
      rw [setLIntegral_const, Real.volume_uIoc, abs_of_nonneg (sub_nonneg.2 huv),
        ENNReal.ofReal_mul' (sub_nonneg.2 huv)]
    have hI_oo_eq : ∫⁻ σ in Ioo u v, g (γ' σ) = ∫⁻ σ in Ι u v, g (γ' σ) :=
      uIoc_of_le huv ▸ setLIntegral_congr Ioo_ae_eq_Ioc
    rw [edist_dist, Real.dist_eq]
    calc ENNReal.ofReal |f u - f v|
        ≤ ENNReal.ofReal (3 * (∫⁻ σ in Ioo u v, g (γ' σ)).toReal + 9 * C * L * (v - u)) :=
          ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
      _ ≤ ENNReal.ofReal (3 * (∫⁻ σ in Ioo u v, g (γ' σ)).toReal) +
            ENNReal.ofReal (9 * C * L * (v - u)) := ENNReal.ofReal_add_le
      _ = ∫⁻ σ in Ι u v, (3 * g (γ' σ) + ENNReal.ofReal (9 * C * L)) := by
          rw [ENNReal.ofReal_mul zero_le_three, ENNReal.ofReal_ofNat, hI_oo_eq,
            ENNReal.ofReal_toReal (hI_oo_eq ▸ hI_uv), hvol, ← lintegral_const_mul _ hg_meas,
            ← lintegral_add_left (hg_meas.const_mul 3)]
  have hf_fin : ∫⁻ σ in Ι 0 L, (3 * g (γ' σ) + ENNReal.ofReal (9 * C * L)) ≠ ∞ := by
    rw [uIoc_of_le hL_pos.le, lintegral_add_left (hg_meas.const_mul 3),
      lintegral_const_mul _ hg_meas, hI_reparam, setLIntegral_const]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hI,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioc_lt_top.ne⟩
  have hf_ac : AbsolutelyContinuousOnInterval f 0 L :=
    absolutelyContinuousOnInterval_of_edist_le_lintegral hf_fin hf_edist
  have hderiv_bd : ∀ᵐ σ ∂volume.restrict (Ioo 0 L), ‖deriv f σ‖ₑ ≤ g (γ' σ) := by
    filter_upwards [ae_restrict_of_ae hf_ac.ae_differentiableAt, ae_restrict_mem measurableSet_Ioo,
      (ae_lt_top' hg_meas.aemeasurable hI_oo_ne).mono fun _ h ↦ h.ne] with σ hdiff hσ hgσ
    have hσ_mem : σ ∈ Icc 0 L := Ioo_subset_Icc_self hσ
    have hslope : g (γ' σ) = descendingSlope φ (γ' σ) := by
      simp only [g]; split_ifs with htop <;> [simp [g, htop] at hgσ; rfl]
    have hS_ne : descendingSlope φ (γ' σ) ≠ ⊤ := hslope ▸ hgσ
    have hd : HasDerivAt f (deriv f σ) σ :=
      (hdiff ((uIcc_of_le hL_pos.le).symm ▸ hσ_mem)).hasDerivAt
    have hc : Continuous fun h : ℝ ↦ (descendingSlope φ (γ' σ)).toReal + C * h := by fun_prop
    have hlim_rhs : Tendsto (fun h : ℝ ↦ (descendingSlope φ (γ' σ)).toReal + C * h)
        (𝓝[>] (0 : ℝ)) (𝓝 ((descendingSlope φ (γ' σ)).toReal)) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hside (sgn : ℝ) (hsgn : |sgn| = 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
        (hmem : ∀ h ∈ Ioo 0 δ₀, σ + sgn * h ∈ Icc 0 L) :
        -(sgn * deriv f σ) ≤ (descendingSlope φ (γ' σ)).toReal := by
      have hsgn0 : sgn ≠ 0 := fun h0 ↦ by simp [h0] at hsgn
      have hcont_lin : Continuous fun h : ℝ ↦ σ + sgn * h := by fun_prop
      have hmap : Tendsto (fun h : ℝ ↦ σ + sgn * h) (𝓝[>] 0) (𝓝[≠] σ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hcont_lin.tendsto' 0 σ (by ring)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) (heq : σ + sgn * h = σ) ↦
            mul_ne_zero hsgn0 hh.ne' (by linarith))
      have hq : Tendsto (fun h : ℝ ↦ (f σ - f (σ + sgn * h)) / h) (𝓝[>] 0)
          (𝓝 (-(sgn * deriv f σ))) :=
        ((((hasDerivAt_iff_tendsto_slope.1 hd).comp hmap).const_mul sgn).neg).congr'
          (eventually_nhdsWithin_of_forall fun h _ ↦ by
            simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
            field_simp [hsgn0]; ring)
      refine le_of_tendsto_of_tendsto hq hlim_rhs ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with h hh
      have hloc := sub_le_mul_abs_sub_add_sq hconv hbot hγ'_lip (hφ_reparam_ne_top σ hσ_mem)
        (hφ_reparam_ne_top (σ + sgn * h) (hmem h hh)) hS_ne
      have h_abs : |σ - (σ + sgn * h)| = h := by
        rw [sub_add_cancel_left, abs_neg, abs_mul, hsgn, one_mul, abs_of_pos hh.1]
      rw [h_abs] at hloc
      rw [div_le_iff₀ hh.1]; dsimp [f, C] at hloc ⊢; nlinarith [hh.1]
    have hplus : deriv f σ ≤ (descendingSlope φ (γ' σ)).toReal := by
      simpa using hside (-1) (by norm_num) hσ.1
        fun h hh ↦ ⟨by linarith [hh.2], by linarith [hh.1, hσ.2]⟩
    have hminus : -deriv f σ ≤ (descendingSlope φ (γ' σ)).toReal := by
      simpa using hside 1 (by norm_num) (sub_pos.2 hσ.2)
        fun h hh ↦ ⟨by linarith [hσ.1, hh.1], by linarith [hh.2]⟩
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hgσ, hslope]
    exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, hplus⟩)
  have hint_bd : ∫⁻ σ in Ι L 0, ‖deriv f σ‖ₑ ≤ I := by
    rw [uIoc_comm, uIoc_of_le hL_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (lintegral_mono_ae hderiv_bd).trans_eq
      ((setLIntegral_congr Ioo_ae_eq_Ioc).trans hI_reparam)
  have hint_ne : ∫⁻ σ in Ι L 0, ‖deriv f σ‖ₑ ≠ ∞ := ne_top_of_le_ne_top hI hint_bd
  have hle_real : f 0 - f L ≤ I.toReal :=
    calc f 0 - f L ≤ |f 0 - f L| := le_abs_self _
      _ = (‖∫ σ in Ι L 0, deriv f σ‖ₑ).toReal := by
          rw [← hf_ac.symm.integral_deriv_eq_sub,
            intervalIntegral.abs_integral_eq_abs_integral_uIoc, Real.eNorm_eq_ofReal_abs,
            ENNReal.toReal_ofReal (abs_nonneg _)]
      _ ≤ (∫⁻ σ in Ι L 0, ‖deriv f σ‖ₑ).toReal :=
          ENNReal.toReal_mono hint_ne (eNorm_integral_le_lintegral_eNorm _)
      _ ≤ I.toReal := ENNReal.toReal_mono hI hint_bd
  rw [← hγ'0, ← EReal.coe_toReal (hφ_reparam_ne_top 0 (left_mem_Icc.2 hL_pos.le)) (hbot _),
    ← EReal.coe_toReal hφb (hbot _), ← hγ'L]
  change ((f 0 : ℝ) : EReal) ≤ ((f L : ℝ) : EReal) + (I : EReal)
  rw [← ENNReal.ofReal_toReal hI, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **Strong upper gradient property under geodesic convexity.** -/
theorem GeodesicallyConvex.isStrongUpperGradient_ite_descendingSlope {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥) :
    IsStrongUpperGradient φ (fun x ↦ if φ x = ⊤ then ⊤ else descendingSlope φ x) := by
  rw [isStrongUpperGradient_iff]; intro γ a b hγ
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact apply_le_add_lintegral_of_lt hconv hlsc hbot hab hγ
  · simp
  · have hneg := apply_le_add_lintegral_of_lt hconv hlsc hbot (neg_lt_neg hba)
      (absolutelyContinuousOnInterval_comp_neg hγ)
    simp only [neg_neg] at hneg
    refine hneg.trans_eq (congrArg (fun z : ℝ≥0∞ ↦ φ (γ b) + (z : EReal)) ?_)
    refine (setLIntegral_congr_fun measurableSet_uIoc fun r _ ↦ ?_).trans
      (setLIntegral_comp_neg_uIoc
        (fun r ↦ (if φ (γ r) = ⊤ then ⊤ else descendingSlope φ (γ r)) * metricDerivative γ r) a b)
    rw [metricDerivative_comp_neg]

/-- Along an absolutely continuous curve `γ` on `[a, b]` lying in `{x | φ x ≠ ⊤}`, the descending
slope of a lower semicontinuous `lam`-geodesically convex energy `φ` (never taking `⊥`) bounds the
energy drop. -/
theorem GeodesicallyConvex.le_add_lintegral_descendingSlope {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    {γ : ℝ → X} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hdom : ∀ r ∈ Ι a b, φ (γ r) ≠ ⊤) :
    φ (γ a) ≤ φ (γ b) + ∫⁻ r in Ι a b, descendingSlope φ (γ r) * metricDerivative γ r := by
  refine ((isStrongUpperGradient_iff.1
    (hconv.isStrongUpperGradient_ite_descendingSlope hlsc hbot)) hγ).trans_eq
    (congrArg (fun z : ℝ≥0∞ ↦ φ (γ b) + (z : EReal))
      (setLIntegral_congr_fun measurableSet_uIoc fun r hr ↦ ?_))
  rw [ite_eq_right_iff.2 fun h ↦ absurd h (hdom r hr)]

/-- If a lower semicontinuous `lam`-geodesically convex energy `φ` takes only finite values, then
`descendingSlope φ` is a strong upper gradient for `φ`. -/
theorem GeodesicallyConvex.isStrongUpperGradient_descendingSlope {lam : ℝ} {φ : X → EReal}
    (hconv : GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ)
    (htop : ∀ x, φ x ≠ ⊤) (hbot : ∀ x, φ x ≠ ⊥) :
    IsStrongUpperGradient φ (descendingSlope φ) :=
  isStrongUpperGradient_iff.2 fun _ _ _ hγ ↦
    hconv.le_add_lintegral_descendingSlope hlsc hbot hγ fun _ _ ↦ htop _

end StrongUpperGradient

end TauCeti
