/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse

/-!
# Circle-to-Circle Schwarz Reflection from Boundary Modulus Limits

This module proves the boundary-modulus Schwarz reflection principle for holomorphic functions
defined near an arc of `Metric.sphere (0 : ℂ) 1` inside `Metric.ball (0 : ℂ) 1`, without
assuming boundary continuity of the function itself:

- `Complex.exists_holomorphic_extension_of_tendsto_norm_eq_one`: if `f` is holomorphic on
  `ball ξ r ∩ ball 0 1` (`ξ ∈ sphere 0 1`, `r ∈ Ioo 0 1`) and `‖f z‖ → 1` as `z → ζ` within
  `ball 0 1` for every `ζ ∈ ball ξ r ∩ sphere 0 1`, then `f` extends holomorphically to a ball
  `ball ξ r'` (`r' ∈ Ioo 0 r`), maps `ball ξ r' ∩ sphere 0 1` into `sphere 0 1`, and satisfies
  the circle reflection identity `F z = (conj (f (1 / conj z)))⁻¹` for `1 < ‖z‖`.
- `Complex.exists_injOn_holomorphic_extension_of_tendsto_norm_eq_one`: if in addition `f` maps
  `ball ξ r ∩ ball 0 1` into `ball 0 1` and is injective there, then `deriv F ξ ≠ 0` and `F` is
  injective on a smaller ball `ball ξ r''`.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Complex

private lemma ne_zero_of_norm_eq_one {p : ℂ} (hp : ‖p‖ = 1) : p ≠ 0 :=
  fun h ↦ by simp [h] at hp

private lemma conj_mul_self_unit {p : ℂ} (hp : ‖p‖ = 1) : starRingEnd ℂ p * p = 1 := by
  rw [Complex.conj_mul', hp]; norm_num

section SchwarzReflectionModulus

private noncomputable def circleChart (ξ w : ℂ) : ℂ := ξ * ((I - w) / (I + w))

private noncomputable def circleChartInv (ξ z : ℂ) : ℂ := I * (ξ - z) / (ξ + z)

private lemma I_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : I + w ≠ 0 := fun h ↦ by
  have : w = -I := eq_neg_of_add_eq_zero_right h
  rw [this, norm_neg, norm_I] at hw
  exact lt_irrefl 1 hw

private lemma differentiableOn_circleChart (ξ : ℂ) :
    DifferentiableOn ℂ (circleChart ξ) (ball (0 : ℂ) 1) := fun _ hw ↦
  (((differentiableAt_const I).sub differentiableAt_id).div
    ((differentiableAt_const I).add differentiableAt_id)
    (I_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hw)) |>.const_mul ξ).differentiableWithinAt

private lemma differentiableOn_circleChartInv (ξ : ℂ) :
    DifferentiableOn ℂ (circleChartInv ξ) ({-ξ}ᶜ : Set ℂ) := fun z hz ↦ by
  have hne : ξ + z ≠ 0 := fun h ↦ hz (by
    simp only [mem_singleton_iff]; exact eq_neg_of_add_eq_zero_right h)
  exact (((differentiableAt_const ξ).sub differentiableAt_id).const_mul I |>.div
    ((differentiableAt_const ξ).add differentiableAt_id) hne).differentiableWithinAt

private lemma circleChart_circleChartInv {ξ z : ℂ} (hξ : ξ ≠ 0) (hz : z ≠ -ξ) :
    circleChart ξ (circleChartInv ξ z) = z := by
  have hxz : ξ + z ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_right h)
  have hden : I + circleChartInv ξ z ≠ 0 := by
    dsimp only [circleChartInv]
    rw [show I + I * (ξ - z) / (ξ + z) = 2 * ξ * I / (ξ + z) by field_simp [hxz]; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hξ) I_ne_zero) hxz
  dsimp only [circleChart, circleChartInv]
  field_simp [hxz, hden, hξ]
  ring

private lemma norm_circleChart_sq_sub {ξ w : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖I + w‖ ^ 2 - ‖I - w‖ ^ 2 = 4 * w.im ∧ ‖circleChart ξ w‖ = ‖I - w‖ / ‖I + w‖ := by
  have h1 : ‖I + w‖ ^ 2 = w.re ^ 2 + (1 + w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, I_re, zero_add, add_im, I_im]; ring
  have h2 : ‖I - w‖ ^ 2 = w.re ^ 2 + (1 - w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, I_re, zero_sub, sub_im, I_im]; ring
  refine ⟨by linarith, ?_⟩
  rw [circleChart, norm_mul, hξ, one_mul, norm_div]

private lemma norm_circleChart_lt_one_iff {ξ w : ℂ} (hξ : ‖ξ‖ = 1) (hw : ‖w‖ < 1) :
    ‖circleChart ξ w‖ < 1 ↔ 0 < w.im := by
  obtain ⟨hdiff, hnorm⟩ := norm_circleChart_sq_sub (ξ := ξ) hξ
  have hpos : 0 < ‖I + w‖ := norm_pos_iff.mpr (I_add_ne_zero_of_norm_lt_one hw)
  rw [hnorm, div_lt_one hpos, ← sq_lt_sq₀ (norm_nonneg _) hpos.le]
  constructor <;> intro h <;> linarith

private lemma norm_circleChart_eq_one_iff {ξ w : ℂ} (hξ : ‖ξ‖ = 1) (hw : ‖w‖ < 1) :
    ‖circleChart ξ w‖ = 1 ↔ w.im = 0 := by
  obtain ⟨hdiff, hnorm⟩ := norm_circleChart_sq_sub (ξ := ξ) hξ
  have hpos : 0 < ‖I + w‖ := norm_pos_iff.mpr (I_add_ne_zero_of_norm_lt_one hw)
  rw [hnorm, div_eq_one_iff_eq hpos.ne', ← sq_eq_sq₀ (norm_nonneg _) hpos.le]
  constructor <;> intro h <;> linarith

private lemma one_lt_norm_circleChart_iff {ξ w : ℂ} (hξ : ‖ξ‖ = 1) (hw : ‖w‖ < 1) :
    1 < ‖circleChart ξ w‖ ↔ w.im < 0 := by
  obtain ⟨hdiff, hnorm⟩ := norm_circleChart_sq_sub (ξ := ξ) hξ
  have hpos : 0 < ‖I + w‖ := norm_pos_iff.mpr (I_add_ne_zero_of_norm_lt_one hw)
  rw [hnorm, one_lt_div hpos, ← sq_lt_sq₀ hpos.le (norm_nonneg _)]
  constructor <;> intro h <;> linarith

private lemma circleChart_conj_eq {ξ w : ℂ} (hξ : ‖ξ‖ = 1) :
    circleChart ξ (starRingEnd ℂ w) = 1 / starRingEnd ℂ (circleChart ξ w) := by
  have hξ_inv : (starRingEnd ℂ ξ)⁻¹ = ξ :=
    inv_eq_of_mul_eq_one_right (conj_mul_self_unit hξ)
  have h1 : starRingEnd ℂ ((I - w) / (I + w)) =
      (-I - starRingEnd ℂ w) / (-I + starRingEnd ℂ w) := by simp [map_div₀]
  have h2 : ((-I - starRingEnd ℂ w) / (-I + starRingEnd ℂ w))⁻¹ =
      (I - starRingEnd ℂ w) / (I + starRingEnd ℂ w) := by
    have hnum : -I - starRingEnd ℂ w = -(I + starRingEnd ℂ w) := by ring
    have hden : -I + starRingEnd ℂ w = -(I - starRingEnd ℂ w) := by ring
    rw [inv_div, hnum, hden, neg_div_neg_eq]
  rw [circleChart, circleChart, one_div, map_mul, mul_inv, hξ_inv, h1, h2]

private lemma setAverage_ball_conj_odd {v : ℂ → ℝ} {x : ℂ} {ρ : ℝ}
    (hodd : ∀ y ∈ ball x ρ, v (starRingEnd ℂ y) = -v y) (hx : x.im = 0) :
    ⨍ y in ball x ρ, v y ∂volume = 0 := by
  have hmp := conjLIE.measurePreserving
  have hx_conj : conjLIE x = x := by rw [conjLIE_apply, Complex.conj_eq_iff_im]; exact hx
  have him : conjLIE ⁻¹' ball x ρ = ball x ρ := by
    ext y
    rw [mem_preimage, mem_ball, mem_ball]
    conv_lhs => rw [← hx_conj, conjLIE.dist_map y x]
  have hint : ∫ y in ball x ρ, v (conjLIE y) ∂volume = ∫ y in ball x ρ, v y ∂volume := by
    have := hmp.setIntegral_preimage_emb conjLIE.toHomeomorph.isClosedEmbedding.measurableEmbedding
      v (ball x ρ)
    simpa [him] using this
  have hint_neg : ∫ y in ball x ρ, v (conjLIE y) ∂volume = - ∫ y in ball x ρ, v y ∂volume := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_ball fun y hy ↦ hodd y hy
  have hint_zero : ∫ y in ball x ρ, v y ∂volume = 0 := by linarith
  simp [MeasureTheory.setAverage_eq, hint_zero]

private lemma differentiableOn_conj_comp_conj {H : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (ball (starRingEnd ℂ c) r)) :
    DifferentiableOn ℂ (fun w ↦ starRingEnd ℂ (H (starRingEnd ℂ w))) (ball c r) := by
  intro w hw
  have hcw : starRingEnd ℂ w ∈ ball (starRingEnd ℂ c) r := by
    rwa [mem_ball, dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
  have hd : HasDerivAt H (deriv H (starRingEnd ℂ w)) (starRingEnd ℂ w) :=
    (hH.differentiableAt (isOpen_ball.mem_nhds hcw)).hasDerivAt
  have hconj_at : HasDerivAt (fun u : ℂ ↦ starRingEnd ℂ (H (starRingEnd ℂ u)))
      (starRingEnd ℂ (deriv H (starRingEnd ℂ w))) w := by
    rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
    have hcomp : Tendsto (fun u : ℂ ↦ starRingEnd ℂ (slope H (starRingEnd ℂ w) (starRingEnd ℂ u)))
        (𝓝[≠] w) (𝓝 (starRingEnd ℂ (deriv H (starRingEnd ℂ w)))) := by
      refine (Complex.continuous_conj.tendsto _).comp (hd.comp ?_)
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_conj.tendsto w).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
      simpa [ne_eq, (starRingEnd ℂ).injective.eq_iff] using hu
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
    simp [slope_def_field, map_div₀, map_sub]
  exact hconj_at.differentiableAt.differentiableWithinAt

private lemma harmonicAt_neg_comp_conj {u : ℂ → ℝ} {z₀ : ℂ}
    (hu : HarmonicAt u (starRingEnd ℂ z₀)) :
    HarmonicAt (fun z ↦ -u (starRingEnd ℂ z)) z₀ := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (starRingEnd ℂ z₀) hu
  obtain ⟨H, hH_an, hH_eq⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun y hy ↦ hball hy)
  let G : ℂ → ℂ := fun z ↦ -starRingEnd ℂ (H (starRingEnd ℂ z))
  have hG_diff : DifferentiableOn ℂ G (ball z₀ r) :=
    (differentiableOn_conj_comp_conj
      (fun y hy ↦ (hH_an y hy).differentiableAt.differentiableWithinAt)).neg
  have hG_an : AnalyticAt ℂ G z₀ :=
    (hG_diff.analyticOnNhd isOpen_ball) z₀ (mem_ball_self hr)
  have heq : (fun z ↦ -u (starRingEnd ℂ z)) =ᶠ[𝓝 z₀] fun z ↦ (G z).re := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have hcz : starRingEnd ℂ z ∈ ball (starRingEnd ℂ z₀) r := by
      rwa [mem_ball, dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
    simp [G, hH_eq hcz]
  exact (harmonicAt_congr_nhds heq).2 hG_an.harmonicAt_re

/-- **Circle-to-circle Schwarz reflection from boundary modulus limit**: if `f` is holomorphic on
`ball ξ r ∩ ball 0 1` (`ξ ∈ sphere 0 1`, `r ∈ Ioo 0 1`) and `‖f z‖ → 1` as `z → ζ` within
`ball 0 1` for every `ζ ∈ ball ξ r ∩ sphere 0 1`, then `f` extends holomorphically to a ball
`ball ξ r'` (`r' ∈ Ioo 0 r`), mapping `ball ξ r' ∩ sphere 0 1` into `sphere 0 1` and satisfying
`F z = (conj (f (1 / conj z)))⁻¹` for `1 < ‖z‖`. -/
theorem exists_holomorphic_extension_of_tendsto_norm_eq_one
    {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball ξ r ∩ ball 0 1))
    (hbdy : ∀ ζ ∈ ball ξ r ∩ sphere (0 : ℂ) 1,
      Tendsto (fun z ↦ ‖f z‖) (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 1)) :
    ∃ r' ∈ Ioo (0 : ℝ) r, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball ξ r') ∧
      EqOn F f (ball ξ r' ∩ ball 0 1) ∧
      MapsTo F (ball ξ r' ∩ sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) ∧
      ∀ z ∈ ball ξ r', 1 < ‖z‖ → F z = (starRingEnd ℂ (f (1 / starRingEnd ℂ z)))⁻¹ := by
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := ne_zero_of_norm_eq_one hξ_norm
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp (hbdy ξ ⟨mem_ball_self hr.1, hξ⟩) (1 / 2) (by norm_num))
  let r₂ : ℝ := min (r / 2) (r₁ / 2)
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hr.1) (half_pos hr₁_pos)
  have hr₂_lt_r : r₂ < r := (min_le_left _ _).trans_lt (half_lt_self hr.1)
  have hball_nz : ∀ z ∈ ball ξ r₂ ∩ ball (0 : ℂ) 1, 1 / 2 < ‖f z‖ := fun z hz ↦ by
    have hlt := hr₁_spec (lt_of_lt_of_le (mem_ball.mp hz.1)
      ((min_le_right _ _).trans (half_le_self hr₁_pos.le))) hz.2
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hchart_cont : ContinuousAt (circleChart ξ) 0 :=
    ((differentiableOn_circleChart ξ).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  have hball_ξ : ball ξ r₂ ∈ 𝓝 (circleChart ξ 0) := by
    simpa [circleChart] using ball_mem_nhds ξ hr₂_pos
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hchart_cont.preimage_mem_nhds hball_ξ) (ball_mem_nhds (0 : ℂ) one_pos))
  have hδ_ball : ∀ w ∈ ball (0 : ℂ) δ, w ∈ ball (0 : ℂ) 1 ∧ circleChart ξ w ∈ ball ξ r₂ :=
    fun w hw ↦ ⟨(hδ_sub hw).2, (hδ_sub hw).1⟩
  let v : ℂ → ℝ := fun w ↦
    if 0 < w.im then Real.log ‖f (circleChart ξ w)‖
    else if w.im < 0 then -Real.log ‖f (circleChart ξ (starRingEnd ℂ w))‖
    else 0
  have hv_odd : ∀ w : ℂ, v (starRingEnd ℂ w) = -v w := fun w ↦ by
    dsimp only [v]
    rcases lt_trichotomy w.im 0 with him | him | him
    · simp [him, not_lt.mpr him.le]
    · simp [him]
    · simp [him, not_lt.mpr him.le]
  let Upos : Set ℂ := ball (0 : ℂ) δ ∩ {w : ℂ | 0 < w.im}
  let Uneg : Set ℂ := ball (0 : ℂ) δ ∩ {w : ℂ | w.im < 0}
  have hUpos_open : IsOpen Upos :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUneg_open : IsOpen Uneg :=
    isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hdiff_fc : DifferentiableOn ℂ (f ∘ circleChart ξ) Upos :=
    (hf.mono (inter_subset_inter_left _ (ball_subset_ball hr₂_lt_r.le))).comp
      ((differentiableOn_circleChart ξ).mono fun w hw ↦ (hδ_ball w hw.1).1)
      fun w hw ↦ ⟨(hδ_ball w hw.1).2, mem_ball_zero_iff.mpr
        ((norm_circleChart_lt_one_iff hξ_norm (mem_ball_zero_iff.mp (hδ_ball w hw.1).1)).mpr
          hw.2)⟩
  have hfc_nz : ∀ w ∈ Upos, f (circleChart ξ w) ≠ 0 := fun w hw ↦ norm_ne_zero_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans (hball_nz _ ⟨(hδ_ball w hw.1).2, mem_ball_zero_iff.mpr
      ((norm_circleChart_lt_one_iff hξ_norm (mem_ball_zero_iff.mp (hδ_ball w hw.1).1)).mpr
        hw.2)⟩)).ne'
  have hv_cont_pos : ∀ w₀ ∈ Upos, ContinuousAt (fun w ↦ Real.log ‖f (circleChart ξ w)‖) w₀ :=
    fun w₀ hw₀ ↦ ContinuousAt.comp (f := fun w ↦ ‖f (circleChart ξ w)‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (hfc_nz w₀ hw₀)))
      (hdiff_fc.continuousOn.continuousAt (hUpos_open.mem_nhds hw₀)).norm
  have hv_cont : ContinuousOn v (ball (0 : ℂ) δ) := fun w₀ hw₀ ↦ by
    have hw₀_1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hδ_ball w₀ hw₀).1
    rcases lt_trichotomy w₀.im 0 with him | him | him
    · have hc₀ : starRingEnd ℂ w₀ ∈ Upos :=
        ⟨by simpa [mem_ball_zero_iff, Complex.norm_conj] using hw₀, by simp [him]⟩
      have hloc : v =ᶠ[𝓝 w₀] fun w ↦ -Real.log ‖f (circleChart ξ (starRingEnd ℂ w))‖ := by
        filter_upwards [hUneg_open.mem_nhds ⟨hw₀, him⟩] with w hw
        have hw_im : w.im < 0 := hw.2
        simp [v, hw_im, not_lt.mpr hw_im.le]
      have hc_at : ContinuousAt (fun w ↦ -Real.log ‖f (circleChart ξ (starRingEnd ℂ w))‖) w₀ :=
        ((hv_cont_pos _ hc₀).comp Complex.continuous_conj.continuousAt).neg
      exact (hc_at.continuousWithinAt.congr_of_eventuallyEq
        (hloc.filter_mono nhdsWithin_le_nhds) (hloc.self_of_nhds)).congr (fun _ _ ↦ rfl) rfl
    · have hv₀ : v w₀ = 0 := by simp [v, him]
      have hζ_mem : circleChart ξ w₀ ∈ ball ξ r ∩ sphere (0 : ℂ) 1 :=
        ⟨ball_subset_ball hr₂_lt_r.le (hδ_ball w₀ hw₀).2,
          mem_sphere_zero_iff_norm.mpr ((norm_circleChart_eq_one_iff hξ_norm hw₀_1).mpr him)⟩
      have hchart_at : ContinuousAt (circleChart ξ) w₀ :=
        ((differentiableOn_circleChart ξ).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw₀_1))).continuousAt
      have htend_pos : Tendsto (fun w ↦ Real.log ‖f (circleChart ξ w)‖) (𝓝[Upos] w₀) (𝓝 0) := by
        have ht1 : Tendsto (circleChart ξ) (𝓝[Upos] w₀) (𝓝[ball (0 : ℂ) 1] (circleChart ξ w₀)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hchart_at.continuousWithinAt,
            eventually_nhdsWithin_of_forall fun w hw ↦ mem_ball_zero_iff.mpr
              ((norm_circleChart_lt_one_iff hξ_norm
                (mem_ball_zero_iff.mp (hδ_ball w hw.1).1)).mpr hw.2)⟩
        have ht2 : Tendsto (fun w ↦ Real.log ‖f (circleChart ξ w)‖)
            (𝓝[Upos] w₀) (𝓝 (Real.log 1)) :=
          (Real.continuousAt_log one_ne_zero).tendsto.comp ((hbdy _ hζ_mem).comp ht1)
        simpa [Real.log_one] using ht2
      have htend_neg : Tendsto (fun w ↦ -Real.log ‖f (circleChart ξ (starRingEnd ℂ w))‖)
          (𝓝[Uneg] w₀) (𝓝 0) := by
        have ht1 : Tendsto (starRingEnd ℂ) (𝓝[Uneg] w₀) (𝓝[Upos] w₀) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun w hw ↦ ?_⟩
          · show Tendsto (starRingEnd ℂ) (𝓝[Uneg] w₀) (𝓝 w₀)
            conv_rhs => rw [← Complex.conj_eq_iff_im.mpr him]
            exact Complex.continuous_conj.continuousWithinAt
          · have hw_im : w.im < 0 := hw.2
            exact ⟨by simpa [mem_ball_zero_iff, Complex.norm_conj] using hw.1, by simp [hw_im]⟩
        simpa using (htend_pos.comp ht1).neg
      have hv_pos : Tendsto v (𝓝[Upos] w₀) (𝓝 (v w₀)) := by
        rw [hv₀]
        refine htend_pos.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ ?_)
        have hw_im : 0 < w.im := hw.2
        simp [v, hw_im]
      have hv_neg : Tendsto v (𝓝[Uneg] w₀) (𝓝 (v w₀)) := by
        rw [hv₀]
        refine htend_neg.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ ?_)
        have hw_im : w.im < 0 := hw.2
        simp [v, hw_im, not_lt.mpr hw_im.le]
      have hv_zero : Tendsto v (𝓝[{w : ℂ | w.im = 0}] w₀) (𝓝 (v w₀)) := by
        rw [hv₀]
        exact tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun w (hw : w.im = 0) ↦ by simp [v, hw])
      have hcov : ball (0 : ℂ) δ ⊆ Upos ∪ (Uneg ∪ {w : ℂ | w.im = 0}) := fun w hw ↦ by
        rcases lt_trichotomy w.im 0 with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hw, hlt⟩)
        · exact Or.inr (Or.inr heq)
        · exact Or.inl ⟨hw, hgt⟩
      exact (hv_pos.sup (hv_neg.sup hv_zero)).mono_left <| by
        simpa [nhdsWithin_union] using nhdsWithin_mono w₀ hcov
    · have hloc : v =ᶠ[𝓝 w₀] fun w ↦ Real.log ‖f (circleChart ξ w)‖ := by
        filter_upwards [hUpos_open.mem_nhds ⟨hw₀, him⟩] with w hw
        have hw_im : 0 < w.im := hw.2
        simp [v, hw_im]
      exact ((hv_cont_pos w₀ ⟨hw₀, him⟩).continuousWithinAt.congr_of_eventuallyEq
        (hloc.filter_mono nhdsWithin_le_nhds) (hloc.self_of_nhds)).congr (fun _ _ ↦ rfl) rfl
  have hv_harm_pos : ∀ w₀ ∈ Upos, HarmonicAt v w₀ := fun w₀ hw₀ ↦ by
    have hloc_an : AnalyticAt ℂ (fun w ↦ (f (circleChart ξ w₀))⁻¹ * f (circleChart ξ w)) w₀ :=
      AnalyticAt.mul analyticAt_const ((hdiff_fc.analyticOnNhd hUpos_open) w₀ hw₀)
    have hslit : ((f (circleChart ξ w₀))⁻¹ * f (circleChart ξ w₀)) ∈ slitPlane := by
      rw [inv_mul_cancel₀ (hfc_nz w₀ hw₀)]; exact Or.inl one_pos
    let L : ℂ → ℂ := fun w ↦ Complex.log ((f (circleChart ξ w₀))⁻¹ * f (circleChart ξ w)) +
      (Real.log ‖f (circleChart ξ w₀)‖ : ℂ)
    have hL_an : AnalyticAt ℂ L w₀ := (hloc_an.clog hslit).add analyticAt_const
    have hL_re : v =ᶠ[𝓝 w₀] fun w ↦ (L w).re := by
      filter_upwards [hUpos_open.mem_nhds hw₀] with w hw
      have hnz1 := hfc_nz w₀ hw₀
      have hnz2 := hfc_nz w hw
      have hw_im : 0 < w.im := hw.2
      simp only [v, hw_im, ↓reduceIte, L, Complex.add_re, Complex.ofReal_re,
        Complex.log_re, norm_mul, norm_inv]
      rw [Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hnz1)) (norm_ne_zero_iff.mpr hnz2),
        Real.log_inv]
      ring
    exact (harmonicAt_congr_nhds hL_re).2 hL_an.harmonicAt_re
  have hv_harm : HarmonicOnNhd v (ball (0 : ℂ) δ) := by
    refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := (volume : Measure ℂ))
      isOpen_ball hv_cont fun w₀ hw₀ ↦ ?_
    have of_harm : HarmonicAt v w₀ →
        ∃ᶠ ρ in 𝓝[>] (0 : ℝ), ⨍ y in ball w₀ ρ, v y ∂volume = v w₀ := fun hharm ↦ by
      obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt v) w₀ hharm
      have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo (0 : ℝ) ρ₀ := Ioo_mem_nhdsGT hρ₀
      exact hev.frequently.mono fun ρ hρ ↦
        (show HarmonicOnNhd v (closedBall w₀ ρ) from
          fun y hy ↦ hball₀ (closedBall_subset_ball hρ.2 hy)).setAverage_ball_eq hρ.1
    rcases lt_trichotomy w₀.im 0 with him | him | him
    · have hc₀ : starRingEnd ℂ w₀ ∈ Upos :=
        ⟨by simpa [mem_ball_zero_iff, Complex.norm_conj] using hw₀, by simp [him]⟩
      exact of_harm ((harmonicAt_congr_nhds (Eventually.of_forall fun w ↦ by
        rw [hv_odd w, neg_neg])).mpr (harmonicAt_neg_comp_conj (hv_harm_pos _ hc₀)))
    · refine Eventually.frequently (eventually_nhdsWithin_of_forall fun ρ _ ↦ ?_)
      rw [setAverage_ball_conj_odd (fun y _ ↦ hv_odd y) him]; simp [v, him]
    · exact of_harm (hv_harm_pos w₀ ⟨hw₀, him⟩)
  obtain ⟨H, hH_an, hH_re⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hv_harm
  let Φ : ℂ → ℂ := fun w ↦ f (circleChart ξ w) * Complex.exp (-H w)
  have hH_diff_pos : DifferentiableOn ℂ H Upos :=
    fun w hw ↦ (hH_an w hw.1).differentiableAt.differentiableWithinAt
  have hΦ_diff : DifferentiableOn ℂ Φ Upos := hdiff_fc.mul hH_diff_pos.neg.cexp
  have hΦ_norm : ∀ w ∈ Upos, ‖Φ w‖ = 1 := fun w hw ↦ by
    have hpos : 0 < ‖f (circleChart ξ w)‖ := norm_pos_iff.mpr (hfc_nz w hw)
    have hH_w : (H w).re = v w := hH_re hw.1
    have hw_im : 0 < w.im := hw.2
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, hH_w]
    simp only [v, hw_im, ↓reduceIte, Real.exp_neg, Real.exp_log hpos]
    exact mul_inv_cancel₀ hpos.ne'
  let w_base : ℂ := ((δ / 2 : ℝ) : ℂ) * I
  have hw_base : w_base ∈ Upos :=
    ⟨by rw [mem_ball_zero_iff, norm_mul, norm_real, norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hδ_pos).le]; exact half_lt_self hδ_pos,
     by simp [w_base, half_pos hδ_pos]⟩
  have hUpos_conv : Convex ℝ Upos := (convex_ball (0 : ℂ) δ).inter <| by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, smul_im, add_im, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith
  have hΦ_const : EqOn Φ (fun _ ↦ Φ w_base) Upos :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUpos_conv.isPreconnected hUpos_open
      hΦ_diff hw_base fun w hw ↦ by simp [hΦ_norm w hw, hΦ_norm w_base hw_base]
  set c : ℂ := Φ w_base
  have hc_norm : ‖c‖ = 1 := hΦ_norm w_base hw_base
  have hc_conj : c = (starRingEnd ℂ c)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (conj_mul_self_unit hc_norm)).symm
  let Ψ : ℂ → ℂ := fun w ↦ H w + starRingEnd ℂ (H (starRingEnd ℂ w))
  have hΨ_diff : DifferentiableOn ℂ Ψ (ball (0 : ℂ) δ) := by
    have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) δ) :=
      fun w hw ↦ (hH_an w hw).differentiableAt.differentiableWithinAt
    exact hH_diff.add (differentiableOn_conj_comp_conj (by simpa [map_zero] using hH_diff))
  have hΨ_re : ∀ w ∈ ball (0 : ℂ) δ, (Ψ w).re = 0 := fun w hw ↦ by
    have hcw : starRingEnd ℂ w ∈ ball (0 : ℂ) δ := by
      simpa [mem_ball_zero_iff, Complex.norm_conj] using hw
    simp only [Ψ, Complex.add_re, Complex.conj_re, hH_re hw, hH_re hcw, hv_odd w, add_neg_cancel]
  have hexpΨ_const : EqOn (fun w ↦ Complex.exp (Ψ w)) (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) δ) := by
    have hexp0 : Complex.exp (Ψ 0) = 1 := by
      have h0 : Ψ 0 = 0 := Complex.ext (hΨ_re 0 (mem_ball_self hδ_pos)) (by simp [Ψ])
      rw [h0, Complex.exp_zero]
    rw [← hexp0]
    refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) δ).isPreconnected
      isOpen_ball hΨ_diff.cexp (mem_ball_self hδ_pos) fun w hw ↦ ?_
    simp [Complex.norm_exp, hΨ_re w hw, hΨ_re 0 (mem_ball_self hδ_pos)]
  have hexpH_refl : ∀ w ∈ ball (0 : ℂ) δ,
      Complex.exp (H w) = (starRingEnd ℂ (Complex.exp (H (starRingEnd ℂ w))))⁻¹ := fun w hw ↦
    eq_inv_of_mul_eq_one_left <| by
      rw [← Complex.exp_conj, ← Complex.exp_add]; exact hexpΨ_const hw
  have hne_neg : ξ ∈ ({-ξ}ᶜ : Set ℂ) := fun h ↦ hξ0 <| by
    have h' := mem_singleton_iff.mp h
    linear_combination h' / 2
  have hinv_cont : ContinuousAt (circleChartInv ξ) ξ :=
    ((differentiableOn_circleChartInv ξ).differentiableAt
      (isOpen_compl_singleton.mem_nhds hne_neg)).continuousAt
  have hball_0 : ball (0 : ℂ) δ ∈ 𝓝 (circleChartInv ξ ξ) := by
    simpa [circleChartInv] using ball_mem_nhds (0 : ℂ) hδ_pos
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hinv_cont.preimage_mem_nhds hball_0)
      (inter_mem (ball_mem_nhds ξ hr₂_pos) (isOpen_compl_singleton.mem_nhds hne_neg)) :
      (circleChartInv ξ ⁻¹' ball (0 : ℂ) δ ∩ (ball ξ r₂ ∩ ({-ξ} : Set ℂ)ᶜ)) ∈ 𝓝 ξ)
  let r₀ : ℝ := min r' (r₂ / 2)
  have hr₀_pos : 0 < r₀ := lt_min hr'_pos (half_pos hr₂_pos)
  have hr₀_lt : r₀ < r := (min_le_right _ _).trans_lt ((half_lt_self hr₂_pos).trans hr₂_lt_r)
  let F : ℂ → ℂ := fun z ↦ c * Complex.exp (H (circleChartInv ξ z))
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, F, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hsub := hr'_sub (ball_subset_ball (min_le_left _ _) hz)
    exact (((hH_an _ hsub.1).differentiableAt.comp z
      ((differentiableOn_circleChartInv ξ).differentiableAt
        (isOpen_compl_singleton.mem_nhds hsub.2.2))).cexp.const_mul c).differentiableWithinAt
  · intro z hz
    have hsub := hr'_sub (ball_subset_ball (min_le_left _ _) hz.1)
    set w := circleChartInv ξ z
    have hcw : circleChart ξ w = z := circleChart_circleChartInv hξ0 hsub.2.2
    have hw_im : 0 < w.im :=
      (norm_circleChart_lt_one_iff hξ_norm (mem_ball_zero_iff.mp (hδ_ball w hsub.1).1)).mp
        (by rw [hcw]; exact mem_ball_zero_iff.mp hz.2)
    have hΦw : Φ w = c := hΦ_const ⟨hsub.1, hw_im⟩
    dsimp only [F]
    calc c * Complex.exp (H w) = Φ w * Complex.exp (H w) := by rw [hΦw]
      _ = f (circleChart ξ w) * (Complex.exp (-H w) * Complex.exp (H w)) := by simp [Φ, mul_assoc]
      _ = f z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, hcw]
  · intro z hz
    have hsub := hr'_sub (ball_subset_ball (min_le_left _ _) hz.1)
    set w := circleChartInv ξ z
    have hcw : circleChart ξ w = z := circleChart_circleChartInv hξ0 hsub.2.2
    have hw_im : w.im = 0 :=
      (norm_circleChart_eq_one_iff hξ_norm (mem_ball_zero_iff.mp (hδ_ball w hsub.1).1)).mp
        (by rw [hcw]; exact mem_sphere_zero_iff_norm.mp hz.2)
    have hH_w : (H w).re = v w := hH_re hsub.1
    rw [mem_sphere_zero_iff_norm]
    dsimp only [F]
    rw [norm_mul, hc_norm, one_mul, Complex.norm_exp, hH_w]
    simp [v, hw_im]
  · intro z hz hz_gt
    have hsub := hr'_sub (ball_subset_ball (min_le_left _ _) hz)
    set w := circleChartInv ξ z
    have hw_1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hδ_ball w hsub.1).1
    have hcw : circleChart ξ w = z := circleChart_circleChartInv hξ0 hsub.2.2
    have hw_im : w.im < 0 := (one_lt_norm_circleChart_iff hξ_norm hw_1).mp
      (by rw [hcw]; exact hz_gt)
    have hcw_δ : starRingEnd ℂ w ∈ Upos :=
      ⟨by simpa [mem_ball_zero_iff, Complex.norm_conj] using hsub.1, by simp [hw_im]⟩
    have hrefl : circleChart ξ (starRingEnd ℂ w) = 1 / starRingEnd ℂ z := by
      rw [circleChart_conj_eq hξ_norm, hcw]
    have hΦcw : Φ (starRingEnd ℂ w) = c := hΦ_const hcw_δ
    have hf_eq : f (1 / starRingEnd ℂ z) = c * Complex.exp (H (starRingEnd ℂ w)) := by
      rw [← hrefl, ← hΦcw]; simp [Φ, mul_assoc, ← Complex.exp_add]
    rw [hf_eq, map_mul, mul_inv]
    dsimp only [F]
    rw [← hc_conj, hexpH_refl w hsub.1]

/-- **Conformal extension corollary of boundary-modulus Schwarz reflection**: if in addition `f`
is injective on `ball ξ r ∩ ball 0 1`, then the holomorphic extension `F` satisfies `deriv F ξ ≠ 0`
and is injective on a smaller ball `ball ξ r''`. -/
theorem exists_injOn_holomorphic_extension_of_tendsto_norm_eq_one
    {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball ξ r ∩ ball 0 1))
    (hmaps : MapsTo f (ball ξ r ∩ ball 0 1) (ball 0 1))
    (hinj : InjOn f (ball ξ r ∩ ball 0 1))
    (hbdy : ∀ ζ ∈ ball ξ r ∩ sphere (0 : ℂ) 1,
      Tendsto (fun z ↦ ‖f z‖) (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 1)) :
    ∃ r'' ∈ Ioo (0 : ℝ) r, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball ξ r'') ∧
      EqOn F f (ball ξ r'' ∩ ball 0 1) ∧
      MapsTo F (ball ξ r'' ∩ sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) ∧
      deriv F ξ ≠ 0 ∧
      InjOn F (ball ξ r'') := by
  obtain ⟨r', hr', F, hF_diff, hF_eq, hF_sph, hF_refl⟩ :=
    exists_holomorphic_extension_of_tendsto_norm_eq_one hξ hr hf hbdy
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hF_an : AnalyticAt ℂ F ξ := (hF_diff.analyticOnNhd isOpen_ball) ξ (mem_ball_self hr'.1)
  have hF_nc : ∀ᶠ z in 𝓝[≠] ξ, F z ≠ F ξ := by
    by_contra hnot
    have hconst : ∀ᶠ z in 𝓝 ξ, F z = F ξ :=
      ((hF_an.sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero).elim
        (fun h ↦ h.mono fun _ hz ↦ sub_eq_zero.mp hz)
        fun h ↦ False.elim (hnot (h.mono fun _ hz ↦ sub_ne_zero.mp hz))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hconst
    set δ₀ : ℝ := min (min ρ r' / 2) (1 / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos (lt_min hρ hr'.1)) (by norm_num)
    have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_right _ _
    have hδ₀_lt : δ₀ < min ρ r' := (min_le_left _ _).trans_lt (half_lt_self (lt_min hρ hr'.1))
    have mk_pt : ∀ s ∈ Ioo (0 : ℝ) (min ρ r'), ((1 - min s (1 / 2) : ℝ) : ℂ) * ξ ∈
        ball ξ (min ρ r') ∩ ball (0 : ℂ) 1 := fun s hs ↦ by
      set t := min s (1 / 2)
      have ht0 : 0 < t := lt_min hs.1 (by norm_num)
      have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, show ((1 - t : ℝ) : ℂ) * ξ - ξ = ((-t : ℝ) : ℂ) * ξ by
          push_cast; ring, norm_mul, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht0,
          hξ_norm, mul_one]
        exact (min_le_left _ _).trans_lt hs.2
      · rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le),
          hξ_norm, mul_one]
        linarith
    have h1 := mk_pt δ₀ ⟨hδ₀_pos, hδ₀_lt⟩
    have h2 := mk_pt (δ₀ / 2) ⟨half_pos hδ₀_pos, (half_lt_self hδ₀_pos).trans hδ₀_lt⟩
    have heq_f : f (((1 - min δ₀ (1 / 2) : ℝ) : ℂ) * ξ) =
        f (((1 - min (δ₀ / 2) (1 / 2) : ℝ) : ℂ) * ξ) := by
      rw [← hF_eq ⟨ball_subset_ball (min_le_right _ _) h1.1, h1.2⟩,
        ← hF_eq ⟨ball_subset_ball (min_le_right _ _) h2.1, h2.2⟩,
        hball (lt_of_lt_of_le (mem_ball.mp h1.1) (min_le_left _ _)),
        hball (lt_of_lt_of_le (mem_ball.mp h2.1) (min_le_left _ _))]
    have hne : ((1 - min δ₀ (1 / 2) : ℝ) : ℂ) * ξ ≠
        ((1 - min (δ₀ / 2) (1 / 2) : ℝ) : ℂ) * ξ := by
      intro h
      have hn := congrArg norm h
      rw [min_eq_left hδ₀_half, min_eq_left ((half_le_self hδ₀_pos.le).trans hδ₀_half)] at hn
      rw [norm_mul, norm_mul, norm_real, norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
        hξ_norm, mul_one, mul_one] at hn
      linarith
    exact hne (hinj ⟨ball_subset_ball ((min_le_right _ _).trans hr'.2.le) h1.1, h1.2⟩
      ⟨ball_subset_ball ((min_le_right _ _).trans hr'.2.le) h2.1, h2.2⟩ heq_f)
  have hderiv_ne : deriv F ξ ≠ 0 := by
    intro hd₀
    have hF_deriv_nz : ∀ᶠ z in 𝓝[≠] ξ, deriv F z ≠ 0 := by
      rcases hF_an.deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hz
      · exfalso
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hz.and hF_an.eventually_analyticAt)
        set ε₀ : ℝ := min ε r'
        have hε₀ : 0 < ε₀ := lt_min hε hr'.1
        obtain ⟨b, hb_ne, hb_ball⟩ :=
          (hF_nc.and (nhdsWithin_le_nhds (ball_mem_nhds ξ hε₀))).exists
        exact hb_ne (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ξ ε₀).isPreconnected
          (hF_diff.mono (ball_subset_ball (min_le_right _ _)))
          (fun z hz ↦ (hball (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _))).1)
          hb_ball (mem_ball_self hε₀))
      · exact hz
    have hinv_refl_cont : ContinuousAt (fun z : ℂ ↦ 1 / starRingEnd ℂ z) ξ :=
      continuousAt_const.div Complex.continuous_conj.continuousAt
        (by simp [ne_zero_of_norm_eq_one hξ_norm])
    have hinv_refl_self : (1 : ℂ) / starRingEnd ℂ ξ = ξ := by
      rw [one_div]; exact inv_eq_of_mul_eq_one_right (conj_mul_self_unit hξ_norm)
    have hall : ∀ᶠ z in 𝓝 ξ, AnalyticAt ℂ F z ∧ z ∈ ball ξ r' ∧ 1 / starRingEnd ℂ z ∈ ball ξ r ∧
        (z ≠ ξ → F z ≠ F ξ) ∧ (z ≠ ξ → deriv F z ≠ 0) := by
      filter_upwards [hF_an.eventually_analyticAt, isOpen_ball.mem_nhds (mem_ball_self hr'.1),
        hinv_refl_cont.preimage_mem_nhds (by rw [hinv_refl_self]; exact ball_mem_nhds ξ hr.1),
        eventually_nhdsWithin_iff.mp hF_nc, eventually_nhdsWithin_iff.mp hF_deriv_nz] with
        z h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, fun hz ↦ h4 (by simpa using hz), fun hz ↦ h5 (by simpa using hz)⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hall
    have hr₀ : 0 < ρ / 2 := half_pos hρ
    have hsub : ∀ z ∈ closedBall ξ (ρ / 2), dist z ξ < ρ := fun z hz ↦
      lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hρ)
    obtain ⟨δ, hδ, hcard⟩ := TauCeti.localDegree_card hr₀
      (fun z hz ↦ (hball (hsub z hz)).1) (fun z hz hzn ↦ (hball (hsub z hz)).2.2.2.1 hzn)
      (fun z hz hzn ↦ (hball (hsub z (ball_subset_closedBall hz))).2.2.2.2 hzn)
    have hA : AnalyticAt ℂ (fun ζ ↦ F ζ - F ξ) ξ := hF_an.sub analyticAt_const
    have htop : analyticOrderAt (fun ζ ↦ F ζ - F ξ) ξ ≠ ⊤ :=
      TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero hr₀ fun z hz hzn ↦
        sub_ne_zero.mpr ((hball (hsub z (ball_subset_closedBall hz))).2.2.2.1 hzn)
    have h2 : 2 ≤ analyticOrderNatAt (fun ζ ↦ F ζ - F ξ) ξ := by
      have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun ζ ↦ F ζ - F ξ) ξ := by
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
        intro i hi
        interval_cases i
        · simp
        · simpa [iteratedDeriv_one, deriv_sub_const] using hd₀
      simpa [analyticOrderNatAt] using ENat.toNat_le_toNat hle htop
    have hFξ_norm : ‖F ξ‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hF_sph ⟨mem_ball_self hr'.1, hξ⟩)
    set ε : ℝ := min (1 / 2) (δ / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ)
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set w : ℂ := ((1 - ε : ℝ) : ℂ) * F ξ
    have hw_norm : ‖w‖ = 1 - ε := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hε1.le), hFξ_norm, mul_one]
    have hw_ne : w ≠ F ξ := fun h ↦ by
      have h' := congrArg norm h; rw [hw_norm, hFξ_norm] at h'; linarith
    have hw_dist : ‖w - F ξ‖ < δ := by
      rw [show w - F ξ = ((-ε : ℝ) : ℂ) * F ξ by push_cast [w]; ring, norm_mul, norm_real,
        norm_neg, Real.norm_of_nonneg hε0.le, hFξ_norm, mul_one]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    obtain ⟨hfin, hncard, _⟩ := hcard w hw_ne hw_dist
    have hnontriv : {z ∈ ball ξ (ρ / 2) | F z = w}.Nontrivial := by
      have hgt : 1 < {z ∈ ball ξ (ρ / 2) | F z = w}.ncard := by rw [hncard]; omega
      have := hfin.to_subtype
      exact Set.one_lt_ncard_iff_nontrivial.mp hgt
    obtain ⟨a, ha, b, hb, hab⟩ := hnontriv
    have hmem_ball : ∀ z ∈ ball ξ (ρ / 2), F z = w → z ∈ ball ξ r ∩ ball (0 : ℂ) 1 := by
      intro z hz hFz
      have hzb := hball (hsub z (ball_subset_closedBall hz))
      rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
      · exact ⟨ball_subset_ball hr'.2.le hzb.2.1, mem_ball_zero_iff.mpr hlt⟩
      · exfalso
        have hF_norm :=
          mem_sphere_zero_iff_norm.mp (hF_sph ⟨hzb.2.1, mem_sphere_zero_iff_norm.mpr heq⟩)
        rw [hFz, hw_norm] at hF_norm; linarith
      · exfalso
        have hz_inv : 1 / starRingEnd ℂ z ∈ ball ξ r ∩ ball (0 : ℂ) 1 :=
          ⟨hzb.2.2.1, mem_ball_zero_iff.mpr
            (by rw [one_div, norm_inv, Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ hgt)⟩
        have hfz_lt : ‖f (1 / starRingEnd ℂ z)‖ < 1 := mem_ball_zero_iff.mp (hmaps hz_inv)
        have hfz_pos : 0 < ‖f (1 / starRingEnd ℂ z)‖ := by
          by_contra hle
          have h0 : f (1 / starRingEnd ℂ z) = 0 :=
            norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
          have hFw : ‖F z‖ = 0 := by rw [hF_refl z hzb.2.1 hgt, h0, map_zero, inv_zero, norm_zero]
          rw [hFz, hw_norm] at hFw; linarith
        have hF_gt : 1 < ‖F z‖ := by
          rw [hF_refl z hzb.2.1 hgt, norm_inv, Complex.norm_conj]
          exact (one_lt_inv₀ hfz_pos).mpr hfz_lt
        rw [hFz, hw_norm] at hF_gt; linarith
    have ha_mem := hmem_ball a ha.1 ha.2
    have hb_mem := hmem_ball b hb.1 hb.2
    exact hab (hinj ha_mem hb_mem (by
      rw [← hF_eq ⟨(hball (hsub a (ball_subset_closedBall ha.1))).2.1, ha_mem.2⟩,
        ← hF_eq ⟨(hball (hsub b (ball_subset_closedBall hb.1))).2.1, hb_mem.2⟩, ha.2, hb.2]))
  obtain ⟨V, hV, hinjV⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hF_an).mpr hderiv_ne
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.mem_nhds_iff.mp hV
  let r'' : ℝ := min r₁ (r' / 2)
  have hr''_pos : 0 < r'' := lt_min hr₁ (half_pos hr'.1)
  have hr''_lt : r'' < r' := (min_le_right _ _).trans_lt (half_lt_self hr'.1)
  exact ⟨r'', ⟨hr''_pos, hr''_lt.trans hr'.2⟩, F, hF_diff.mono (ball_subset_ball hr''_lt.le),
    hF_eq.mono (inter_subset_inter_left _ (ball_subset_ball hr''_lt.le)),
    hF_sph.mono_left (inter_subset_inter_left _ (ball_subset_ball hr''_lt.le)), hderiv_ne,
    hinjV.mono ((ball_subset_ball (min_le_left _ _)).trans hr₁V)⟩

end SchwarzReflectionModulus

end Complex
