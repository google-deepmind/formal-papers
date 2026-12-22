/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.GradientFlow.EVI.MaximalSlope
public import TauCeti.Analysis.GradientFlow.EVI.Semigroup

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Structural Regularity of `EVI_λ` Gradient Flows

Intrinsic structural regularity of `EVI_λ` gradient flows on metric spaces without assuming
geodesic convexity: dense-domain slope at `⊤`, global slope representation and lower
semicontinuity at `EVI_λ` initial points (Muratori–Savaré), slope monotonicity and instantaneous
regularization (Muratori–Savaré), and energy integrability up to `t = 0`
(Monsaingeon–Tamanini–Vorotnikov).

## Main declarations

* `TauCeti.IsEVISolution.exp_mul_dist_sq_sub_le_integral`,
  `TauCeti.IsEVISolution.integrableOn_toReal_Icc`,
  `TauCeti.IsEVISolution.intervalIntegrable_toReal`,
  `TauCeti.IsEVISolution.exp_mul_dist_sq_sub_le_integral_zero`:
  energy integrability up to `t = 0` and integrated evolution variational inequalities.
* `TauCeti.descendingSlope_eq_top_of_eq_top_of_dense`,
  `TauCeti.IsEVISolution.dist_sq_le_mul_sub`,
  `TauCeti.IsEVISolution.limsup_edist_div_le_descendingSlope`,
  `TauCeti.IsEVISolution.descendingSlope_le_limsup_edist_div`,
  `TauCeti.IsEVISolution.descendingSlope_eq_limsup_edist_div`,
  `TauCeti.IsEVISolution.sub_le_descendingSlope_mul_dist`,
  `TauCeti.descendingSlope_eq_iSup_of_mem_eviDomain`,
  `TauCeti.descendingSlope_eq_iSup_of_eviDomain_eq_univ`,
  `TauCeti.lowerSemicontinuous_descendingSlope_of_eviDomain_eq_univ`:
  global slope representation and lower semicontinuity at `EVI_λ` initial points.
* `TauCeti.IsEVISolution.antitoneOn_exp_mul_descendingSlope`,
  `TauCeti.IsEVISolution.exp_mul_toReal_descendingSlope_le`,
  `TauCeti.integral_exp_mul_integral_exp_two_mul_sub`,
  `TauCeti.IsEVISolution.descendingSlope_sq_le`:
  exponentially weighted slope monotonicity and instantaneous slope regularization.
* `TauCeti.descendingSlope_ite_zero_top`, `TauCeti.witness_eviRegularity_real`:
  non-vacuity witnesses on `ℝ`.

## References

* M. Muratori, G. Savaré, *Gradient flows and evolution variational inequalities in metric
  spaces. I: Structural properties*, J. Funct. Anal. 278 (2020).
* L. Monsaingeon, L. Tamanini, D. Vorotnikov, *The dynamical Schrödinger problem in abstract metric
  spaces*, Adv. Math. 402 (2022).
* Léonard Monsaingeon, Luca Tamanini, Dmitry Vorotnikov, *The dynamical Schr\"odinger problem in
  abstract metric spaces*, arXiv:2012.12005 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace TauCeti

/-! ### Auxiliary helpers -/

section Helpers

private lemma ne_bot_of_isEVISolution {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {φ : X → EReal} {u : ℝ → X} (h : IsEVISolution lam φ u) (hφ : LowerSemicontinuous φ)
    (y : X) : φ y ≠ ⊥ := fun hy ↦ by
  have hle := h.apply_le hφ one_pos (y := y); rw [hy, EReal.bot_add] at hle
  exact h.apply_ne_bot one_pos (le_bot_iff.1 hle)

private lemma coe_toReal_of_isEVISolution {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {φ : X → EReal} {u : ℝ → X} (h : IsEVISolution lam φ u) (hφ : LowerSemicontinuous φ)
    {y : X} (hy : φ y ≠ ⊤) : ((φ y).toReal : EReal) = φ y :=
  EReal.coe_toReal hy (ne_bot_of_isEVISolution h hφ y)

private lemma antitoneOn_toReal {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {φ : X → EReal} {u : ℝ → X} (h : IsEVISolution lam φ u) (hφ : LowerSemicontinuous φ) :
    AntitoneOn (fun t ↦ (φ (u t)).toReal) (Ioi 0) := fun _ ha _ hb hab ↦
  EReal.toReal_le_toReal (h.antitoneOn hφ ha hb hab) (h.apply_ne_bot hb) (h.apply_ne_top ha)

private lemma apply_le_zero {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {φ : X → EReal} {u : ℝ → X} (h : IsEVISolution lam φ u) (hφ : LowerSemicontinuous φ)
    {s : ℝ} (hs : 0 < s) : φ (u s) ≤ φ (u 0) :=
  (h.apply_le hφ hs (y := u 0)).trans <| add_le_of_nonpos_right <| EReal.coe_nonpos.2 <| by
    rw [dist_self, zero_pow two_ne_zero, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
      (mul_pos two_pos (integral_exp_mul_pos lam hs)).le

private lemma integral_exp_mul_eq {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ r in a..b, Real.exp (c * r) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ r ∈ uIcc a b, HasDerivAt (fun r ↦ Real.exp (c * r) / c) (Real.exp (c * r)) r :=
    fun r _ ↦ ((((hasDerivAt_id r).const_mul c).exp).div_const c).congr_deriv
      (by simp only [id_eq, mul_one]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun r ↦ Real.exp (c * r)).intervalIntegrable _ _)]; ring

private lemma tendsto_exp_nhdsGT_zero (lam : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (lam * t)).tendsto 0).mono_left
    nhdsWithin_le_nhds

private lemma tendsto_integral_exp_div (lam : ℝ) :
    Tendsto (fun t : ℝ ↦ (∫ r in 0..t, Real.exp (lam * r)) / t) (𝓝[>] 0) (𝓝 1) :=
  ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (fun h ↦ lt_irrefl 0 h)).1 (by
    simpa using (hasDerivAt_integral_exp_mul_sub lam 0).hasDerivWithinAt)).congr'
    (eventually_nhdsWithin_of_forall fun t _ ↦ by simp [slope_def_field, div_eq_inv_mul])

private lemma tendsto_one_sub_exp_div_two_integral (lam : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (lam * t)) / (2 * ∫ r in 0..t, Real.exp (lam * r)))
      (𝓝[>] 0) (𝓝 (-(lam / 2))) := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (fun h ↦ lt_irrefl 0 h)).1
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp.hasDerivWithinAt)
  have hq := h1.neg.div ((tendsto_integral_exp_div lam).const_mul 2) (by norm_num)
  rw [show (-lam) / (2 * (1 : ℝ)) = -(lam / 2) by ring] at hq
  exact hq.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp [slope_def_field]; field_simp; ring)

private lemma tendsto_exp_mul_div_integral (lam : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (lam * t) * t / ∫ r in 0..t, Real.exp (lam * r))
      (𝓝[>] 0) (𝓝 1) := by
  simpa [inv_div, mul_div_assoc'] using
    (tendsto_exp_nhdsGT_zero lam).mul ((tendsto_integral_exp_div lam).inv₀ one_ne_zero)

private lemma sq_sub_dist_sq_le {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    dist x z ^ 2 - dist y z ^ 2 ≤ 2 * dist x z * dist y x := by
  rcases le_total (dist x z) (dist y x) with hle | hle
  · nlinarith [mul_le_mul_of_nonneg_left hle (dist_nonneg : 0 ≤ dist x z), sq_nonneg (dist y z)]
  · have htri : dist x z - dist y x ≤ dist y z := by
      have := dist_triangle x y z; rw [dist_comm y x]; linarith
    nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hle) htri 2, sq_nonneg (dist y x)]

private lemma sub_le_of_eventually_dist_le {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {φ : X → EReal} {u : ℝ → X} (h : IsEVISolution lam φ u) {t : ℝ} (ht : 0 < t) {K : ℝ}
    (hK : ∀ᶠ σ in 𝓝[>] t, dist (u σ) (u t) ≤ K * (σ - t)) (y : X) :
    φ (u t) - φ y ≤ ((K * dist (u t) y - lam * (dist (u t) y ^ 2 / 2) : ℝ) : EReal) := by
  rcases eq_or_ne (φ y) ⊤ with hy | hy; · rw [hy, EReal.sub_top]; exact bot_le
  have hL : ((-(K * dist (u t) y) : ℝ) : EReal) ≤
      limsup (fun σ ↦ ((slope (fun r ↦ dist (u r) y ^ 2 / 2) t σ : ℝ) : EReal)) (𝓝[>] t) := by
    refine le_limsup_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [hK, self_mem_nhdsWithin] with σ hσ (hσt : t < σ)
    rw [EReal.coe_le_coe_iff, slope_def_field, le_div_iff₀ (sub_pos.2 hσt)]
    nlinarith [sq_sub_dist_sq_le (u t) (u σ) y,
      mul_le_mul_of_nonneg_left hσ (dist_nonneg : 0 ≤ dist (u t) y)]
  have hEVI := (add_le_add hL le_rfl).trans (h.limsup_slope_add_le hy ht)
  rw [← EReal.coe_toReal (h.apply_ne_top ht) (h.apply_ne_bot ht)] at hEVI ⊢
  induction hφy : φ y using EReal.rec with
  | bot =>
    rw [hφy, EReal.bot_sub, ← EReal.coe_add] at hEVI
    exact absurd hEVI (not_le.2 (EReal.bot_lt_coe _))
  | top => exact absurd hφy hy
  | coe q =>
    rw [hφy, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hEVI
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith

private lemma lintegral_descendingSlope_sq_eq {X : Type*} [MetricSpace X] {lam : ℝ}
    {φ : X → EReal} {u : ℝ → X} (h : IsEVISolution lam φ u) (hφ : LowerSemicontinuous φ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (∫⁻ r in Ι s t, descendingSlope φ (u r) ^ (2 : ℝ)) = curveAction 2 u s t ∧
      curveAction 2 u s t ≠ ∞ ∧
      (curveAction 2 u s t).toReal = (φ (u s)).toReal - (φ (u t)).toReal := by
  have ht : 0 < t := hs.trans_le hst
  have h_lin : (∫⁻ r in Ι s t, descendingSlope φ (u r) ^ (2 : ℝ)) = curveAction 2 u s t := by
    rw [curveAction_def]; refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h.ae_descendingSlope_eq_metricDerivative hφ] with r hr hrI
    norm_cast; rw [hr (hs.trans_le (uIcc_of_le hst ▸ uIoc_subset_uIcc hrI).1)]
  have h_diss := h.apply_eq_add_dissipation hφ hs hst
  rw [dissipation_def, h_lin, Real.HolderConjugate.two_two.div_add_div_ennreal,
    ← EReal.coe_toReal (h.apply_ne_top hs) (h.apply_ne_bot hs),
    ← EReal.coe_toReal (h.apply_ne_top ht) (h.apply_ne_bot ht)] at h_diss
  have hfin : curveAction 2 u s t ≠ ∞ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h_diss
    exact EReal.coe_ne_top _ h_diss
  refine ⟨h_lin, hfin, ?_⟩
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h_diss; linarith

end Helpers

/-! ### Dense-domain slope at `⊤` -/

section DenseTop

/-- If `{z | φ z ≠ ⊤}` is dense in a metric space `X` and `φ x = ⊤`, then the descending slope
of `φ` at `x` is `⊤`. -/
theorem descendingSlope_eq_top_of_eq_top_of_dense {X : Type*} [MetricSpace X]
    {φ : X → EReal} {x : X} (hdense : Dense {z : X | φ z ≠ ⊤}) (hx : φ x = ⊤) :
    descendingSlope φ x = ⊤ := by
  have hne : (𝓝[≠] x).NeBot := ⟨fun hbot ↦ by
    obtain ⟨V, hV, hxV, hVsub⟩ := mem_nhdsWithin.1 (hbot ▸ Filter.empty_mem_iff_bot.2 rfl)
    obtain ⟨y, hyV, hytop⟩ := hdense.inter_open_nonempty V hV ⟨x, hxV⟩
    exact hVsub ⟨hyV, fun hyx ↦ hytop (hyx ▸ hx)⟩⟩
  have hfreq : ∃ᶠ y in 𝓝[≠] x, (⊤ : ℝ≥0∞) ≤ (φ x - φ y).toENNReal / edist x y := by
    rw [frequently_iff]; intro U hU
    obtain ⟨V, hVopen, hxV, hVU⟩ := mem_nhdsWithin.1 hU
    obtain ⟨y, hyV, hytop⟩ := hdense.inter_open_nonempty V hVopen ⟨x, hxV⟩
    have hyx : y ≠ x := fun hyx ↦ hytop (hyx ▸ hx)
    have hd0 : edist x y ≠ 0 := (edist_pos.2 hyx.symm).ne'
    refine ⟨y, hVU ⟨hyV, hyx⟩, ?_⟩
    rw [hx, EReal.top_sub hytop, EReal.toENNReal_top, ENNReal.top_div,
      ite_eq_right (edist_ne_top x y)]
  rw [descendingSlope_def]; exact top_le_iff.1 (le_limsup_of_frequently_le hfreq)

end DenseTop

/-! ### Integrability of energy and integral EVI up to `t = 0` -/

section EnergyIntegrability

variable {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {φ : X → EReal} {u : ℝ → X}

/-- **Integrated evolution variational inequality with integral right-hand side** on `[a, b]` for
`0 < a ≤ b`. -/
theorem IsEVISolution.exp_mul_dist_sq_sub_le_integral (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) {y : X} (hy : φ y ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.exp (lam * b) * dist (u b) y ^ 2 / 2 -
        Real.exp (lam * a) * dist (u a) y ^ 2 / 2 ≤
      ∫ s in a..b, Real.exp (lam * s) * ((φ y).toReal - (φ (u s)).toReal) := by
  have hy_coe := coe_toReal_of_isEVISolution h hφ hy
  obtain ⟨K, hK⟩ := ((h.locallyLipschitzOn hφ).mono fun r (hr : r ∈ Icc a b) ↦
    ha.trans_le hr.1).exists_lipschitzOnWith_of_compact isCompact_Icc
  set f : ℝ → ℝ := fun r ↦ dist (u r) y ^ 2 / 2
  set g : ℝ → ℝ := fun r ↦ Real.exp (lam * r) * f r; set M := dist (u a) y + K * (b - a)
  have hM : ∀ r ∈ Icc a b, dist (u r) y ≤ M := fun r hr ↦ by
    have hdist : dist r a ≤ b - a := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]; linarith [hr.2]
    have := (hK.dist_le_mul r hr a ⟨le_rfl, hab⟩).trans
      (mul_le_mul_of_nonneg_left hdist K.val_nonneg)
    linarith [dist_triangle (u r) (u a) y]
  have hfLip : LipschitzOnWith (K * M.toNNReal) f (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ by
      rw [NNReal.coe_mul, Real.coe_toNNReal M (le_trans dist_nonneg (hM a ⟨le_rfl, hab⟩)),
        Real.dist_eq, show f r₁ - f r₂ = (dist (u r₁) y - dist (u r₂) y) *
          (dist (u r₁) y + dist (u r₂) y) / 2 by dsimp [f]; ring,
        abs_div, abs_mul, abs_two, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact (div_le_div_of_nonneg_right (mul_le_mul
        ((abs_dist_sub_le (u r₁) (u r₂) y).trans (hK.dist_le_mul r₁ hr₁ r₂ hr₂))
        (by linarith [hM r₁ hr₁, hM r₂ hr₂] : dist (u r₁) y + dist (u r₂) y ≤ 2 * M)
        (add_nonneg dist_nonneg dist_nonneg) (by positivity)) (by norm_num)).trans_eq (by ring)
  have hfAC := (hfLip.mono (by rw [uIcc_of_le hab])).absolutelyContinuousOnInterval
  have hgAC : AbsolutelyContinuousOnInterval g a b :=
    (((by fun_prop : ContDiff ℝ 1 fun r ↦
      Real.exp (lam * r)).contDiffOn).absolutelyContinuousOnInterval).smul hfAC
  have hae : deriv g ≤ᵐ[volume.restrict (Icc a b)]
      fun r ↦ Real.exp (lam * r) * ((φ y).toReal - (φ (u r)).toReal) := by
    rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hfAC.ae_differentiableAt, hgAC.ae_differentiableAt] with r hfd _ hr
    have hr0 : 0 < r := ha.trans hr.1; have hfd' := hfd (uIoc_subset_uIcc (uIoc_of_le hab ▸ hr))
    have hT : Tendsto (fun σ ↦ ((slope f r σ : ℝ) : EReal)) (𝓝[>] r)
        (𝓝 ((deriv f r : ℝ) : EReal)) := (continuous_coe_real_ereal.tendsto _).comp
      ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi r) (fun h ↦ lt_irrefl r h)).1
        hfd'.hasDerivAt.hasDerivWithinAt)
    have hEVI := h.limsup_slope_add_le hy hr0
    rw [hT.limsup_eq, ← EReal.coe_add, show φ y - φ (u r) =
      (((φ y).toReal - (φ (u r)).toReal : ℝ) : EReal) by rw [EReal.coe_sub, hy_coe,
        EReal.coe_toReal (h.apply_ne_top hr0) (h.apply_ne_bot hr0)], EReal.coe_le_coe_iff] at hEVI
    have hdg : HasDerivAt g (Real.exp (lam * r) * (deriv f r + lam * f r)) r :=
      (((hasDerivAt_id r).const_mul lam).exp.mul hfd'.hasDerivAt).congr_deriv
        (by simp only [id_eq, mul_one]; ring)
    rw [hdg.deriv]; exact mul_le_mul_of_nonneg_left hEVI (Real.exp_pos _).le
  calc Real.exp (lam * b) * dist (u b) y ^ 2 / 2 - Real.exp (lam * a) * dist (u a) y ^ 2 / 2
      = ∫ r in a..b, deriv g r := by rw [hgAC.integral_deriv_eq_sub]; dsimp [g, f]; ring
    _ ≤ ∫ s in a..b, Real.exp (lam * s) * ((φ y).toReal - (φ (u s)).toReal) :=
        intervalIntegral.integral_mono_ae_restrict hab hgAC.intervalIntegrable_deriv
          ((intervalIntegrable_const.sub ((antitoneOn_toReal h hφ).mono fun r hr ↦
            ha.trans_le (uIcc_of_le hab ▸ hr).1).intervalIntegrable).continuousOn_mul
            (by fun_prop)) hae

/-- **Energy integrability up to `t = 0`** (Monsaingeon–Tamanini–Vorotnikov): if `φ` is lower
semicontinuous, finite at some point, and bounded below on bounded sets, then
`t ↦ (φ (u t)).toReal` is integrable on `[0, T]` for every `EVI_λ` solution `u` and `T > 0`. -/
theorem IsEVISolution.integrableOn_toReal_Icc (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) (hdom : ∃ y : X, φ y ≠ ⊤)
    (hlbb : ∀ B : Set X, Bornology.IsBounded B → ∃ c : ℝ, ∀ z ∈ B, (c : EReal) ≤ φ z)
    {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t ↦ (φ (u t)).toReal) (Icc 0 T) volume := by
  obtain ⟨y, hy⟩ := hdom
  obtain ⟨c, hc⟩ := hlbb (u '' Icc 0 T)
    (isCompact_Icc.image_of_continuousOn (h.continuousOn.mono Icc_subset_Ici_self)).isBounded
  set F : ℝ → ℝ := fun t ↦ (φ (u t)).toReal
  have hc_le : ∀ t ∈ Ioc 0 T, c ≤ F t := fun t ht ↦ EReal.coe_le_coe_iff.1 <| by
    simpa [F, EReal.coe_toReal (h.apply_ne_top ht.1) (h.apply_ne_bot ht.1)] using
      hc (u t) ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
  obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT.le⟩
    (((by fun_prop : Continuous fun s ↦ Real.exp (lam * s)).continuousOn.mul
      ((continuous_dist.comp_continuousOn ((h.continuousOn.mono Icc_subset_Ici_self).prodMk
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ y) (Icc 0 T)))).pow 2)).div_const 2)
  set M := Real.exp (lam * s₀) * dist (u s₀) y ^ 2 / 2
  set m₀ := Real.exp (-|lam| * T); have hm₀ : 0 < m₀ := Real.exp_pos _
  set B := ((∫ s in 0..T, Real.exp (lam * s) * |(φ y).toReal - c|) + M) / m₀
  have hB : ∀ a ∈ Ioo 0 T, ∫ s in a..T, (F s - c) ≤ B := fun a ha ↦ by
    have hEVI := h.exp_mul_dist_sq_sub_le_integral hφ hy ha.1 ha.2.le
    have hF : IntervalIntegrable F volume a T := ((antitoneOn_toReal h hφ).mono fun r hr ↦
      ha.1.trans_le (uIcc_of_le ha.2.le ▸ hr).1).intervalIntegrable
    have heyc : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * ((φ y).toReal - c)) volume a T :=
      intervalIntegrable_const.continuousOn_mul (by fun_prop)
    have he_sub : (∫ s in a..T, Real.exp (lam * s) * (F s - c)) =
        (∫ s in a..T, Real.exp (lam * s) * ((φ y).toReal - c)) -
          ∫ s in a..T, Real.exp (lam * s) * ((φ y).toReal - F s) := by
      rw [← intervalIntegral.integral_sub heyc
        ((intervalIntegrable_const.sub hF).continuousOn_mul (by fun_prop))]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hm_int : ∫ s in a..T, m₀ * (F s - c) ≤ ∫ s in a..T, Real.exp (lam * s) * (F s - c) :=
      intervalIntegral.integral_mono_on ha.2.le ((hF.sub intervalIntegrable_const).const_mul m₀)
        ((hF.sub intervalIntegrable_const).continuousOn_mul (by fun_prop)) fun s hs ↦
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by
            nlinarith [neg_abs_le lam, abs_nonneg lam, ha.1.le.trans hs.1, hs.2]))
            (sub_nonneg.2 (hc_le s ⟨ha.1.trans_le hs.1, hs.2⟩))
    have htop1 : ∫ s in a..T, Real.exp (lam * s) * ((φ y).toReal - c) ≤
        ∫ s in 0..T, Real.exp (lam * s) * |(φ y).toReal - c| :=
      (intervalIntegral.integral_mono_on ha.2.le heyc (intervalIntegrable_const.continuousOn_mul
        (by fun_prop)) fun _ _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _)
          (Real.exp_pos _).le).trans <| by
        rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := T)
          (intervalIntegrable_const.continuousOn_mul (by fun_prop))
          (intervalIntegrable_const.continuousOn_mul (by fun_prop))]
        exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha.1.le fun _ _ ↦ by
          positivity)
    rw [intervalIntegral.integral_const_mul, ← le_div_iff₀' hm₀] at hm_int
    refine hm_int.trans (div_le_div_of_nonneg_right ?_ hm₀.le)
    linarith [show Real.exp (lam * a) * dist (u a) y ^ 2 / 2 ≤ M from hs₀ ⟨ha.1.le, ha.2.le⟩,
      show 0 ≤ Real.exp (lam * T) * dist (u T) y ^ 2 / 2 by positivity]
  have hFc : IntegrableOn (fun s ↦ F s - c) (Ioc 0 T) volume := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := B)
      (a := fun n : ℕ ↦ T / (n + 2 : ℝ)) (l := atTop) (fun n ↦
        (((antitoneOn_toReal h hφ).mono fun t (ht : t ∈ Icc _ T) ↦
          lt_of_lt_of_le (by positivity) ht.1).integrableOn_isCompact isCompact_Icc |>.mono_set
            Ioc_subset_Icc_self).sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ ?_)
    have ha_pos : 0 < T / (n + 2 : ℝ) := by positivity
    have ha_lt : T / (n + 2 : ℝ) < T := div_lt_self hT (by linarith)
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ Real.norm_of_nonneg
        (sub_nonneg.2 (hc_le s ⟨ha_pos.trans hs.1, hs.2⟩)),
      ← intervalIntegral.integral_of_le ha_lt.le]
    exact hB _ ⟨ha_pos, ha_lt⟩
  simpa [integrableOn_Icc_iff_integrableOn_Ioc, Pi.add_def, sub_add_cancel] using
    hFc.add (integrableOn_const (C := c) (hs := measure_Ioc_lt_top.ne))

/-- **Interval integrability of energy up to `t = 0`**: under the assumptions of
`TauCeti.IsEVISolution.integrableOn_toReal_Icc`, `t ↦ (φ (u t)).toReal` is interval integrable on
`[0, T]`. -/
theorem IsEVISolution.intervalIntegrable_toReal (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) (hdom : ∃ y : X, φ y ≠ ⊤)
    (hlbb : ∀ B : Set X, Bornology.IsBounded B → ∃ c : ℝ, ∀ z ∈ B, (c : EReal) ≤ φ z)
    {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun t ↦ (φ (u t)).toReal) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
    (h.integrableOn_toReal_Icc hφ hdom hlbb hT)

/-- **Integrated evolution variational inequality up to `a = 0`**: for `0 ≤ a ≤ b` with `0 < b`,
when `φ` is lower semicontinuous and bounded below on bounded sets and `φ y ≠ ⊤`,
`(e^{λb}/2) d(u b, y)² - (e^{λa}/2) d(u a, y)² ≤ ∫_a^b e^{λs} (φ y - φ (u s)) ds`. -/
theorem IsEVISolution.exp_mul_dist_sq_sub_le_integral_zero (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ)
    (hlbb : ∀ B : Set X, Bornology.IsBounded B → ∃ c : ℝ, ∀ z ∈ B, (c : EReal) ≤ φ z)
    {y : X} (hy : φ y ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    Real.exp (lam * b) * dist (u b) y ^ 2 / 2 -
        Real.exp (lam * a) * dist (u a) y ^ 2 / 2 ≤
      ∫ s in a..b, Real.exp (lam * s) * ((φ y).toReal - (φ (u s)).toReal) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have h_int : IntervalIntegrable
        (fun s ↦ Real.exp (lam * s) * ((φ y).toReal - (φ (u s)).toReal)) volume 0 b :=
      (intervalIntegrable_const.sub
        (h.intervalIntegrable_toReal hφ ⟨y, hy⟩ hlbb hb)).continuousOn_mul (by fun_prop)
    have h_prim : ContinuousOn (fun a ↦ ∫ s in a..b,
        Real.exp (lam * s) * ((φ y).toReal - (φ (u s)).toReal)) (Icc 0 b) := by
      rw [← uIcc_of_le hb.le]
      exact intervalIntegral.continuousOn_primitive_interval_left
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).1 h_int |>.mono_set
          (by rw [uIcc_of_le hb.le]))
    have hlhs : ContinuousWithinAt (fun a ↦ Real.exp (lam * b) * dist (u b) y ^ 2 / 2 -
        Real.exp (lam * a) * dist (u a) y ^ 2 / 2) (Ioc 0 b) 0 :=
      continuousWithinAt_const.sub ((((by fun_prop : Continuous fun a ↦
        Real.exp (lam * a)).continuousWithinAt).mul ((((h.continuousOn 0 self_mem_Ici).mono
          (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)).dist
            continuousWithinAt_const).pow 2)).div_const 2)
    exact hlhs.closure_le (by rw [closure_Ioc hb.ne]; exact ⟨le_rfl, hb.le⟩)
      ((h_prim 0 ⟨le_rfl, hb.le⟩).mono Ioc_subset_Icc_self) fun s hs ↦
      h.exp_mul_dist_sq_sub_le_integral hφ hy hs.1 hs.2
  · exact h.exp_mul_dist_sq_sub_le_integral hφ hy ha_pos hab

end EnergyIntegrability

/-! ### Global slope representation at `EVI_λ` initial points (Muratori–Savaré) -/

section GlobalSlope

variable {X : Type*} [MetricSpace X] {lam : ℝ} {φ : X → EReal} {u : ℝ → X}

/-- **Squared-distance energy bound from `t = 0`**: for an `EVI_λ` solution `u` of a lower
semicontinuous energy starting at `φ (u 0) ≠ ⊤`,
`d(u 0, u t)² ≤ t ((φ (u 0)).toReal - (φ (u t)).toReal)` for all `t > 0`. -/
theorem IsEVISolution.dist_sq_le_mul_sub (h : IsEVISolution lam φ u) (hφ : LowerSemicontinuous φ)
    (h₀ : φ (u 0) ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    dist (u 0) (u t) ^ 2 ≤ t * ((φ (u 0)).toReal - (φ (u t)).toReal) := by
  have h_pos : ∀ s ∈ Ioo 0 t,
      dist (u s) (u t) ^ 2 ≤ (t - s) * ((φ (u 0)).toReal - (φ (u t)).toReal) := fun s hs ↦ by
    obtain ⟨-, hfin, hA⟩ := lintegral_descendingSlope_sq_eq h hφ hs.1 hs.2.le
    have hH := ((h.isCurveOfMaximalSlope hφ).absolutelyContinuousOnInterval hs.1
      ht).dist_rpow_le_mul_toReal_curveAction (by norm_num : (1 : ℝ) ≤ 2)
      left_mem_uIcc right_mem_uIcc hs.2.le hfin
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show dist (u s) (u t) ^ (2 : ℝ) = dist (u s) (u t) ^ 2 by norm_cast, hA] at hH
    exact hH.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (EReal.toReal_le_toReal (apply_le_zero h hφ hs.1) (h.apply_ne_bot hs.1) h₀) _)
      (sub_nonneg.2 hs.2.le))
  have hcont : ContinuousWithinAt (fun s ↦ dist (u s) (u t) ^ 2) (Ioo 0 t) 0 :=
    (((h.continuousOn 0 self_mem_Ici).mono
      (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)).dist continuousWithinAt_const).pow 2
  simpa using hcont.closure_le (by rw [closure_Ioo ht.ne]; exact ⟨le_rfl, ht.le⟩)
    ((continuous_const.sub continuous_id).mul continuous_const).continuousWithinAt h_pos

/-- **Initial speed bounded by descending slope**: for an `EVI_λ` solution `u` starting at
`φ (u 0) ≠ ⊤`, `limsup_{t ↓ 0} edist (u t) (u 0) / t ≤ descendingSlope φ (u 0)`. -/
theorem IsEVISolution.limsup_edist_div_le_descendingSlope (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) (h₀ : φ (u 0) ≠ ⊤) :
    limsup (fun t : ℝ ↦ edist (u t) (u 0) / ENNReal.ofReal t) (𝓝[>] 0) ≤
      descendingSlope φ (u 0) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | _; · exact le_top
  obtain ⟨k, hk, hkc⟩ := exists_between hc
  have hktop : k ≠ ⊤ := ne_top_of_lt hkc
  have hKpos : 0 < k.toReal := ENNReal.toReal_pos ((bot_le.trans_lt hk).ne') hktop
  rw [descendingSlope_def] at hk
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [((h.continuousOn 0 self_mem_Ici).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually (eventually_nhdsWithin_iff.1
      (eventually_lt_of_limsup_lt hk)), self_mem_nhdsWithin] with t ht_sl (ht : 0 < t)
  by_cases hut : u t = u 0; · simp [hut]
  have h_rate : (φ (u 0) - φ (u t)).toENNReal / edist (u 0) (u t) < k := ht_sl hut
  rw [← coe_toReal_of_isEVISolution h hφ h₀,
    ← EReal.coe_toReal (h.apply_ne_top ht) (h.apply_ne_bot ht), ← EReal.coe_sub,
    EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_toReal hktop,
    ENNReal.div_lt_iff (Or.inl (by simpa using Ne.symm hut)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hKpos.le] at h_rate
  have hd_le : dist (u 0) (u t) ≤ k.toReal * t := by
    have := (h.dist_sq_le_mul_sub hφ h₀ ht).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_lt_ofReal_iff'.1 h_rate).1.le ht.le)
    nlinarith [dist_pos.2 (Ne.symm hut)]
  refine ENNReal.div_le_of_le_mul ?_; rw [edist_dist, dist_comm (u t)]
  exact (ENNReal.ofReal_le_ofReal hd_le).trans <| by
    rw [ENNReal.ofReal_mul hKpos.le, ENNReal.ofReal_toReal hktop]
    exact mul_le_mul_of_nonneg_right hkc.le (by positivity)

/-- **Descending slope bounded by right speed** at every positive time along an `EVI_λ` solution. -/
theorem IsEVISolution.descendingSlope_le_limsup_edist_div (h : IsEVISolution lam φ u)
    {t : ℝ} (ht : 0 < t) :
    descendingSlope φ (u t) ≤
      limsup (fun s : ℝ ↦ edist (u (t + s)) (u t) / ENNReal.ofReal s) (𝓝[>] 0) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hctop; · exact le_top
  obtain ⟨k, hk, hkc⟩ := exists_between hc
  have hktop : k ≠ ⊤ := ne_top_of_lt hkc
  have hmap : Tendsto (fun σ ↦ σ - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((continuous_id.sub
      continuous_const).tendsto' t 0 (sub_self t) |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun σ (hσ : t < σ) ↦ mem_Ioi.2 (sub_pos.2 hσ))
  have hK : ∀ᶠ σ in 𝓝[>] t, dist (u σ) (u t) ≤ k.toReal * (σ - t) := by
    filter_upwards [hmap.eventually (eventually_lt_of_limsup_lt hk), self_mem_nhdsWithin]
      with σ hσ (hσt : t < σ)
    rw [edist_dist, add_sub_cancel, ← ENNReal.ofReal_div_of_pos (sub_pos.2 hσt),
      ← ENNReal.ofReal_toReal hktop, ENNReal.ofReal_lt_ofReal_iff'] at hσ
    exact ((div_lt_iff₀ (sub_pos.2 hσt)).1 hσ.1).le
  set ε := c.toReal - k.toReal
  have hε : 0 < ε := sub_pos.2 ((ENNReal.toReal_lt_toReal hktop hctop).2 hkc)
  refine descendingSlope_le_of_eventually_le ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (u t)
    (div_pos hε (by positivity : (0 : ℝ) < |lam| + 1)))] with y hy
  rw [Metric.mem_ball, dist_comm, lt_div_iff₀ (by positivity)] at hy
  refine (EReal.toENNReal_le_toENNReal (sub_le_of_eventually_dist_le h ht hK y)).trans ?_
  rw [EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_toReal hctop,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : 0 ≤ dist (u t) y := dist_nonneg
  have h_lam_d : |lam| * dist (u t) y ≤ ε := by nlinarith
  calc k.toReal * dist (u t) y - lam * (dist (u t) y ^ 2 / 2)
      ≤ k.toReal * dist (u t) y + |lam| * dist (u t) y * dist (u t) y := by
        nlinarith [neg_le_abs lam, sq_nonneg (dist (u t) y), abs_nonneg lam]
    _ ≤ k.toReal * dist (u t) y + ε * dist (u t) y := by gcongr
    _ = c.toReal * dist (u t) y := by dsimp [ε]; ring

/-- **Right speed equals descending slope** at every positive time along an `EVI_λ` solution of a
lower semicontinuous energy. -/
theorem IsEVISolution.descendingSlope_eq_limsup_edist_div (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) {t : ℝ} (ht : 0 < t) :
    descendingSlope φ (u t) =
      limsup (fun s : ℝ ↦ edist (u (t + s)) (u t) / ENNReal.ofReal s) (𝓝[>] 0) :=
  le_antisymm (h.descendingSlope_le_limsup_edist_div ht) <| by
    simpa [add_comm] using (h.comp_add_const ht.le).limsup_edist_div_le_descendingSlope hφ
      (by simpa using h.apply_ne_top ht)

/-- **Global slope inequality at `t = 0`** (Muratori–Savaré): for an `EVI_λ` solution `u` of a
lower semicontinuous energy starting at `u 0` with `φ (u 0) ≠ ⊤` and `descendingSlope φ (u 0) ≠ ⊤`,
every `y` with `φ y ≠ ⊤` satisfies
`(φ (u 0)).toReal - (φ y).toReal ≤ (descendingSlope φ (u 0)).toReal * d(u 0, y) -`
`(λ / 2) d(u 0, y)²`. -/
theorem IsEVISolution.sub_le_descendingSlope_mul_dist (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) (h₀ : φ (u 0) ≠ ⊤) (hK : descendingSlope φ (u 0) ≠ ⊤)
    {y : X} (hy : φ y ≠ ⊤) :
    (φ (u 0)).toReal - (φ y).toReal ≤
      (descendingSlope φ (u 0)).toReal * dist (u 0) y - lam / 2 * dist (u 0) y ^ 2 := by
  set x := u 0; set S := (descendingSlope φ x).toReal; set D := dist x y
  have hx_coe := coe_toReal_of_isEVISolution h hφ h₀
  have hy_coe := coe_toReal_of_isEVISolution h hφ hy
  have hD0 : 0 ≤ D := dist_nonneg
  have key : ∀ ε > 0, (φ x).toReal - (φ y).toReal ≤ (S + ε) * D - lam / 2 * D ^ 2 := by
    intro ε hε
    let rhs : ℝ → ℝ := fun t ↦
      (Real.exp (lam * t) * t / ∫ r in 0..t, Real.exp (lam * r)) * ((S + ε) * D) +
        ((1 - Real.exp (lam * t)) / (2 * ∫ r in 0..t, Real.exp (lam * r))) * D ^ 2
    have hev_dist : ∀ᶠ t in 𝓝[>] 0, dist (u t) x ≤ (S + ε) * t := by
      have hK_lt : descendingSlope φ x < ENNReal.ofReal (S + ε) := by
        rw [← ENNReal.ofReal_toReal hK, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
      filter_upwards [eventually_lt_of_limsup_lt
        ((h.limsup_edist_div_le_descendingSlope hφ h₀).trans_lt hK_lt), self_mem_nhdsWithin]
        with t ht_lt (ht : 0 < t)
      rw [edist_dist, ← ENNReal.ofReal_div_of_pos ht,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at ht_lt
      exact ((div_lt_iff₀ ht).1 ht_lt).le
    have h_apply : ∀ᶠ t in 𝓝[>] 0, (φ (u t)).toReal - (φ y).toReal ≤ rhs t := by
      filter_upwards [hev_dist, self_mem_nhdsWithin] with t ht_dist (ht : 0 < t)
      have hE := integral_exp_mul_pos lam ht
      have hreg := h.apply_le hφ ht (y := y)
      rw [← EReal.coe_toReal (h.apply_ne_top ht) (h.apply_ne_bot ht), ← hy_coe, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hreg
      have hnum : D ^ 2 - Real.exp (lam * t) * dist (u t) y ^ 2 ≤
          2 * Real.exp (lam * t) * (t * ((S + ε) * D)) + (1 - Real.exp (lam * t)) * D ^ 2 := by
        have := mul_le_mul_of_nonneg_left ((sq_sub_dist_sq_le x (u t) y).trans
          (mul_le_mul_of_nonneg_left ht_dist (by positivity))) (Real.exp_pos (lam * t)).le
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity :
        0 ≤ 2 * ∫ r in 0..t, Real.exp (lam * r))
      rw [show (2 * Real.exp (lam * t) * (t * ((S + ε) * D)) + (1 - Real.exp (lam * t)) * D ^ 2) /
          (2 * ∫ r in 0..t, Real.exp (lam * r)) = rhs t by dsimp [rhs]; field_simp] at hdiv
      linarith
    have h_rhs_lim : Tendsto rhs (𝓝[>] 0) (𝓝 ((S + ε) * D - lam / 2 * D ^ 2)) := by
      simpa [rhs, sub_eq_add_neg, neg_mul] using ((tendsto_exp_mul_div_integral lam).mul_const
        ((S + ε) * D)).add ((tendsto_one_sub_exp_div_two_integral lam).mul_const (D ^ 2))
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hlsc : ∀ᶠ t in 𝓝[>] 0, (((φ x).toReal - δ : ℝ) : EReal) < φ (u t) :=
      ((h.continuousOn 0 self_mem_Ici).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually (hφ x (((φ x).toReal - δ : ℝ) : EReal)
          (lt_of_lt_of_eq (EReal.coe_lt_coe_iff.2 (by linarith)) hx_coe))
    have h_lhs : ∀ᶠ t in 𝓝[>] 0, (φ x).toReal - δ - (φ y).toReal ≤ rhs t := by
      filter_upwards [hlsc, h_apply, self_mem_nhdsWithin] with t ht1 ht2 (ht0 : 0 < t)
      rw [← EReal.coe_toReal (h.apply_ne_top ht0) (h.apply_ne_bot ht0),
        EReal.coe_lt_coe_iff] at ht1; linarith
    linarith [ge_of_tendsto h_rhs_lim h_lhs]
  have h_eps : Tendsto (fun ε : ℝ ↦ (S + ε) * D - lam / 2 * D ^ 2) (𝓝[>] 0)
      (𝓝 (S * D - lam / 2 * D ^ 2)) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      (S + ε) * D - lam / 2 * D ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h_eps (eventually_nhdsWithin_of_forall key)

/-- **Global representation of the descending slope** on `TauCeti.eviDomain`: at every
`x ∈ eviDomain lam φ` with `φ x ≠ ⊤`,
`descendingSlope φ x = ⨆ y, (φ x - φ y + (λ / 2) d(x, y)²)⁺ / d(x, y)`. -/
theorem descendingSlope_eq_iSup_of_mem_eviDomain {lam : ℝ} {φ : X → EReal} {x : X}
    (hφ : LowerSemicontinuous φ) (hx : x ∈ eviDomain lam φ) (hxtop : φ x ≠ ⊤) :
    descendingSlope φ x = ⨆ y : X,
      (φ x - φ y + ((lam / 2 * dist x y ^ 2 : ℝ) : EReal)).toENNReal / edist x y := by
  refine le_antisymm (descendingSlope_le_iSup lam φ x) ?_
  rcases eq_or_ne (descendingSlope φ x) ⊤ with htop | hK; · rw [htop]; exact le_top
  obtain ⟨u, hu, rfl⟩ := mem_eviDomain.1 hx
  refine iSup_le fun y ↦ ?_
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · induction hφ0 : φ (u 0) using EReal.rec with
    | bot => exact absurd hφ0 (ne_bot_of_isEVISolution hu hφ (u 0))
    | top => exact absurd hφ0 hxtop
    | coe q => simp [hy]
  have hx_coe := coe_toReal_of_isEVISolution hu hφ hxtop
  by_cases hyx : y = u 0; · rw [hyx, ← hx_coe]; simp
  have hsub := hu.sub_le_descendingSlope_mul_dist hφ hxtop hK hy
  rw [← hx_coe, ← coe_toReal_of_isEVISolution hu hφ hy, ← EReal.coe_sub, ← EReal.coe_add,
    EReal.real_coe_toENNReal, edist_dist, ENNReal.div_le_iff_le_mul (Or.inl (by
      simpa using Ne.symm hyx)) (Or.inl ENNReal.ofReal_ne_top)]
  rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Global representation of the descending slope** when `eviDomain lam φ = univ`, including at
points with `φ x = ⊤`. -/
theorem descendingSlope_eq_iSup_of_eviDomain_eq_univ {lam : ℝ} {φ : X → EReal}
    (hφ : LowerSemicontinuous φ) (hdom : eviDomain lam φ = univ) (x : X) :
    descendingSlope φ x = ⨆ y : X,
      (φ x - φ y + ((lam / 2 * dist x y ^ 2 : ℝ) : EReal)).toENNReal / edist x y := by
  by_cases hxtop : φ x = ⊤
  · have hdense : Dense {z : X | φ z ≠ ⊤} :=
      dense_iff_closure_eq.2 (univ_subset_iff.1 (hdom ▸ eviDomain_subset_closure))
    rw [descendingSlope_eq_top_of_eq_top_of_dense hdense hxtop, eq_comm, eq_top_iff]
    obtain ⟨y, hy⟩ := hdense.nonempty_iff.2 ⟨x⟩
    have hd0 : edist x y ≠ 0 := (edist_pos.2 fun (hyx : x = y) ↦ hy (hyx ▸ hxtop)).ne'
    refine le_iSup_of_le y ?_
    rw [hxtop, EReal.top_sub hy, EReal.top_add_coe, EReal.toENNReal_top,
      ENNReal.top_div, ite_eq_right (edist_ne_top x y)]
  · exact descendingSlope_eq_iSup_of_mem_eviDomain hφ (hdom ▸ mem_univ x) hxtop

/-- **Lower semicontinuity of the descending slope** when `eviDomain lam φ = univ` and `φ` is
lower semicontinuous. -/
theorem lowerSemicontinuous_descendingSlope_of_eviDomain_eq_univ {lam : ℝ} {φ : X → EReal}
    (hφ : LowerSemicontinuous φ) (hdom : eviDomain lam φ = univ) :
    LowerSemicontinuous (descendingSlope φ) := by
  rw [show descendingSlope φ = fun x ↦ ⨆ y : X,
      (φ x - φ y + ((lam / 2 * dist x y ^ 2 : ℝ) : EReal)).toENNReal / edist x y from
    funext (descendingSlope_eq_iSup_of_eviDomain_eq_univ hφ hdom)]
  refine lowerSemicontinuous_iSup fun y ↦ ?_
  by_cases hy : φ y = ⊤
  · rw [show (fun x ↦ (φ x - φ y + ((lam / 2 * dist x y ^ 2 : ℝ) : EReal)).toENNReal /
        edist x y) = fun _ ↦ 0 from
      funext fun x ↦ by induction hφx : φ x using EReal.rec <;> simp [hy] ]
    exact lowerSemicontinuous_const
  have hy_coe : ((φ y).toReal : EReal) = φ y := by
    obtain ⟨u, hu, -⟩ := mem_eviDomain.1 (hdom ▸ mem_univ y)
    exact coe_toReal_of_isEVISolution hu hφ hy
  intro x c hc
  by_cases hxy : x = y
  · exfalso; dsimp only at hc; rw [hxy, ← hy_coe] at hc; simp at hc
  set r : X → ℝ := fun z ↦ lam / 2 * dist z y ^ 2 - (φ y).toReal
  set N : X → ℝ≥0∞ := fun z ↦ (φ z + (r z : EReal)).toENNReal
  have hN_eq : ∀ z, N z / edist z y =
      (φ z - φ y + ((lam / 2 * dist z y ^ 2 : ℝ) : EReal)).toENNReal / edist z y := fun z ↦ by
    congr 2; rw [← hy_coe, sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add,
      add_comm (-(φ y).toReal), ← sub_eq_add_neg]
  simp_rw [← hN_eq] at hc ⊢
  have hdx0 : edist x y ≠ 0 := (edist_pos.2 hxy).ne'
  have hdxtop : edist x y ≠ ⊤ := edist_ne_top x y
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  have hN_lt : d * edist x y < N x := by
    rwa [← ENNReal.lt_div_iff_mul_lt (Or.inl hdx0) (Or.inl hdxtop)]
  have hN_lsc : ∀ᶠ z in 𝓝 x, d * edist x y < N z := by
    set t := (d * edist x y).toReal
    have ht_eq : ENNReal.ofReal t = d * edist x y :=
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (hd.trans_le le_top).ne hdxtop)
    have hlt_φ : ((t - r x : ℝ) : EReal) < φ x := by
      induction hφx : φ x using EReal.rec with
      | bot => simp [N, hφx] at hN_lt
      | top => exact EReal.coe_lt_top _
      | coe q =>
        rw [EReal.coe_lt_coe_iff]; by_contra! hle
        exact hN_lt.not_ge (by
          rw [← ht_eq, ← EReal.real_coe_toENNReal (x := t)]
          exact EReal.toENNReal_le_toENNReal (by
            rw [hφx, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith))
    obtain ⟨u, htu, huφ⟩ := EReal.lt_iff_exists_real_btwn.1 hlt_φ
    filter_upwards [hφ x u huφ, ((by fun_prop : Continuous r).tendsto x).eventually
      (lt_mem_nhds (a := t - u) (by have := EReal.coe_lt_coe_iff.1 htu; linarith))] with z hz1 hz2
    rw [← ht_eq, ← EReal.real_coe_toENNReal (x := t)]
    exact EReal.toENNReal_lt_toENNReal (EReal.coe_nonneg.2 ENNReal.toReal_nonneg) (by
      rw [show (t : EReal) = (u : EReal) + ((t - u : ℝ) : EReal) by rw [← EReal.coe_add]; ring_nf]
      exact EReal.add_lt_add hz1 (EReal.coe_lt_coe_iff.2 hz2))
  have hed_ev : ∀ᶠ z in 𝓝 x, edist z y < (d / c) * edist x y := by
    refine (continuous_edist.comp (continuous_id.prodMk continuous_const)).tendsto x |>.eventually
      (gt_mem_nhds (by simpa using ENNReal.mul_lt_mul_left hdx0 hdxtop (show 1 < d / c by
        rcases eq_or_ne c 0 with rfl | hc0
        · rw [ENNReal.div_zero (bot_le.trans_lt hcd).ne']; exact ENNReal.one_lt_top
        · rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl (ne_top_of_lt hc)), one_mul])))
  filter_upwards [hN_lsc, hed_ev, eventually_ne_nhds hxy] with z hzN hzed hzy
  change c < N z / edist z y
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (edist_pos.2 hzy).ne') (Or.inl (edist_ne_top z y))]
  calc c * edist z y ≤ c * ((d / c) * edist x y) := by gcongr
    _ ≤ d * edist x y := by
        rcases eq_or_ne c 0 with rfl | hc0; · simp
        · rw [← mul_assoc, mul_comm c (d / c), ENNReal.div_mul_cancel hc0 (ne_top_of_lt hc)]
    _ < N z := hzN

end GlobalSlope

/-! ### Slope monotonicity & instantaneous regularization (Muratori–Savaré) -/

section SlopeRegularization

variable {X : Type*} [MetricSpace X] {lam : ℝ} {φ : X → EReal} {u : ℝ → X}

/-- **Exponentially weighted slope monotonicity** (Muratori–Savaré): along any `EVI_λ` solution
`u` of a lower semicontinuous energy, `t ↦ e^{λt} |∂φ|(u t)` is nonincreasing on `(0, ∞)`. -/
theorem IsEVISolution.antitoneOn_exp_mul_descendingSlope (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) :
    AntitoneOn (fun t ↦ ENNReal.ofReal (Real.exp (lam * t)) * descendingSlope φ (u t))
      (Ioi 0) := by
  intro s (hs : 0 < s) t (ht : 0 < t) hst; dsimp only
  rw [h.descendingSlope_eq_limsup_edist_div hφ hs, h.descendingSlope_eq_limsup_edist_div hφ ht,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hc := (h.comp_add_const hs.le).dist_le (h.comp_add_const (add_nonneg hs.le hr.le)) hφ
    (sub_nonneg.2 hst)
  rw [sub_add_cancel, zero_add, zero_add, show t - s + (s + r) = t + r by ring] at hc
  have hmul : Real.exp (lam * t) * dist (u (t + r)) (u t) ≤
      Real.exp (lam * s) * dist (u (s + r)) (u s) := by
    rw [dist_comm (u (t + r)), dist_comm (u (s + r))]
    refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [edist_dist, edist_dist, mul_div_assoc', mul_div_assoc',
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr

/-- Real-valued exponentially weighted slope monotonicity along an `EVI_λ` solution for
`0 < s ≤ t`. -/
theorem IsEVISolution.exp_mul_toReal_descendingSlope_le (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Real.exp (lam * t) * (descendingSlope φ (u t)).toReal ≤
      Real.exp (lam * s) * (descendingSlope φ (u s)).toReal := by
  have htop_s : ENNReal.ofReal (Real.exp (lam * s)) * descendingSlope φ (u s) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.descendingSlope_ne_top hφ hs)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono htop_s (h.antitoneOn_exp_mul_descendingSlope hφ hs (hs.trans_le hst) hst)

/-- Exact double-exponential integral identity for all `lam η t : ℝ`:
`∫_η^t e^{λs} (∫_s^t e^{2λ(t-r)} dr) ds = (1/2) e^{λη} (∫_0^{t-η} e^{λr} dr)²`. -/
theorem integral_exp_mul_integral_exp_two_mul_sub (lam η t : ℝ) :
    ∫ s in η..t, Real.exp (lam * s) * (∫ r in s..t, Real.exp (2 * lam * (t - r))) =
      Real.exp (lam * η) * (∫ r in 0..(t - η), Real.exp (lam * r)) ^ 2 / 2 := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp only [zero_mul, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]
    have hd : ∀ s ∈ uIcc η t, HasDerivAt (fun s ↦ -(t - s) ^ 2 / 2) (t - s) s := fun s _ ↦
      ((((hasDerivAt_id s).const_sub t).pow 2).neg.div_const 2).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s ↦ t - s).intervalIntegrable _ _)]; ring
  · have h_in : ∀ s : ℝ, ∫ r in s..t, Real.exp (2 * lam * (t - r)) =
        (Real.exp (2 * lam * (t - s)) - 1) / (2 * lam) := fun s ↦ by
      rw [intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (2 * lam * r)) t, sub_self,
        integral_exp_mul_eq (mul_ne_zero two_ne_zero hlam), mul_zero, Real.exp_zero]
    have hd : ∀ s ∈ uIcc η t, HasDerivAt
        (fun s ↦ (-Real.exp (2 * lam * t - lam * s) - Real.exp (lam * s)) / (2 * lam ^ 2))
        (Real.exp (lam * s) * ((Real.exp (2 * lam * (t - s)) - 1) / (2 * lam))) s := fun s _ ↦ by
      refine (((((hasDerivAt_id s).const_mul lam).const_sub (2 * lam * t)).exp.neg.sub
        ((hasDerivAt_id s).const_mul lam).exp).div_const (2 * lam ^ 2)).congr_deriv ?_
      have hx : Real.exp (lam * s) * Real.exp (2 * lam * (t - s)) =
          Real.exp (2 * lam * t - lam * s) := by rw [← Real.exp_add]; congr 1; ring
      simp only [id_eq, mul_one, ← hx]; field_simp
    simp_rw [h_in]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun s ↦
      Real.exp (lam * s) * ((Real.exp (2 * lam * (t - s)) - 1) / (2 * lam))).intervalIntegrable
      _ _), integral_exp_mul_eq hlam, show 2 * lam * t - lam * t = lam * t by ring, mul_zero,
      Real.exp_zero]
    have h1 : Real.exp (lam * η) * Real.exp (lam * (t - η)) = Real.exp (lam * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (lam * η) * Real.exp (lam * (t - η)) ^ 2 =
        Real.exp (2 * lam * t - lam * η) := by
      rw [sq, ← mul_assoc, h1, ← Real.exp_add]; congr 1; ring
    rw [← h1, ← h2]; field_simp; ring

private lemma descendingSlope_sq_mul_integral_le_sub (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (descendingSlope φ (u t)).toReal ^ 2 * (∫ r in s..t, Real.exp (2 * lam * (t - r))) ≤
      (φ (u s)).toReal - (φ (u t)).toReal := by
  set S := (descendingSlope φ (u t)).toReal
  obtain ⟨h_lin, h_fin_ca, h_lsc_diss⟩ := lintegral_descendingSlope_sq_eq h hφ hs hst
  have h_int : IntervalIntegrable (fun r ↦ S ^ 2 * Real.exp (2 * lam * (t - r))) volume s t :=
    (by fun_prop : Continuous fun r ↦ S ^ 2 * Real.exp (2 * lam * (t - r))).intervalIntegrable _ _
  rw [← h_lsc_diss, ← h_lin, ← intervalIntegral.integral_const_mul,
    ← ENNReal.ofReal_le_iff_le_toReal (h_lin ▸ h_fin_ca), intervalIntegral.integral_of_le hst,
    ofReal_integral_eq_lintegral_ofReal h_int.1
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun _ _ ↦ by positivity)),
    ← uIoc_of_le hst]
  refine setLIntegral_mono_ae' measurableSet_uIoc (ae_of_all _ fun r hr ↦ ?_)
  rw [uIoc_of_le hst] at hr; have hr0 : 0 < r := hs.trans hr.1
  have hSr : S * Real.exp (lam * (t - r)) ≤ (descendingSlope φ (u r)).toReal := by
    have hmono := h.exp_mul_toReal_descendingSlope_le hφ hr0 hr.2
    have h1 : S * Real.exp (lam * (t - r)) * Real.exp (lam * r) = Real.exp (lam * t) * S := by
      rw [mul_assoc, ← Real.exp_add, mul_comm S]; congr 2; ring
    exact le_of_mul_le_mul_right (by linarith) (Real.exp_pos (lam * r))
  rw [← ENNReal.ofReal_toReal (h.descendingSlope_ne_top hφ hr0)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
    (by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]; norm_cast)
  calc S ^ 2 * Real.exp (2 * lam * (t - r))
      = (S * Real.exp (lam * (t - r))) ^ 2 := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
    _ ≤ (descendingSlope φ (u r)).toReal ^ 2 := pow_le_pow_left₀ (by positivity) hSr 2

/-- **Instantaneous slope regularization** (Muratori–Savaré): for an `EVI_λ` solution `u` of a
lower semicontinuous energy, any `y ∈ eviDomain lam φ` with finite energy and slope, and any
`t > 0` with `2 e^{λt} - 1 > 0`,
`|∂φ|²(u t) ≤ (2 e^{λt} - 1)⁻¹ |∂φ|²(y) + (∫₀ᵗ e^{λr} dr)⁻² d(u 0, y)²`. -/
theorem IsEVISolution.descendingSlope_sq_le (h : IsEVISolution lam φ u)
    (hφ : LowerSemicontinuous φ) {y : X} (hy : y ∈ eviDomain lam φ) (hytop : φ y ≠ ⊤)
    (hyS : descendingSlope φ y ≠ ⊤) {t : ℝ} (ht : 0 < t)
    (h2 : 0 < 2 * Real.exp (lam * t) - 1) :
    (descendingSlope φ (u t)).toReal ^ 2 ≤
      (2 * Real.exp (lam * t) - 1)⁻¹ * (descendingSlope φ y).toReal ^ 2 +
        (∫ r in 0..t, Real.exp (lam * r))⁻¹ ^ 2 * dist (u 0) y ^ 2 := by
  obtain ⟨v, hv, rfl⟩ := mem_eviDomain.1 hy
  set S := (descendingSlope φ (u t)).toReal; set Sy := (descendingSlope φ (v 0)).toReal
  set D := dist (u t) (v 0)
  have hy_sub := hv.sub_le_descendingSlope_mul_dist hφ hytop hyS (y := u t) (h.apply_ne_top ht)
  rw [dist_comm (v 0) (u t)] at hy_sub
  have h_eta : ∀ᶠ η in 𝓝[>] 0,
      S ^ 2 ≤ Real.exp (lam * η) / (2 * Real.exp (lam * t) - Real.exp (lam * η)) * Sy ^ 2 +
        (∫ r in 0..(t - η), Real.exp (lam * r))⁻¹ ^ 2 * dist (u η) (v 0) ^ 2 := by
    have h_pos_A : ∀ᶠ η in 𝓝[>] 0, 0 < 2 * Real.exp (lam * t) - Real.exp (lam * η) :=
      (((by fun_prop : Continuous fun η : ℝ ↦
        2 * Real.exp (lam * t) - Real.exp (lam * η)).tendsto 0).mono_left
        nhdsWithin_le_nhds).eventually (lt_mem_nhds (by rw [mul_zero, Real.exp_zero]; exact h2))
    filter_upwards [h_pos_A, Ioo_mem_nhdsGT ht] with η hA ⟨hη0, hηt⟩
    set J := ∫ r in 0..(t - η), Real.exp (lam * r)
    have hJ : 0 < J := integral_exp_mul_pos lam (sub_pos.2 hηt)
    set I1 := ∫ s in η..t, Real.exp (lam * s)
    set I2 := ∫ s in η..t, Real.exp (lam * s) * (∫ r in s..t, Real.exp (2 * lam * (t - r)))
    have hI1_eq : I1 = Real.exp (lam * η) * J := by
      have hs := intervalIntegral.integral_comp_add_right (fun r ↦ Real.exp (lam * r)) η
        (a := 0) (b := t - η)
      simp only [zero_add, sub_add_cancel] at hs
      dsimp [I1, J]; rw [← intervalIntegral.integral_const_mul, ← hs]
      exact intervalIntegral.integral_congr fun r _ ↦ by rw [← Real.exp_add]; congr 1; ring
    have hI2_eq : I2 = Real.exp (lam * η) * J ^ 2 / 2 :=
      integral_exp_mul_integral_exp_two_mul_sub lam η t
    have h_int_b : IntervalIntegrable
        (fun s ↦ Real.exp (lam * s) * ((φ (u s)).toReal - (φ (u t)).toReal)) volume η t :=
      (((antitoneOn_toReal h hφ).mono fun r hr ↦ hη0.trans_le
        (uIcc_of_le hηt.le ▸ hr).1).intervalIntegrable.sub
          intervalIntegrable_const).continuousOn_mul (by fun_prop)
    have h_sub_eq : (∫ s in η..t, Real.exp (lam * s) * ((φ (v 0)).toReal - (φ (u s)).toReal)) =
        I1 * ((φ (v 0)).toReal - (φ (u t)).toReal) -
          ∫ s in η..t, Real.exp (lam * s) * ((φ (u s)).toReal - (φ (u t)).toReal) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
        (intervalIntegrable_const.continuousOn_mul (by fun_prop)) h_int_b]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have h_mono_b : I2 * S ^ 2 ≤
        ∫ s in η..t, Real.exp (lam * s) * ((φ (u s)).toReal - (φ (u t)).toReal) := by
      rw [show I2 * S ^ 2 = ∫ s in η..t,
          Real.exp (lam * s) * (S ^ 2 * ∫ r in s..t, Real.exp (2 * lam * (t - r))) by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
      refine intervalIntegral.integral_mono_on hηt.le (((by fun_prop :
        Continuous fun s ↦ Real.exp (lam * s)).mul (continuous_const.mul ((continuous_neg.comp
          (intervalIntegral.continuous_primitive (μ := volume) (fun _ _ ↦ (by fun_prop :
            Continuous fun r ↦ Real.exp (2 * lam * (t - r))).intervalIntegrable _ _) t)).congr
            fun s ↦ (intervalIntegral.integral_symm t s).symm))).intervalIntegrable _ _)
        h_int_b fun s hs ↦ mul_le_mul_of_nonneg_left (descendingSlope_sq_mul_integral_le_sub h hφ
          (hη0.trans_le hs.1) hs.2) (Real.exp_pos _).le
    have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hηt.le fun _ _ ↦ (Real.exp_pos _).le
    set A := 2 * Real.exp (lam * t) - Real.exp (lam * η)
    have h_lamI1 : Real.exp (lam * t) + lam * I1 = A := by
      rcases eq_or_ne lam 0 with rfl | hlam; · dsimp [A]; norm_num
      · dsimp [I1, A]; rw [integral_exp_mul_eq hlam]; field_simp; ring
    have h_sq : 0 ≤ A * D ^ 2 / 2 - I1 * (Sy * D) + I1 ^ 2 * Sy ^ 2 / (2 * A) := by
      have h0 : 0 ≤ (A * D - I1 * Sy) ^ 2 / (2 * A) := by positivity
      linarith [show (A * D - I1 * Sy) ^ 2 / (2 * A) =
        A * D ^ 2 / 2 - I1 * (Sy * D) + I1 ^ 2 * Sy ^ 2 / (2 * A) by field_simp; ring]
    have hcomb := (h.exp_mul_dist_sq_sub_le_integral hφ hytop hη0 hηt.le).trans (by
      linarith [mul_le_mul_of_nonneg_left hy_sub hI1_nn] :
      ∫ s in η..t, Real.exp (lam * s) * ((φ (v 0)).toReal - (φ (u s)).toReal) ≤
        I1 * (Sy * D - lam / 2 * D ^ 2) - I2 * S ^ 2)
    have hI2_pos : 0 < I2 := by rw [hI2_eq]; positivity
    have h_div := div_le_div_of_nonneg_right (by linarith [congrArg (· * (D ^ 2 / 2)) h_lamI1] :
      I2 * S ^ 2 ≤ I1 ^ 2 * Sy ^ 2 / (2 * A) + Real.exp (lam * η) * dist (u η) (v 0) ^ 2 / 2)
      hI2_pos.le
    rw [mul_div_cancel_left₀ _ hI2_pos.ne', hI1_eq, hI2_eq, add_div] at h_div
    have hJ_ne : J ≠ 0 := hJ.ne'; have he_ne : Real.exp (lam * η) ≠ 0 := (Real.exp_pos _).ne'
    rwa [show (Real.exp (lam * η) * J) ^ 2 * Sy ^ 2 / (2 * A) / (Real.exp (lam * η) * J ^ 2 / 2) =
        Real.exp (lam * η) / A * Sy ^ 2 by field_simp,
      show Real.exp (lam * η) * dist (u η) (v 0) ^ 2 / 2 / (Real.exp (lam * η) * J ^ 2 / 2) =
        J⁻¹ ^ 2 * dist (u η) (v 0) ^ 2 by field_simp] at h_div
  have hc1 := tendsto_exp_nhdsGT_zero lam
  have h1 : Tendsto (fun η : ℝ ↦
      Real.exp (lam * η) / (2 * Real.exp (lam * t) - Real.exp (lam * η)) * Sy ^ 2)
      (𝓝[>] 0) (𝓝 ((2 * Real.exp (lam * t) - 1)⁻¹ * Sy ^ 2)) := by
    simpa [one_div] using (hc1.div (by simpa using (tendsto_const_nhds.sub hc1)) h2.ne').mul_const _
  have hJ0 : Tendsto (fun η : ℝ ↦ ∫ r in 0..(t - η), Real.exp (lam * r)) (𝓝[>] 0)
      (𝓝 (∫ r in 0..t, Real.exp (lam * r))) := by
    simpa [Function.comp_def] using (((intervalIntegral.continuous_primitive (μ := volume)
      (fun _ _ ↦ (by fun_prop : Continuous fun r ↦ Real.exp (lam * r)).intervalIntegrable
        _ _) 0).comp (continuous_sub_left t)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto (h1.add (((hJ0.inv₀ (integral_exp_mul_pos lam ht).ne').pow 2).mul
    ((((h.continuousOn 0 self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)).dist (tendsto_const_nhds (x := v 0))).pow 2)))
    h_eta

end SlopeRegularization

/-! ### Non-vacuity witnesses on `ℝ` -/

section Witnesses

/-- Active witness on `ℝ` for the dense-domain `⊤`-slope lemma (`descendingSlope φ 0 = ⊤`). -/
theorem descendingSlope_ite_zero_top :
    descendingSlope
      (fun x : ℝ ↦ if x = 0 then (⊤ : EReal) else ((x ^ 2 / 2 : ℝ) : EReal)) 0 = ⊤ := by
  refine descendingSlope_eq_top_of_eq_top_of_dense
    (fun x ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_) (by simp)
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨ε / 2, by simp [(half_pos hε).ne'],
      by simpa [Real.dist_eq, abs_of_pos (half_pos hε)] using half_lt_self hε⟩
  · exact ⟨x, by simp [hx], by simpa using hε⟩

/-- Active witness on `ℝ` for `EVIRegularity` theorems (`φ(x) = x² / 2`, `lam = 1`,
`u(t) = exp (-t)`). -/
theorem witness_eviRegularity_real :
    let φ : ℝ → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    let u : ℝ → ℝ := fun t ↦ Real.exp (-t) • (1 : ℝ)
    IsEVISolution 1 φ u ∧
      (∀ x : ℝ, descendingSlope φ x = ⨆ y : ℝ,
        (φ x - φ y + ((1 / 2 * dist x y ^ 2 : ℝ) : EReal)).toENNReal / edist x y) ∧
      LowerSemicontinuous (descendingSlope φ) ∧
      IntegrableOn (fun t ↦ (φ (u t)).toReal) (Icc 0 1) volume := by
  intro φ u
  have hφ : LowerSemicontinuous φ :=
    continuous_coe_real_ereal.comp (by fun_prop) |>.lowerSemicontinuous
  have hu : IsEVISolution 1 φ u := isEVISolution_exp_neg_smul (1 : ℝ)
  have hdom : eviDomain 1 φ = univ := eviDomain_half_norm_sq
  exact ⟨hu, descendingSlope_eq_iSup_of_eviDomain_eq_univ hφ hdom,
    lowerSemicontinuous_descendingSlope_of_eviDomain_eq_univ hφ hdom,
    hu.integrableOn_toReal_Icc hφ ⟨0, EReal.coe_ne_top _⟩
      (fun _ _ ↦ ⟨0, fun z _ ↦ EReal.coe_nonneg.2 (by positivity)⟩) one_pos⟩

end Witnesses

end TauCeti

end
