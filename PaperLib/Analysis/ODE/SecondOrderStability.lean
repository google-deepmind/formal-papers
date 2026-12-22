/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SecondOrderFundamental

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Positivity and Uniform Exponential Stability for Damped Second-Order ODEs

Positivity propagation, integral bounds against the stiffness coefficient, uniform exponential
decay of the two-parameter fundamental function `X(t, s)`, and uniform exponential stability of
homogeneous Cauchy solutions and their derivatives for `x''(t) + a(t) x'(t) + b(t) x(t) = 0`
under `α ≤ a(t) ≤ A`, `β ≤ b(t) ≤ B`, `4 * B ≤ α ^ 2` (`[BDK]`, p. 551), together with
constant-coefficient and sharpness witnesses.

## Main declarations

* `ODE.secondOrderFundamentalFun_pos`, `ODE.secondOrderFundamentalFun_nonneg`,
  `ODE.secondOrderCauchySol_pos_of_initial_nonneg`, `ODE.secondOrderCauchySol_pos_of_initial_pos`,
  `ODE.secondOrderCauchySol_nonneg_of_initial_nonneg`,
  `ODE.integral_secondOrderFundamentalFun_mul_le_one`: positivity, cone invariance, and stiffness
  integral bound `∫ s in t₀..t, X(t, s) * b(s) ≤ 1`.
* `ODE.secondOrderFundamentalFun_exp_bound`,
  `ODE.integral_secondOrderFundamentalFun_le_exp_bound`, `ODE.secondOrderCauchySol_exp_stable`,
  `ODE.deriv_secondOrderCauchySol_exp_stable`: uniform exponential decay bounds for `X(t, s)` and
  homogeneous Cauchy solutions and derivatives with rate `μ = min (α / 4) (β / (2 * A))`.
* `ODE.secondOrderFundamentalFun_const_two_one`, `ODE.secondOrderFundamentalFun_const_three_two`,
  `ODE.secondOrderFundamentalFun_const_zero_one_neg_witness`: critically damped, overdamped, and
  oscillatory sharpness witnesses.

## References

* Leonid Berezansky, Elena Braverman, *Exponential stability for a system of second and first
  order delay differential equations*, arXiv:2206.05792 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace ODE

/-! ### 1. Private Calculus and Exponential-Shift Helpers -/

section Helpers

private lemma eq_exp_neg_mul {a x b : ℝ} (h : Real.exp a * x = b) : x = Real.exp (-a) * b := by
  rw [← h, ← mul_assoc, ← Real.exp_add]; simp

private lemma neZero_volume_restrict_Ici (t₀ : ℝ) : NeZero (volume.restrict (Ici t₀)) :=
  ⟨fun h ↦ by have h1 := congrArg (· (Ici t₀)) h; simp [Real.volume_Ici] at h1⟩

private lemma loc_ii {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (c d : ℝ) :
    IntervalIntegrable f volume c d :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma hasDerivAt_exp_mul_sub (c s t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (c * (x - s))) (c * Real.exp (c * (t - s))) t :=
  (((hasDerivAt_id' t).sub_const s).const_mul c).exp.congr_deriv (by ring)

private lemma integral_shift_split {a : ℝ → ℝ} (ha : LocallyIntegrable a volume) (t₀ c r : ℝ) :
    ∫ ξ in t₀..r, a ξ = (∫ ξ in t₀..c, a ξ) + ∫ ξ in c..r, a ξ :=
  (intervalIntegral.integral_add_adjacent_intervals (loc_ii ha t₀ c) (loc_ii ha c r)).symm

private lemma ae_hasDerivAt_exp_integral {a : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (c d t₀ : ℝ) (hcd : c ≤ d) : ∀ᵐ s ∂volume.restrict (Icc c d),
      HasDerivAt (fun r ↦ Real.exp (∫ ξ in t₀..r, a ξ))
        (a s * Real.exp (∫ ξ in t₀..s, a ξ)) s := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(loc_ii ha c d).ae_hasDerivAt_integral] with s hs hmem
  exact (((hs (uIcc_of_le hcd ▸ hmem) c left_mem_uIcc).const_add
    (∫ ξ in t₀..c, a ξ)).congr_of_eventuallyEq
      (Eventually.of_forall (integral_shift_split ha t₀ c))).exp.congr_deriv (by ring)

private lemma ac_exp_integral {a : ℝ → ℝ} (ha : LocallyIntegrable a volume) (t₀ c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (∫ ξ in t₀..r, a ξ)) c d :=
  (((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
    ((loc_ii ha c d).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
    fun r _ ↦ (integral_shift_split ha t₀ c r).symm).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt

private lemma ac_of_contDiff_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (c d : ℝ) :
    AbsolutelyContinuousOnInterval f c d :=
  ((hf.contDiffOn : ContDiffOn ℝ 1 f (uIcc c d)).exists_lipschitzOnWith
    one_ne_zero (convex_uIcc c d) isCompact_uIcc).choose_spec.absolutelyContinuousOnInterval

private lemma integral_eq_sub_of_ac_Icc {f f' : ℝ → ℝ} {s r T : ℝ}
    (hsr : s ≤ r) (hrT : r ≤ T) (hsT : s ≤ T) (hf_ac : AbsolutelyContinuousOnInterval f s T)
    (hf' : ∀ᵐ ξ ∂volume.restrict (Icc s T), HasDerivAt f (f' ξ) ξ) :
    ∫ ξ in s..r, f' ξ = f r - f s := by
  refine (hf_ac.mono (by rw [uIcc_of_le hsr, uIcc_of_le hsT]; exact Icc_subset_Icc_right hrT)
    ).integral_eq_sub_of_ae_hasDerivAt ?_
  rw [uIoc_of_le hsr]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf'] with ξ hξ hmem
  exact hξ ((Icc_subset_Icc_right hrT) (Ioc_subset_Icc_self hmem))

private lemma locallyIntegrable_shifted_a {a : ℝ → ℝ} (ha : LocallyIntegrable a volume) (μ : ℝ) :
    LocallyIntegrable (fun t ↦ a t - 2 * μ) volume := ha.sub (locallyIntegrable_const (2 * μ))

private lemma locallyIntegrable_shifted_b {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (μ : ℝ) :
    LocallyIntegrable (fun t ↦ b t - a t * μ + μ ^ 2) volume :=
  (hb.sub (ha.mul_continuous (continuous_const : Continuous fun _ ↦ μ))).add
    (locallyIntegrable_const (μ ^ 2))

end Helpers

/-! ### 2. Positivity, Integral Bound, and Exponential Decay (`[BDK]`, p. 551) -/

section FundamentalStability

private lemma integral_exp_neg_mul_sub {c s t : ℝ} (hc : c ≠ 0) :
    ∫ r in s..t, Real.exp (-c * (r - s)) = (1 - Real.exp (-c * (t - s))) / c := by
  have hcont : Continuous (fun r ↦ Real.exp (-c * (r - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hF : ∀ r ∈ uIcc s t, HasDerivAt (fun x ↦ -(1 / c) * Real.exp (-c * (x - s)))
      (Real.exp (-c * (r - s))) r := fun r _ ↦
    ((hasDerivAt_exp_mul_sub (-c) s r).const_mul (-(1 / c))).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable s t),
    sub_self, mul_zero, Real.exp_zero]; field_simp [hc]; ring

private lemma one_sub_cauchySol_one_zero_eq_integral {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) {s t : ℝ} (hst : s ≤ t) :
    1 - secondOrderCauchySol a b 1 0 s t =
      ∫ r in s..t, secondOrderFundamentalFun a b t r * b r := by
  let v := secondOrderCauchySol a b 1 0 s
  have hv_sol := isSecondOrderDampedMildSol_secondOrderCauchySol ha hb 1 0 s
  have hdy0 : deriv ((fun _ ↦ (1 : ℝ)) - v) s = 0 := by
    rw [((hasDerivAt_const s (1 : ℝ)).sub (hv_sol.hasDerivAt s)).deriv,
      deriv_secondOrderCauchySol_self ha hb, sub_self]
  exact eq_intervalIntegral_secondOrderFundamentalFun_of_isSecondOrderDampedMildSol ha hb
    (by simpa only [sub_zero] using (isSecondOrderDampedMildSol_one a b).sub hv_sol)
    (by simp [v, secondOrderCauchySol_self ha hb]) hdy0 hst

private lemma exp_integral_mul_sub_eq_integral {g φ d : ℝ → ℝ} {s r T : ℝ}
    (hg : LocallyIntegrable g volume) (hsr : s ≤ r) (hrT : r ≤ T) (hsT : s ≤ T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ s T)
    (hd : ∀ᵐ ξ ∂volume.restrict (Icc s T),
      HasDerivAt (fun x ↦ Real.exp (∫ η in s..x, g η) * φ x) (d ξ) ξ) :
    Real.exp (∫ η in s..r, g η) * φ r - φ s = ∫ ξ in s..r, d ξ := by
  have hftc := integral_eq_sub_of_ac_Icc hsr hrT hsT ((ac_exp_integral hg s s T).mul hφ_ac) hd
  dsimp only [Pi.mul_apply] at hftc
  rw [show Real.exp (∫ η in s..s, g η) = 1 by simp, one_mul] at hftc; exact hftc.symm

private lemma exp_integral_mul_deriv_le_of_nonneg {a b y : ℝ → ℝ} {s t : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (hy : IsSecondOrderDampedMildSol a b 0 y) (hst : s ≤ t) (hy_nn : ∀ r ∈ Icc s t, 0 ≤ y r)
    (hb_nn : ∀ᵐ r ∂volume.restrict (Icc s t), 0 ≤ b r) :
    ∀ r ∈ Icc s t, Real.exp (∫ ξ in s..r, a ξ) * deriv y r ≤ deriv y s := by
  let E : ℝ → ℝ := fun r ↦ Real.exp (∫ ξ in s..r, a ξ)
  have hP_d : ∀ᵐ r ∂volume.restrict (Icc s t),
      HasDerivAt (fun r ↦ E r * deriv y r) (E r * (-b r * y r)) r := by
    filter_upwards [ae_hasDerivAt_exp_integral ha s t s hst,
      ae_restrict_of_ae (μ := volume) hy.ae_hasDerivAt_deriv] with r hEr hdur
    exact (hEr.mul (by simpa only [Pi.zero_apply, add_zero] using hdur)).congr_deriv (by ring)
  intro r hr; have hsub : Icc s r ⊆ Icc s t := Icc_subset_Icc_right hr.2
  have hftc := exp_integral_mul_sub_eq_integral ha hr.1 hr.2 hst
    (hy.absolutelyContinuousOnInterval_deriv hst) hP_d
  have hint_ii : IntervalIntegrable (fun ξ ↦ E ξ * (-b ξ * y ξ)) volume s r := by
    rw [show (fun ξ ↦ E ξ * (-b ξ * y ξ)) = fun ξ ↦ (-b) ξ * (E ξ * y ξ) from
      funext fun ξ ↦ by dsimp only [Pi.neg_apply]; ring]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      ((hb.integrableOn_isCompact isCompact_Icc).neg.mul_continuousOn
        (((uIcc_of_le hst ▸ (ac_exp_integral ha s s t).continuousOn).mono hsub).mul
          hy.continuous.continuousOn) isCompact_Icc)
  have hint_np : ∫ ξ in s..r, (E ξ * (-b ξ * y ξ)) ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := s) (b := r)]
    refine intervalIntegral.integral_mono_ae_restrict hr.1 hint_ii intervalIntegrable_const ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hb_nn,
      ae_restrict_mem measurableSet_Icc] with ξ hbξ hξ
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbξ) (hy_nn ξ (hsub hξ)))
  linarith

private lemma dampedSol_cone_pos_on_Icc {a b y : ℝ → ℝ} {t₀ s T α B : ℝ}
    (ha : LocallyIntegrable a volume) (hα : 0 < α) (hB : 4 * B ≤ α ^ 2)
    (ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t)
    (hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B) (hs : t₀ ≤ s) (hT : s ≤ T)
    (hy : IsSecondOrderDampedMildSol a b 0 y) (hφ₀ : 0 < deriv y s + (α / 2) * y s)
    (hy_nn : ∀ r ∈ Icc s T, 0 ≤ y r) : ∀ r ∈ Icc s T, 0 < deriv y r + (α / 2) * y r := by
  let g : ℝ → ℝ := fun ξ ↦ a ξ - α / 2
  let E : ℝ → ℝ := fun r ↦ Real.exp (∫ ξ in s..r, g ξ)
  have hg_loc : LocallyIntegrable g volume := ha.sub (locallyIntegrable_const (α / 2))
  have hsub_Ici : Icc s T ⊆ Ici t₀ := fun _ hr ↦ hs.trans hr.1
  have hP_d : ∀ᵐ r ∂volume.restrict (Icc s T),
      HasDerivAt (fun r ↦ E r * (deriv y r + (α / 2) * y r))
        (E r * ((a r - α / 2) * (α / 2) - b r) * y r) r := by
    filter_upwards [ae_hasDerivAt_exp_integral hg_loc s T s hT,
      ae_restrict_of_ae (μ := volume) hy.ae_hasDerivAt_deriv] with r hEr hdyr
    have hdyr' : HasDerivAt (deriv y) (-a r * deriv y r - b r * y r) r := by
      simpa only [Pi.zero_apply, add_zero] using hdyr
    refine (hEr.mul (hdyr'.add ((hy.hasDerivAt r).const_mul (α / 2)))).congr_deriv ?_
    dsimp only [g, Pi.add_apply]; ring
  have hP_nn : ∀ᵐ r ∂volume.restrict (Icc s T),
      0 ≤ E r * ((a r - α / 2) * (α / 2) - b r) * y r := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ici ha_lo,
      ae_restrict_of_ae_restrict_of_subset hsub_Ici hb_hi,
      ae_restrict_mem measurableSet_Icc] with r har hbr hr
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by nlinarith)) (hy_nn r hr)
  intro r hr
  have hftc := exp_integral_mul_sub_eq_integral hg_loc hr.1 hr.2 hT
    ((hy.absolutelyContinuousOnInterval_deriv hT).add
      ((ac_of_contDiff_Icc hy.contDiff s T).const_smul (α / 2))) hP_d
  dsimp only [Pi.add_apply, smul_eq_mul] at hftc
  have hint_nn : 0 ≤ ∫ ξ in s..r, (E ξ * ((a ξ - α / 2) * (α / 2) - b ξ) * y ξ) :=
    intervalIntegral.integral_nonneg_of_ae_restrict hr.1
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr.2) hP_nn)
  exact pos_of_mul_pos_right (by linarith : 0 < E r * (deriv y r + (α / 2) * y r))
    (Real.exp_pos _).le

private lemma dampedSol_pos_of_initial {a b y : ℝ → ℝ} {t₀ s α B : ℝ}
    (ha : LocallyIntegrable a volume) (hα : 0 < α) (hB : 4 * B ≤ α ^ 2)
    (ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t)
    (hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B) (hs : t₀ ≤ s)
    (hy : IsSecondOrderDampedMildSol a b 0 y) (hy_nn : 0 ≤ y s)
    (hφ₀ : 0 < deriv y s + (α / 2) * y s) (hinit : 0 < y s ∨ (y s = 0 ∧ 0 < deriv y s)) :
    ∀ t : ℝ, s < t → 0 < y t ∧ 0 < deriv y t + (α / 2) * y t := by
  have hpos_all : ∀ t₁ : ℝ, s < t₁ → 0 < y t₁ := fun t₁ ht₁ ↦ by
    by_contra hle; push Not at hle
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo s (s + δ), 0 < y r := by
      rcases hinit with hpos | ⟨hz, hdpos⟩
      · obtain ⟨δ, hδ_p, hδ_m⟩ := Metric.eventually_nhds_iff.mp
          (hy.continuous.continuousAt.eventually (Ioi_mem_nhds hpos))
        exact ⟨δ, hδ_p, fun r hr ↦ hδ_m (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2])⟩
      · obtain ⟨δ, hδ_p, hδ_m⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
          ((hasDerivAt_iff_tendsto_slope.mp (hy.hasDerivAt s)).eventually (Ioi_mem_nhds hdpos)))
        refine ⟨δ, hδ_p, fun r hr ↦ ?_⟩; have hrs : 0 < r - s := sub_pos.mpr hr.1
        have hm := mul_pos (hδ_m (by rw [Real.dist_eq, abs_of_pos hrs]; linarith [hr.2])
          (ne_of_gt hr.1)) hrs
        rwa [slope_def_field, hz, sub_zero, div_mul_cancel₀ _ hrs.ne'] at hm
    obtain ⟨δ, hδ_pos, hδ_pos_y⟩ := hδ; let s₀ := min t₁ (s + δ / 2)
    have hs_lt_s₀ : s < s₀ := lt_min ht₁ (by linarith)
    have hs₀_pos : 0 < y s₀ := hδ_pos_y s₀ ⟨hs_lt_s₀, (min_le_right _ _).trans_lt (by linarith)⟩
    let S := {r ∈ Icc s₀ t₁ | y r ≤ 0}; let t' := sInf S
    have hS_bdd : BddBelow S := ⟨s₀, fun _ h ↦ h.1.1⟩
    have ht'_mem : t' ∈ S := (isClosed_Icc.inter (isClosed_le hy.continuous continuous_const)
      ).csInf_mem ⟨t₁, ⟨(lt_of_le_of_ne (min_le_left t₁ (s + δ / 2)) fun h ↦ by
        rw [← h] at hle; linarith).le, le_rfl⟩, hle⟩ hS_bdd
    have hs_lt_t' : s < t' := hs_lt_s₀.trans_le ht'_mem.1.1
    have hy_Ico : ∀ r ∈ Ico s t', 0 ≤ y r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hsr; · exact hy_nn
      · by_cases hrs₀ : r < s₀
        · exact (hδ_pos_y r ⟨hsr, (hrs₀.trans_le (min_le_right _ _)).trans (by linarith)⟩).le
        · push Not at hrs₀; by_contra hr_le; push Not at hr_le
          exact (csInf_le hS_bdd ⟨⟨hrs₀, hr.2.le.trans ht'_mem.1.2⟩, hr_le.le⟩).not_gt hr.2
    have hy_t'_nn : 0 ≤ y t' :=
      ge_of_tendsto (hy.continuous.continuousWithinAt (s := Iio t')).tendsto
        (by filter_upwards [Ioo_mem_nhdsLT hs_lt_t'] with r hr using hy_Ico r ⟨hr.1.le, hr.2⟩)
    have hcone := dampedSol_cone_pos_on_Icc ha hα hB ha_lo hb_hi hs hs_lt_t'.le hy hφ₀
      fun r hr ↦ (eq_or_lt_of_le hr.2).elim (fun h ↦ h ▸ hy_t'_nn) fun h ↦ hy_Ico r ⟨hr.1, h⟩
    let Q : ℝ → ℝ := fun r ↦ Real.exp ((α / 2) * r) * y r
    have hQ_strict : StrictMonoOn Q (Icc s t') := strictMonoOn_of_deriv_pos (convex_Icc s t')
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hy.continuous).continuousOn fun r hr ↦ by
      rw [interior_Icc] at hr
      have hQ' : HasDerivAt Q (Real.exp ((α / 2) * r) * (deriv y r + (α / 2) * y r)) r :=
        (((hasDerivAt_exp_mul_sub (α / 2) 0 r).mul (hy.hasDerivAt r)).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp only [Q, Pi.mul_apply, sub_zero])).congr_deriv
            (by simp only [sub_zero]; ring)
      rw [hQ'.deriv]; exact mul_pos (Real.exp_pos _) (hcone r (Ioo_subset_Icc_self hr))
    have hQs := hQ_strict (left_mem_Icc.mpr hs_lt_t'.le) (right_mem_Icc.mpr hs_lt_t'.le) hs_lt_t'
    linarith [ht'_mem.2, pos_of_mul_pos_right
      ((mul_nonneg (Real.exp_pos _).le hy_nn).trans_lt hQs) (Real.exp_pos _).le]
  exact fun t ht ↦ ⟨hpos_all t ht, dampedSol_cone_pos_on_Icc ha hα hB ha_lo hb_hi hs ht.le hy hφ₀
    (fun r hr ↦ (eq_or_lt_of_le hr.1).elim (fun h ↦ h ▸ hy_nn) fun h ↦ (hpos_all r h).le)
    t (right_mem_Icc.mpr ht.le)⟩

/-- **Positivity of the fundamental function** (`[BDK]`, p. 551). -/
theorem secondOrderFundamentalFun_pos {a b : ℝ → ℝ} {t₀ α B : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hB : 4 * B ≤ α ^ 2) (ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t)
    (hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B) {s t : ℝ} (hs : t₀ ≤ s) (hst : s < t) :
    0 < secondOrderFundamentalFun a b t s :=
  (dampedSol_pos_of_initial ha hα hB ha_lo hb_hi hs
    (isSecondOrderDampedMildSol_secondOrderFundamentalFun ha hb s)
    (by simp) (by simp [ha, hb]) (Or.inr ⟨by simp, by simp [ha, hb]⟩) t hst).1

/-- **Nonnegativity of the fundamental function** for `t₀ ≤ s ≤ t` (`[BDK]`, p. 551). -/
theorem secondOrderFundamentalFun_nonneg {a b : ℝ → ℝ} {t₀ α B : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hB : 4 * B ≤ α ^ 2) (ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t)
    (hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) :
    0 ≤ secondOrderFundamentalFun a b t s :=
  hst.eq_or_lt.elim (fun h ↦ by subst h; simp)
    (fun hlt ↦ (secondOrderFundamentalFun_pos ha hb hα hB ha_lo hb_hi hs hlt).le)

/-- **Strict positivity propagation for Cauchy solutions** for `s < t` with `0 < y₀ ∨ 0 < y₁`. -/
theorem secondOrderCauchySol_pos_of_initial_nonneg {a b : ℝ → ℝ} {t₀ α B y₀ y₁ : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hB : 4 * B ≤ α ^ 2) (ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t)
    (hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B) (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁)
    (hpos : 0 < y₀ ∨ 0 < y₁) {s t : ℝ} (hs : t₀ ≤ s) (hst : s < t) :
    0 < secondOrderCauchySol a b y₀ y₁ s t ∧
      0 < deriv (secondOrderCauchySol a b y₀ y₁ s) t +
        (α / 2) * secondOrderCauchySol a b y₀ y₁ s t := by
  have hφ₀ : 0 < deriv (secondOrderCauchySol a b y₀ y₁ s) s +
      (α / 2) * secondOrderCauchySol a b y₀ y₁ s s := by
    rw [secondOrderCauchySol_self ha hb, deriv_secondOrderCauchySol_self ha hb]
    rcases hpos with h0 | h1 <;> nlinarith
  have hinit : 0 < secondOrderCauchySol a b y₀ y₁ s s ∨
      (secondOrderCauchySol a b y₀ y₁ s s = 0 ∧ 0 < deriv (secondOrderCauchySol a b y₀ y₁ s) s) :=
    hy₀.eq_or_lt.elim (fun h ↦ Or.inr ⟨by simp [ha, hb, ← h],
      by simpa [ha, hb] using hpos.resolve_left (by simp [h])⟩)
      fun h0 ↦ Or.inl (by simpa [ha, hb] using h0)
  exact dampedSol_pos_of_initial ha hα hB ha_lo hb_hi hs
    (isSecondOrderDampedMildSol_secondOrderCauchySol ha hb y₀ y₁ s)
    (by simpa [ha, hb] using hy₀) hφ₀ hinit t hst

/-- **Strict positivity propagation for Cauchy solutions** with `0 < y₀`, `0 ≤ y₁`. -/
theorem secondOrderCauchySol_pos_of_initial_pos {a b : ℝ → ℝ} {t₀ α B y₀ y₁ : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hB : 4 * B ≤ α ^ 2) (ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t)
    (hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B) (hy₀ : 0 < y₀) (hy₁ : 0 ≤ y₁)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) :
    0 < secondOrderCauchySol a b y₀ y₁ s t ∧
      0 < deriv (secondOrderCauchySol a b y₀ y₁ s) t +
        (α / 2) * secondOrderCauchySol a b y₀ y₁ s t :=
  hst.eq_or_lt.elim (fun h ↦ by subst h; simp [ha, hb, hy₀]; nlinarith) fun hlt ↦
    secondOrderCauchySol_pos_of_initial_nonneg ha hb hα hB ha_lo hb_hi hy₀.le hy₁ (Or.inl hy₀)
      hs hlt

/-- **Nonnegativity propagation for Cauchy solutions** for `t₀ ≤ s ≤ t`. -/
theorem secondOrderCauchySol_nonneg_of_initial_nonneg {a b : ℝ → ℝ} {t₀ α B y₀ y₁ : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hB : 4 * B ≤ α ^ 2) (ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t)
    (hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B) (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) : 0 ≤ secondOrderCauchySol a b y₀ y₁ s t :=
  hst.eq_or_lt.elim (fun h ↦ by subst h; simpa [secondOrderCauchySol_self ha hb] using hy₀)
    fun hlt ↦ (em (0 < y₀ ∨ 0 < y₁)).elim
      (fun hp ↦ (secondOrderCauchySol_pos_of_initial_nonneg ha hb hα hB ha_lo hb_hi
        hy₀ hy₁ hp hs hlt).1.le)
      fun hnp ↦ by
        push Not at hnp; rw [le_antisymm hnp.1 hy₀, le_antisymm hnp.2 hy₁,
          secondOrderCauchySol_eq_linear_comb]; simp

/-- **Integral bound against `b`** (`[BDK]`, p. 551). -/
theorem integral_secondOrderFundamentalFun_mul_le_one {a b : ℝ → ℝ} {t₀ α B : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hB : 4 * B ≤ α ^ 2) (ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t)
    (hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B) {t : ℝ} (ht : t₀ ≤ t) :
    ∫ s in t₀..t, secondOrderFundamentalFun a b t s * b s ≤ 1 := by
  linarith [one_sub_cauchySol_one_zero_eq_integral ha hb ht,
    (secondOrderCauchySol_pos_of_initial_pos ha hb hα hB ha_lo hb_hi one_pos le_rfl le_rfl ht).1]

private lemma secondOrderFundamentalFun_le_inv_of_nonneg {a b : ℝ → ℝ} {t₀ α B : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hB : 4 * B ≤ α ^ 2) (ha_lo : ∀ᵐ r ∂volume.restrict (Ici t₀), α ≤ a r)
    (hb_lo : ∀ᵐ r ∂volume.restrict (Ici t₀), 0 ≤ b r)
    (hb_hi : ∀ᵐ r ∂volume.restrict (Ici t₀), b r ≤ B) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) :
    secondOrderFundamentalFun a b t s ≤ (1 - Real.exp (-α * (t - s))) / α ∧
      ∀ r ∈ Icc s t, deriv (fun x ↦ secondOrderFundamentalFun a b x s) r ≤
        Real.exp (-α * (r - s)) := by
  let u : ℝ → ℝ := fun r ↦ secondOrderFundamentalFun a b r s
  have hu_sol := isSecondOrderDampedMildSol_secondOrderFundamentalFun ha hb s
  have hsub_Ici : Icc s t ⊆ Ici t₀ := fun _ hr ↦ hs.trans hr.1
  have hP := exp_integral_mul_deriv_le_of_nonneg ha hb hu_sol hst
    (fun r hr ↦ secondOrderFundamentalFun_nonneg ha hb hα hB ha_lo hb_hi hs hr.1)
    (ae_restrict_of_ae_restrict_of_subset hsub_Ici hb_lo)
  have hdu_bound : ∀ r ∈ Icc s t, deriv u r ≤ Real.exp (-α * (r - s)) := fun r hr ↦ by
    have hPr : Real.exp (∫ ξ in s..r, a ξ) * deriv u r ≤ 1 := by
      simpa only [u, deriv_secondOrderFundamentalFun_fst_self ha hb] using hP r hr
    have hdu_le : deriv u r ≤ Real.exp (-∫ ξ in s..r, a ξ) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _)]; exact hPr
    have hint_a : α * (r - s) ≤ ∫ ξ in s..r, a ξ := by
      rw [← show ∫ _ in s..r, α = α * (r - s) by simp [smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_ae_restrict hr.1 intervalIntegrable_const
        (loc_ii ha s r) (ae_restrict_of_ae_restrict_of_subset
          ((Icc_subset_Icc_right hr.2).trans hsub_Ici) ha_lo)
    exact hdu_le.trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨?_, hdu_bound⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    hu_sol.continuous.continuousOn (fun r _ ↦ hu_sol.hasDerivAt r)
    (hu_sol.continuous_deriv.intervalIntegrable s t)
  rw [secondOrderFundamentalFun_self, sub_zero] at hftc
  change secondOrderFundamentalFun a b t s ≤ _; rw [← hftc, ← integral_exp_neg_mul_sub hα.ne']
  exact intervalIntegral.integral_mono_ae_restrict hst
    (hu_sol.continuous_deriv.intervalIntegrable s t)
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).intervalIntegrable s t)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using hdu_bound r hr)

private lemma isSecondOrderDampedMildSol_exp_mul {a b y : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (hy : IsSecondOrderDampedMildSol a b 0 y) (μ s : ℝ) :
    IsSecondOrderDampedMildSol (fun t ↦ a t - 2 * μ) (fun t ↦ b t - a t * μ + μ ^ 2) 0
      (fun t ↦ Real.exp (μ * (t - s)) * y t) := by
  let z : ℝ → ℝ := fun t ↦ Real.exp (μ * (t - s)) * y t
  have hE_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (μ * (t - s))) :=
    (Real.contDiff_exp (n := 1)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hz_c1 := hE_c1.mul hy.contDiff
  have hz_deriv : ∀ t : ℝ, deriv z t = Real.exp (μ * (t - s)) * (deriv y t + μ * y t) := fun t ↦
    (((hasDerivAt_exp_mul_sub μ s t).mul (hy.hasDerivAt t)).congr_deriv (by ring)).deriv
  have hz_ac : ∀ c d : ℝ, c ≤ d → AbsolutelyContinuousOnInterval (deriv z) c d := fun c d hcd ↦ by
    rw [show deriv z = fun t ↦ Real.exp (μ * (t - s)) * (deriv y t + μ * y t) from
      funext hz_deriv]
    exact (ac_of_contDiff_Icc hE_c1 c d).mul ((hy.absolutelyContinuousOnInterval_deriv hcd).add
      ((ac_of_contDiff_Icc hy.contDiff c d).const_smul μ))
  have hz_ae : ∀ᵐ t ∂volume, HasDerivAt (deriv z)
      (-(a t - 2 * μ) * deriv z t - (b t - a t * μ + μ ^ 2) * z t + (0 : ℝ → ℝ) t) t := by
    filter_upwards [hy.ae_hasDerivAt_deriv] with t hdy
    have hdy' : HasDerivAt (deriv y) (-a t * deriv y t - b t * y t) t := by
      simpa only [Pi.zero_apply, add_zero] using hdy
    have hd : HasDerivAt (fun x ↦ Real.exp (μ * (x - s)) * (deriv y x + μ * y x))
        (-(a t - 2 * μ) * deriv z t - (b t - a t * μ + μ ^ 2) * z t + (0 : ℝ → ℝ) t) t := by
      refine ((hasDerivAt_exp_mul_sub μ s t).mul
        (hdy'.add ((hy.hasDerivAt t).const_mul μ))).congr_deriv ?_
      rw [hz_deriv t]; dsimp only [z, Pi.zero_apply, Pi.add_apply]; ring
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hz_deriv)
  exact isSecondOrderDampedMildSol_of_ac_deriv hz_c1
    ((show ((fun t ↦ -(a t - 2 * μ) * deriv z t) - fun t ↦ (b t - a t * μ + μ ^ 2) * z t) =
        fun t ↦ -(a t - 2 * μ) * deriv z t - (b t - a t * μ + μ ^ 2) * z t + (0 : ℝ → ℝ) t from
      funext fun t ↦ by simp only [Pi.sub_apply, Pi.zero_apply, add_zero]) ▸
      ((locallyIntegrable_shifted_a ha μ).neg.mul_continuous (hz_c1.continuous_deriv le_rfl)).sub
        ((locallyIntegrable_shifted_b ha hb μ).mul_continuous hz_c1.continuous)) hz_ac hz_ae

private lemma secondOrderCauchySol_exp_mul {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (μ y₀ y₁ s t : ℝ) :
    Real.exp (μ * (t - s)) * secondOrderCauchySol a b y₀ y₁ s t =
      secondOrderCauchySol (fun r ↦ a r - 2 * μ) (fun r ↦ b r - a r * μ + μ ^ 2)
        y₀ (y₁ + μ * y₀) s t := by
  have hy_sol := isSecondOrderDampedMildSol_secondOrderCauchySol ha hb y₀ y₁ s
  have hdz_s : deriv (fun r ↦ Real.exp (μ * (r - s)) * secondOrderCauchySol a b y₀ y₁ s r) s =
      y₁ + μ * y₀ := by
    have hd := ((hasDerivAt_exp_mul_sub μ s s).mul (hy_sol.hasDerivAt s)).deriv
    change deriv (fun r ↦ Real.exp (μ * (r - s)) * secondOrderCauchySol a b y₀ y₁ s r) s = _ at hd
    rw [hd, sub_self, mul_zero, Real.exp_zero, secondOrderCauchySol_self ha hb,
      deriv_secondOrderCauchySol_self ha hb]; ring
  have ha' := locallyIntegrable_shifted_a ha μ; have hb' := locallyIntegrable_shifted_b ha hb μ
  exact eq_of_isSecondOrderDampedMildSol_eq_at ha' hb'
    (isSecondOrderDampedMildSol_exp_mul ha hb hy_sol μ s)
    (isSecondOrderDampedMildSol_secondOrderCauchySol ha' hb' y₀ (y₁ + μ * y₀) s) s
    (by simp [ha, hb, ha', hb']) (by rw [hdz_s, deriv_secondOrderCauchySol_self ha' hb']) t

private lemma shifted_bounds_of_ae {a b : ℝ → ℝ} {t₀ α A β B : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hβ : 0 < β) (hB : 4 * B ≤ α ^ 2)
    (ha_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t ∧ a t ≤ A)
    (hb_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), β ≤ b t ∧ b t ≤ B) :
    let μ := min (α / 4) (β / (2 * A))
    0 < μ ∧ 0 < α - 2 * μ ∧ 4 * (B - α * μ + μ ^ 2) ≤ (α - 2 * μ) ^ 2 ∧
      LocallyIntegrable (fun t ↦ a t - 2 * μ) volume ∧
      LocallyIntegrable (fun t ↦ b t - a t * μ + μ ^ 2) volume ∧
      (∀ᵐ t ∂volume.restrict (Ici t₀), α - 2 * μ ≤ a t - 2 * μ) ∧
      (∀ᵐ t ∂volume.restrict (Ici t₀), 0 ≤ b t - a t * μ + μ ^ 2) ∧
      (∀ᵐ t ∂volume.restrict (Ici t₀), b t - a t * μ + μ ^ 2 ≤ B - α * μ + μ ^ 2) := by
  have : NeZero (volume.restrict (Ici t₀)) := neZero_volume_restrict_Ici t₀
  obtain ⟨_, ht₁a, _⟩ := (ha_bounds.and hb_bounds).exists
  have hA : 0 < A := hα.trans_le (ht₁a.1.trans ht₁a.2)
  let μ := min (α / 4) (β / (2 * A))
  have hμ_pos : 0 < μ := lt_min (by positivity) (by positivity)
  have hμ_le_a : μ ≤ α / 4 := min_le_left _ _
  have hμ_le_b : μ ≤ β / (2 * A) := min_le_right _ _
  refine ⟨hμ_pos, by linarith, by nlinarith, locallyIntegrable_shifted_a ha μ,
    locallyIntegrable_shifted_b ha hb μ, ha_bounds.mono fun t ht ↦ by linarith [ht.1], ?_, ?_⟩
  · filter_upwards [ha_bounds, hb_bounds] with t hta htb
    have hAμ : a t * μ ≤ β / 2 := (mul_le_mul_of_nonneg_right hta.2 hμ_pos.le).trans
      ((mul_le_mul_of_nonneg_left hμ_le_b hA.le).trans (by field_simp [hA.ne']; norm_num))
    nlinarith [htb.1, sq_nonneg μ]
  · filter_upwards [ha_bounds, hb_bounds] with t hta htb; nlinarith [hta.1, htb.2]

/-- **Exponential decay bound for `ODE.secondOrderFundamentalFun`** (`[BDK]`, p. 551). -/
theorem secondOrderFundamentalFun_exp_bound {a b : ℝ → ℝ} {t₀ α A β B : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hβ : 0 < β) (hB : 4 * B ≤ α ^ 2)
    (ha_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t ∧ a t ≤ A)
    (hb_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), β ≤ b t ∧ b t ≤ B) {s t : ℝ} (hs : t₀ ≤ s)
    (hst : s ≤ t) :
    let μ := min (α / 4) (β / (2 * A))
    secondOrderFundamentalFun a b t s ≤ (1 / (α - 2 * μ)) * Real.exp (-μ * (t - s)) := by
  intro μ; obtain ⟨_, hα'_pos, hB'_le, ha_loc, hb_loc, ha'_lo, hb'_lo, hb'_hi⟩ :=
    shifted_bounds_of_ae ha hb hα hβ hB ha_bounds hb_bounds
  have hshift : Real.exp (μ * (t - s)) * secondOrderFundamentalFun a b t s =
      secondOrderFundamentalFun (fun r ↦ a r - 2 * μ) (fun r ↦ b r - a r * μ + μ ^ 2) t s := by
    rw [secondOrderFundamentalFun_eq_secondOrderCauchySol,
      secondOrderFundamentalFun_eq_secondOrderCauchySol]
    simpa only [mul_zero, add_zero] using secondOrderCauchySol_exp_mul ha hb μ 0 1 s t
  have hle' := (secondOrderFundamentalFun_le_inv_of_nonneg ha_loc hb_loc hα'_pos hB'_le
    ha'_lo hb'_lo hb'_hi hs hst).1.trans
    (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hα'_pos.le)
  rw [eq_exp_neg_mul hshift, mul_comm (Real.exp (-(μ * (t - s)))), ← neg_mul]
  exact mul_le_mul_of_nonneg_right hle' (Real.exp_pos _).le

/-- **Uniform `L¹` integral bound on `secondOrderFundamentalFun`** (`[BDK]`, p. 551). -/
theorem integral_secondOrderFundamentalFun_le_exp_bound {a b : ℝ → ℝ} {t₀ α A β B : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hβ : 0 < β) (hB : 4 * B ≤ α ^ 2)
    (ha_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t ∧ a t ≤ A)
    (hb_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), β ≤ b t ∧ b t ≤ B) {t : ℝ} (ht : t₀ ≤ t) :
    let μ := min (α / 4) (β / (2 * A))
    ∫ s in t₀..t, secondOrderFundamentalFun a b t s ≤ 1 / (μ * (α - 2 * μ)) := by
  intro μ; obtain ⟨hμ_pos, hα'_pos, _, _, _, _, _, _⟩ :=
    shifted_bounds_of_ae ha hb hα hβ hB ha_bounds hb_bounds
  let M := 1 / (α - 2 * μ)
  have hR_cont : Continuous (fun s ↦ M * Real.exp (-μ * (t - s))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hint_le := intervalIntegral.integral_mono_on ht
    (secondOrderFundamentalFun_intervalIntegrable_snd ha hb t t₀ t)
    (hR_cont.intervalIntegrable t₀ t) fun s hs ↦
      secondOrderFundamentalFun_exp_bound ha hb hα hβ hB ha_bounds hb_bounds hs.1 hs.2
  have hexp_int : ∫ s in t₀..t, M * Real.exp (-μ * (t - s)) =
      M * (1 - Real.exp (-μ * (t - t₀))) / μ := by
    have hF : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun x ↦ (M / μ) * Real.exp (-μ * (t - x)))
        (M * Real.exp (-μ * (t - s))) s := fun s _ ↦
      ((((((hasDerivAt_id' s).const_sub t).const_mul (-μ)).congr_deriv (by ring)).exp).const_mul
        (M / μ)).congr_deriv (by rw [mul_comm (Real.exp _), ← mul_assoc, div_mul_cancel₀ _
          hμ_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hR_cont.intervalIntegrable t₀ t)]
    ring_nf; rw [Real.exp_zero]; field_simp [hμ_pos.ne']
  have h1 : 1 - Real.exp (-μ * (t - t₀)) ≤ 1 := by linarith [Real.exp_pos (-μ * (t - t₀))]
  calc ∫ s in t₀..t, secondOrderFundamentalFun a b t s ≤ M * (1 - Real.exp (-μ * (t - t₀))) / μ :=
      hexp_int ▸ hint_le
    _ ≤ M * 1 / μ := by gcongr
    _ = 1 / (μ * (α - 2 * μ)) := by simp only [M]; field_simp [hμ_pos.ne', hα'_pos.ne']

private lemma cauchy_basis_exp_bounds {a b : ℝ → ℝ} {t₀ α A β B s t : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hβ : 0 < β) (hB : 4 * B ≤ α ^ 2)
    (ha_bounds : ∀ᵐ r ∂volume.restrict (Ici t₀), α ≤ a r ∧ a r ≤ A)
    (hb_bounds : ∀ᵐ r ∂volume.restrict (Ici t₀), β ≤ b r ∧ b r ≤ B) (hs : t₀ ≤ s) (hst : s ≤ t) :
    let μ := min (α / 4) (β / (2 * A))
    |secondOrderCauchySol a b 1 0 s t| ≤ (1 + μ / (α - 2 * μ)) * Real.exp (-μ * (t - s)) ∧
      |secondOrderCauchySol a b 0 1 s t| ≤ (1 / (α - 2 * μ)) * Real.exp (-μ * (t - s)) ∧
      |deriv (secondOrderCauchySol a b 1 0 s) t| ≤ (α / 2 + μ) * Real.exp (-μ * (t - s)) ∧
      |deriv (secondOrderCauchySol a b 0 1 s) t| ≤ Real.exp (-μ * (t - s)) := by
  intro μ; obtain ⟨hμ_pos, hα'_pos, hB'_le, ha_loc, hb_loc, ha'_lo, hb'_lo, hb'_hi⟩ :=
    shifted_bounds_of_ae ha hb hα hβ hB ha_bounds hb_bounds
  let a' : ℝ → ℝ := fun r ↦ a r - 2 * μ; let b' : ℝ → ℝ := fun r ↦ b r - a r * μ + μ ^ 2
  let v := secondOrderCauchySol a b 1 0 s; let u := secondOrderCauchySol a b 0 1 s
  let v₀ := secondOrderCauchySol a' b' 1 0 s
  let u₀ := fun r ↦ secondOrderFundamentalFun a' b' r s
  have hv₀_pos := secondOrderCauchySol_pos_of_initial_pos ha_loc hb_loc hα'_pos hB'_le
    ha'_lo hb'_hi one_pos le_rfl hs hst
  have hv₀_le_one : v₀ t ≤ 1 := by
    have hint_nn : 0 ≤ ∫ r in s..t, secondOrderFundamentalFun a' b' t r * b' r := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hst ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hr ↦ hs.trans hr.1) hb'_lo,
        ae_restrict_mem measurableSet_Icc] with r hbr hr
      exact mul_nonneg (secondOrderFundamentalFun_nonneg ha_loc hb_loc hα'_pos hB'_le
        ha'_lo hb'_hi (hs.trans hr.1) hr.2) hbr
    linarith [one_sub_cauchySol_one_zero_eq_integral ha_loc hb_loc hst]
  have hdv₀_np : deriv v₀ t ≤ 0 := by
    have hPt := (exp_integral_mul_deriv_le_of_nonneg ha_loc hb_loc
      (isSecondOrderDampedMildSol_secondOrderCauchySol ha_loc hb_loc 1 0 s) hst
      (fun r hr ↦ (secondOrderCauchySol_pos_of_initial_pos ha_loc hb_loc hα'_pos hB'_le
        ha'_lo hb'_hi one_pos le_rfl hs hr.1).1.le)
      (ae_restrict_of_ae_restrict_of_subset (fun _ hr ↦ hs.trans hr.1) hb'_lo))
      t (right_mem_Icc.mpr hst)
    rw [deriv_secondOrderCauchySol_self ha_loc hb_loc] at hPt
    nlinarith [Real.exp_pos (∫ ξ in s..t, a' ξ)]
  have hu₀_sol := isSecondOrderDampedMildSol_secondOrderFundamentalFun ha_loc hb_loc s
  have hv₀_sol := isSecondOrderDampedMildSol_secondOrderCauchySol ha_loc hb_loc 1 0 s
  have hu₀_pair := secondOrderFundamentalFun_le_inv_of_nonneg ha_loc hb_loc hα'_pos hB'_le
    ha'_lo hb'_lo hb'_hi hs hst
  have hu₀_nn :=
    secondOrderFundamentalFun_nonneg ha_loc hb_loc hα'_pos hB'_le ha'_lo hb'_hi hs hst
  have hu₀_le : u₀ t ≤ 1 / (α - 2 * μ) := hu₀_pair.1.trans
    (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hα'_pos.le)
  have hu_eq : u = fun r ↦ Real.exp (-μ * (r - s)) * u₀ r := funext fun r ↦ by
    have h := secondOrderCauchySol_exp_mul ha hb μ 0 1 s r
    simpa only [u, u₀, mul_zero, add_zero, secondOrderFundamentalFun_eq_secondOrderCauchySol,
      neg_mul] using eq_exp_neg_mul h
  have hv_eq : v = fun r ↦ Real.exp (-μ * (r - s)) * (v₀ r + μ * u₀ r) := funext fun r ↦ by
    have h := secondOrderCauchySol_exp_mul ha hb μ 1 0 s r
    rw [zero_add, mul_one, secondOrderCauchySol_eq_linear_comb _ _ 1 μ, one_mul] at h
    simpa only [v, v₀, u₀, secondOrderFundamentalFun_eq_secondOrderCauchySol,
      neg_mul] using eq_exp_neg_mul h
  have hv_le : |v t| ≤ (1 + μ / (α - 2 * μ)) * Real.exp (-μ * (t - s)) := by
    have hm := mul_le_mul_of_nonneg_left hu₀_le hμ_pos.le; rw [mul_one_div] at hm
    rw [congrFun hv_eq t, abs_of_pos (mul_pos (Real.exp_pos _)
      (by linarith [hv₀_pos.1, mul_nonneg hμ_pos.le hu₀_nn])), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hu_le : |u t| ≤ (1 / (α - 2 * μ)) * Real.exp (-μ * (t - s)) := by
    dsimp only [u]; rw [← secondOrderFundamentalFun_eq_secondOrderCauchySol,
      abs_of_nonneg (secondOrderFundamentalFun_nonneg ha hb hα hB
        (ha_bounds.mono fun _ h ↦ h.1) (hb_bounds.mono fun _ h ↦ h.2) hs hst)]
    exact secondOrderFundamentalFun_exp_bound ha hb hα hβ hB ha_bounds hb_bounds hs hst
  have hdu₀_hi : deriv u₀ t ≤ 1 := (hu₀_pair.2 t (right_mem_Icc.mpr hst)).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hst]))
  have hdu₀_lo : -(1 / 2 : ℝ) < deriv u₀ t := by
    have hcone : 0 < deriv u₀ t + ((α - 2 * μ) / 2) * u₀ t := by
      rw [show u₀ = secondOrderCauchySol a' b' 0 1 s from
        funext fun r ↦ secondOrderFundamentalFun_eq_secondOrderCauchySol a' b' r s]
      exact hst.eq_or_lt.elim (fun h ↦ by
          subst h; rw [secondOrderCauchySol_self ha_loc hb_loc,
            deriv_secondOrderCauchySol_self ha_loc hb_loc]; norm_num)
        fun hlt ↦ (secondOrderCauchySol_pos_of_initial_nonneg ha_loc hb_loc hα'_pos hB'_le
          ha'_lo hb'_hi le_rfl zero_le_one (Or.inr one_pos) hs hlt).2
    have h1 : (α - 2 * μ) * u₀ t ≤ 1 :=
      (le_div_iff₀' hα'_pos).mp (by simpa only [one_div] using hu₀_le)
    linarith
  have hμ_u₀ : μ * u₀ t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu₀_le hμ_pos.le).trans
    (by rw [mul_one_div, div_le_iff₀ hα'_pos]; linarith [min_le_left (α / 4) (β / (2 * A))])
  have hdu₀_shift : |deriv u₀ t - μ * u₀ t| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith [mul_nonneg hμ_pos.le hu₀_nn]⟩
  have hdv₀_shift : |deriv v₀ t - μ * v₀ t| ≤ α / 2 :=
    abs_le.mpr ⟨by nlinarith [hv₀_pos.2, hv₀_le_one], by nlinarith [hv₀_pos.1, hdv₀_np]⟩
  have hdu_abs : |deriv u t| ≤ Real.exp (-μ * (t - s)) := by
    have hdu : HasDerivAt u (Real.exp (-μ * (t - s)) * (deriv u₀ t - μ * u₀ t)) t := by
      rw [hu_eq]
      exact ((hasDerivAt_exp_mul_sub (-μ) s t).mul (hu₀_sol.hasDerivAt t)).congr_deriv (by ring)
    rw [hdu.deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hdu₀_shift (Real.exp_pos _).le).trans_eq (mul_one _)
  have hdv_abs : |deriv v t| ≤ (α / 2 + μ) * Real.exp (-μ * (t - s)) := by
    have hdv : HasDerivAt v (Real.exp (-μ * (t - s)) *
        ((deriv v₀ t - μ * v₀ t) + μ * (deriv u₀ t - μ * u₀ t))) t := by
      rw [hv_eq]; refine ((hasDerivAt_exp_mul_sub (-μ) s t).mul
        ((hv₀_sol.hasDerivAt t).add ((hu₀_sol.hasDerivAt t).const_mul μ))).congr_deriv ?_
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdv.deriv, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hdv₀_shift ?_))
      (Real.exp_pos _).le
    rw [abs_mul, abs_of_pos hμ_pos]; exact mul_le_of_le_one_right hμ_pos.le hdu₀_shift
  exact ⟨hv_le, hu_le, hdv_abs, hdu_abs⟩

/-- **Uniform exponential stability for Cauchy solutions** (`[BDK]`, p. 551). -/
theorem secondOrderCauchySol_exp_stable {a b : ℝ → ℝ} {t₀ α A β B y₀ y₁ : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hβ : 0 < β) (hB : 4 * B ≤ α ^ 2)
    (ha_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t ∧ a t ≤ A)
    (hb_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), β ≤ b t ∧ b t ≤ B) {s t : ℝ} (hs : t₀ ≤ s)
    (hst : s ≤ t) :
    let μ := min (α / 4) (β / (2 * A))
    |secondOrderCauchySol a b y₀ y₁ s t| ≤
      (1 + μ / (α - 2 * μ)) * Real.exp (-μ * (t - s)) * |y₀| +
        (1 / (α - 2 * μ)) * Real.exp (-μ * (t - s)) * |y₁| := by
  intro μ; obtain ⟨h10, h01, _, _⟩ :=
    cauchy_basis_exp_bounds ha hb hα hβ hB ha_bounds hb_bounds hs hst
  rw [secondOrderCauchySol_eq_linear_comb]
  exact (abs_add_le _ _).trans (by simp only [abs_mul, mul_comm |y₀|, mul_comm |y₁|]; gcongr)

/-- **Uniform exponential stability for Cauchy solution derivatives** (`[BDK]`, p. 551). -/
theorem deriv_secondOrderCauchySol_exp_stable {a b : ℝ → ℝ} {t₀ α A β B y₀ y₁ : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hα : 0 < α)
    (hβ : 0 < β) (hB : 4 * B ≤ α ^ 2)
    (ha_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t ∧ a t ≤ A)
    (hb_bounds : ∀ᵐ t ∂volume.restrict (Ici t₀), β ≤ b t ∧ b t ≤ B) {s t : ℝ} (hs : t₀ ≤ s)
    (hst : s ≤ t) :
    let μ := min (α / 4) (β / (2 * A))
    |deriv (secondOrderCauchySol a b y₀ y₁ s) t| ≤
      (α / 2 + μ) * Real.exp (-μ * (t - s)) * |y₀| + Real.exp (-μ * (t - s)) * |y₁| := by
  intro μ; obtain ⟨_, _, hdv, hdu⟩ :=
    cauchy_basis_exp_bounds ha hb hα hβ hB ha_bounds hb_bounds hs hst
  have hlin : secondOrderCauchySol a b y₀ y₁ s =
      y₀ • secondOrderCauchySol a b 1 0 s + y₁ • secondOrderCauchySol a b 0 1 s :=
    funext fun r ↦ by simp [secondOrderCauchySol_eq_linear_comb a b y₀ y₁ s r]
  have hv_d :=
    ((isSecondOrderDampedMildSol_secondOrderCauchySol ha hb 1 0 s).hasDerivAt t).differentiableAt
  have hu_d :=
    ((isSecondOrderDampedMildSol_secondOrderCauchySol ha hb 0 1 s).hasDerivAt t).differentiableAt
  rw [show deriv (secondOrderCauchySol a b y₀ y₁ s) t =
      y₀ * deriv (secondOrderCauchySol a b 1 0 s) t +
        y₁ * deriv (secondOrderCauchySol a b 0 1 s) t from by
    rw [hlin, deriv_add (hv_d.const_smul y₀) (hu_d.const_smul y₁),
      deriv_const_smul y₀ hv_d, deriv_const_smul y₁ hu_d]; simp only [smul_eq_mul]]
  exact (abs_add_le _ _).trans (by simp only [abs_mul, mul_comm |y₀|, mul_comm |y₁|]; gcongr)

end FundamentalStability

/-! ### 3. Constant-Coefficient and Sharpness Witnesses -/

section Witnesses

private lemma constCoeff_fundamentalFun_eq {a b s : ℝ} {y dy : ℝ → ℝ} (hc2 : ContDiff ℝ 2 y)
    (hdy : ∀ r, HasDerivAt y (dy r) r) (hode : ∀ r, HasDerivAt dy (-a * dy r - b * y r) r)
    (hys : y s = 0) (hdys : dy s = 1) (t : ℝ) :
    secondOrderFundamentalFun (fun _ ↦ a) (fun _ ↦ b) t s = y t := by
  have heq_deriv : deriv y = dy := funext fun r ↦ (hdy r).deriv
  have hloc : LocallyIntegrable (fun r ↦ -a * deriv y r - b * y r + (0 : ℝ → ℝ) r) volume :=
    (((locallyIntegrable_const _).mul_continuous (hc2.continuous_deriv (by norm_num))).sub
      ((locallyIntegrable_const _).mul_continuous hc2.continuous)).add locallyIntegrable_zero
  rw [secondOrderFundamentalFun_eq_secondOrderCauchySol]
  have heq := eq_secondOrderCauchySol (locallyIntegrable_const a) (locallyIntegrable_const b)
    (isSecondOrderDampedMildSol_of_contDiff_two hc2 hloc
      fun r ↦ by simpa [heq_deriv] using hode r) s t
  simpa only [hys, show deriv y s = 1 by rw [heq_deriv, hdys]] using heq.symm

/-- **Critically damped constant-coefficient witness** (`a ≡ 2, b ≡ 1`). -/
theorem secondOrderFundamentalFun_const_two_one (t s : ℝ) :
    secondOrderFundamentalFun (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ)) t s =
      (t - s) * Real.exp (-(t - s)) := by
  refine constCoeff_fundamentalFun_eq (a := 2) (b := 1)
    (y := fun r ↦ (r - s) * Real.exp (-(r - s)))
    (dy := fun r ↦ (1 - (r - s)) * Real.exp (-(r - s)))
    ((contDiff_id.sub contDiff_const).mul
      (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg))
    (fun r ↦ (((hasDerivAt_id' r).sub_const s).mul
      (by simpa only [neg_one_mul] using hasDerivAt_exp_mul_sub (-1) s r)).congr_deriv (by ring))
    (fun r ↦ ((((hasDerivAt_id' r).sub_const s).const_sub (1 : ℝ)).mul
      (by simpa only [neg_one_mul] using hasDerivAt_exp_mul_sub (-1) s r)).congr_deriv (by ring))
    (by simp) (by simp) t

/-- **Overdamped constant-coefficient witness** (`a ≡ 3, b ≡ 2`). -/
theorem secondOrderFundamentalFun_const_three_two (t s : ℝ) :
    secondOrderFundamentalFun (fun _ ↦ (3 : ℝ)) (fun _ ↦ (2 : ℝ)) t s =
      Real.exp (-(t - s)) - Real.exp (-2 * (t - s)) := by
  refine constCoeff_fundamentalFun_eq (a := 3) (b := 2)
    (y := fun r ↦ Real.exp (-(r - s)) - Real.exp (-2 * (r - s)))
    (dy := fun r ↦ -Real.exp (-(r - s)) + 2 * Real.exp (-2 * (r - s)))
    ((Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg).sub
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    (fun r ↦ ((((hasDerivAt_id' r).sub_const s).neg.exp).sub
      (hasDerivAt_exp_mul_sub (-2) s r)).congr_deriv (by dsimp only [Pi.neg_apply]; ring))
    (fun r ↦ (((((hasDerivAt_id' r).sub_const s).neg.exp).neg).add
      ((hasDerivAt_exp_mul_sub (-2) s r).const_mul 2)).congr_deriv
        (by dsimp only [Pi.neg_apply]; ring))
    (by simp) (by norm_num) t

/-- **Sharpness counterexample** (`a ≡ 0, b ≡ 1`, violating `4 * B ≤ α ^ 2`). -/
theorem secondOrderFundamentalFun_const_zero_one_neg_witness (s : ℝ) :
    ∃ t : ℝ, s < t ∧ secondOrderFundamentalFun (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t s < 0 := by
  have hfun : ∀ t : ℝ, secondOrderFundamentalFun (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t s =
      Real.sin (t - s) := fun t ↦
    constCoeff_fundamentalFun_eq (a := 0) (b := 1)
      (y := fun r ↦ Real.sin (r - s)) (dy := fun r ↦ Real.cos (r - s))
      (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))
      (fun r ↦ (((hasDerivAt_id' r).sub_const s).sin).congr_deriv (by ring))
      (fun r ↦ (((hasDerivAt_id' r).sub_const s).cos).congr_deriv (by ring)) (by simp) (by simp) t
  refine ⟨s + 3 * Real.pi / 2, by linarith [Real.pi_pos], ?_⟩
  rw [hfun, add_sub_cancel_left, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]; norm_num

end Witnesses

end ODE
