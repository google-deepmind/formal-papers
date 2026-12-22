/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import TauCeti.Analysis.GradientFlow.MaximalSlope.Basic

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Monotone

/-!
# Kurdyka–Łojasiewicz Arc-Length Estimates, Finite Trajectory Length, and Convergence

This module develops desingularized arc-length step estimates along quadratic curves of maximal
slope, uniform ball trapping, finite trajectory length, and strong asymptotic convergence from a
single local metric Kurdyka–Łojasiewicz cluster point on complete metric spaces without convexity.

## Main declarations

* `TauCeti.antitoneOn_ae_diff_and_lintegral`: almost-everywhere differentiability and lower
  Lebesgue integral drop bound for antitone real functions on compact intervals.
* `TauCeti.IsCurveOfMaximalSlope.edist_and_lintegral_metricDerivative_le_sub_desingularizing`,
  `TauCeti.IsCurveOfMaximalSlope.dist_le_sub_desingularizing`,
  `TauCeti.IsCurveOfMaximalSlope.edist_and_lintegral_metricDerivative_le_of_satisfiesMetricKLOn`,
  and `TauCeti.IsCurveOfMaximalSlope.dist_le_sub_of_satisfiesMetricKLOn`: desingularized step
  length estimates along `2`-curves of maximal slope.
* `TauCeti.IsCurveOfMaximalSlope.mem_ball_and_tendsto_of_satisfiesMetricKLOn_ball` and
  `IsCurveOfMaximalSlope.lintegral_lt_top_and_tendsto_of_mapClusterPt_of_hasLocalMetricKLAt`:
  uniform ball trapping, finite trajectory length, tail estimates, and single-cluster-point
  convergence.

## References

* Ashok Vardhan Makkuva, Marco Bondaschi, Chanakya Ekbote, Adway Girish, Alliot Nagle, et al.,
  *Local to Global: Learning Dynamics and Effect of Initialization for Transformers*,
  arXiv:2406.03072 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal Interval

namespace TauCeti

/-! ### Step length estimate, finite trajectory length, and strong convergence -/

section TrajectoryConvergence

/-- Every antitone real function `H : ℝ → ℝ` on `Set.Icc a b` (`a ≤ b`) is differentiable
almost everywhere on `Set.Ioo a b`, and the lower Lebesgue integral of
`ENNReal.ofReal (-deriv H t)` over `Set.Ioc a b` is at most `ENNReal.ofReal (H a - H b)`. -/
theorem antitoneOn_ae_diff_and_lintegral {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hH : AntitoneOn H (Icc a b)) :
    (∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ H t) ∧
      ∫⁻ t in Ioc a b, ENNReal.ofReal (-deriv H t) ≤ ENNReal.ofReal (H a - H b) := by
  have hm : MonotoneOn (-H) (Icc a b) := hH.neg
  have hm_uIcc : MonotoneOn (-H) (uIcc a b) := by rwa [uIcc_of_le hab]
  have hae_diff : ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ H t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hm.ae_differentiableWithinAt_of_mem] with t ht hmem
    have hdiff_neg := (ht (Ioo_subset_Icc_self hmem)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)
    simpa using hdiff_neg.neg
  refine ⟨hae_diff, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  have hint := hm_uIcc.intervalIntegrable_deriv
  have hmem := hm_uIcc.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (by simpa [sub_nonneg] using hH (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)]
    at hmem
  have hint_on : IntegrableOn (deriv (-H)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint
  have hderiv_nn : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ deriv (-H) t := by
    rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hm.derivWithin_nonneg
  have heq : ∫⁻ t in Ioc a b, ENNReal.ofReal (-deriv H t) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv (-H) t) := by
    simp_rw [← restrict_Ioo_eq_restrict_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_diff] with t _
    rw [deriv.neg]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_on hderiv_nn,
      ← intervalIntegral.integral_of_le hab]
  exact ENNReal.ofReal_le_ofReal (by simpa using hmem.2)

/-- **Desingularized step length estimate along quadratic maximal-slope curves.** Let `u` be a
`2`-curve of maximal slope for `φ` with respect to `g` on `Set.Icc a b` (`a ≤ b`) in a
pseudometric space `X`. If `ψ` is a concave desingularizing function on `[0, η)` such that
`(φ (u t)).toReal ∈ Set.Ioo c_star (c_star + η)` on `[a, b]` and
`1 ≤ ENNReal.ofReal (deriv ψ ((φ (u t)).toReal - c_star)) * g (u t)` almost everywhere on `(a, b)`,
then `edist (u a) (u b) ≤ ∫⁻ t in Ioc a b, metricDerivative u t` and
`∫⁻ t in Ioc a b, metricDerivative u t ≤`
`ENNReal.ofReal (ψ ((φ (u a)).toReal - c_star) - ψ ((φ (u b)).toReal - c_star))`. -/
theorem IsCurveOfMaximalSlope.edist_and_lintegral_metricDerivative_le_sub_desingularizing
    {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
    {a b c_star η : ℝ} {ψ : ℝ → ℝ} (hu : IsCurveOfMaximalSlope 2 2 φ g u (Icc a b))
    (hab : a ≤ b) (hψ : IsDesingularizingOn η ψ)
    (hmem : ∀ t ∈ Icc a b, (φ (u t)).toReal ∈ Ioo c_star (c_star + η))
    (hkl : ∀ᵐ t ∂volume.restrict (Ioo a b),
      1 ≤ ENNReal.ofReal (deriv ψ ((φ (u t)).toReal - c_star)) * g (u t)) :
    edist (u a) (u b) ≤ ∫⁻ t in Ioc a b, metricDerivative u t ∧
      ∫⁻ t in Ioc a b, metricDerivative u t ≤
        ENNReal.ofReal (ψ ((φ (u a)).toReal - c_star) - ψ ((φ (u b)).toReal - c_star)) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hAC : AbsolutelyContinuousOnInterval u a b := hu.absolutelyContinuousOnInterval haI hbI
  have hedist : edist (u a) (u b) ≤ ∫⁻ t in Ioc a b, metricDerivative u t := by
    rw [← uIoc_of_le hab]
    exact hAC.edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc
  refine ⟨hedist, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  let e : ℝ → ℝ := fun t ↦ (φ (u t)).toReal - c_star
  have he_mem : ∀ t ∈ Icc a b, e t ∈ Ioo 0 η := fun t ht ↦
    ⟨sub_pos.2 (hmem t ht).1, by linarith [(hmem t ht).2]⟩
  have he_anti : AntitoneOn e (Icc a b) := fun _ hs _ ht hst ↦
    sub_le_sub_right (EReal.toReal_le_toReal (hu.antitoneOn hs ht hst)
      (hu.apply_ne_bot ht) (hu.apply_ne_top hs)) c_star
  let H : ℝ → ℝ := fun t ↦ ψ (e t)
  have hH_anti : AntitoneOn H (Icc a b) := fun s hs t ht hst ↦
    hψ.strictMonoOn.monotoneOn ⟨(he_mem t ht).1.le, (he_mem t ht).2⟩
      ⟨(he_mem s hs).1.le, (he_mem s hs).2⟩ (he_anti hs ht hst)
  obtain ⟨he_diff, -⟩ := antitoneOn_ae_diff_and_lintegral hab he_anti
  obtain ⟨hH_diff, hH_int⟩ := antitoneOn_ae_diff_and_lintegral hab hH_anti
  let w_real : ℝ → ℝ := fun r ↦ if r ∈ Ioo a b then (deriv ψ (e r))⁻¹ else 0
  have hw_anti : AntitoneOn (fun r ↦ (deriv ψ (e r))⁻¹) (Ioo a b) := fun s hs t ht hst ↦ by
    have hs' := he_mem s (Ioo_subset_Icc_self hs)
    have ht' := he_mem t (Ioo_subset_Icc_self ht)
    exact inv_anti₀ (hψ.deriv_pos hs')
      (hψ.antitoneOn_deriv ht' hs' (he_anti (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst))
  have hw_meas : Measurable w_real := by
    have hm : Measurable (-w_real) :=
      MonotoneOn.measurable_of_eq_const (c := 0) (f := -w_real)
        (fun s hs t ht hst ↦ by
          change -(if s ∈ Ioo a b then (deriv ψ (e s))⁻¹ else 0) ≤
            -(if t ∈ Ioo a b then (deriv ψ (e t))⁻¹ else 0)
          rw [ite_eq_left_iff.2 fun h ↦ absurd hs h, ite_eq_left_iff.2 fun h ↦ absurd ht h,
            neg_le_neg_iff]
          exact hw_anti hs ht hst)
        (fun x hx ↦ by
          have hx' : x ∉ Ioo a b := fun h ↦ hx.elim (not_lt.2 h.1.le) (not_lt.2 h.2.le)
          change -(if x ∈ Ioo a b then (deriv ψ (e x))⁻¹ else 0) = 0
          rw [ite_eq_right_iff.2 fun h ↦ absurd h hx', neg_zero])
    simpa using hm.neg
  let W : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (w_real r ^ 2)
  have hW_meas : AEMeasurable W (volume.restrict (Ι a b)) :=
    (ENNReal.measurable_ofReal.comp (hw_meas.pow_const 2)).aemeasurable
  have hW_fin : ∫⁻ r in Ι a b, W r ≠ ∞ := by
    rw [uIoc_of_le hab]
    have hbound : ∀ r ∈ Ioc a b, W r ≤ ENNReal.ofReal ((deriv ψ (e a))⁻¹ ^ 2) := by
      intro r hr
      by_cases hrb : r = b
      · subst hrb; simp [W, w_real]
      · have hr_oo : r ∈ Ioo a b := ⟨hr.1, lt_of_le_of_ne hr.2 hrb⟩
        have hWr : W r = ENNReal.ofReal ((deriv ψ (e r))⁻¹ ^ 2) := by
          change ENNReal.ofReal ((if r ∈ Ioo a b then (deriv ψ (e r))⁻¹ else 0) ^ 2) = _
          rw [ite_eq_left_iff.2 fun h ↦ absurd hr_oo h]
        rw [hWr]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ 2)
        · exact inv_nonneg.2 (hψ.deriv_pos (he_mem r (Ioo_subset_Icc_self hr_oo))).le
        · exact inv_anti₀ (hψ.deriv_pos (he_mem a haI))
            (hψ.antitoneOn_deriv (he_mem r (Ioo_subset_Icc_self hr_oo)) (he_mem a haI)
              (he_anti haI (Ioo_subset_Icc_self hr_oo) hr_oo.1.le))
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hbound)
    simp [Real.volume_Ioc, ENNReal.mul_ne_top]
  have haction_fin : ∫⁻ r in Ι a b, metricDerivative u r ^ (2 : ℝ) ≠ ∞ := by
    have hdiss_le := hu.apply_add_dissipation_le haI hbI hab
    intro htop
    have hdiss_top : dissipation 2 2 g u a b = ∞ := by
      rw [dissipation_def, curveAction_def, htop,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add]
    rw [hdiss_top, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hu.apply_ne_bot hbI),
      top_le_iff] at hdiss_le
    exact hu.apply_ne_top haI hdiss_le
  have hW_le_g : ∀ᵐ r ∂volume.restrict (Ioo a b), W r ≤ g (u r) ^ (2 : ℝ) := by
    filter_upwards [hkl, ae_restrict_mem measurableSet_Ioo] with r hr hr_oo
    have hd_pos : 0 < deriv ψ (e r) := hψ.deriv_pos (he_mem r (Ioo_subset_Icc_self hr_oo))
    have hinv_le : ENNReal.ofReal ((deriv ψ (e r))⁻¹) ≤ g (u r) := by
      rw [ENNReal.ofReal_inv_of_pos hd_pos, ← one_div]
      exact ENNReal.div_le_of_le_mul' hr
    have hWr : W r = ENNReal.ofReal ((deriv ψ (e r))⁻¹ ^ 2) := by
      change ENNReal.ofReal ((if r ∈ Ioo a b then (deriv ψ (e r))⁻¹ else 0) ^ 2) = _
      rw [ite_eq_left_iff.2 fun h ↦ absurd hr_oo h]
    have hpow2 : ENNReal.ofReal ((deriv ψ (e r))⁻¹) ^ (2 : ℝ) =
        ENNReal.ofReal ((deriv ψ (e r))⁻¹ ^ 2) := by
      have h1 : ENNReal.ofReal ((deriv ψ (e r))⁻¹) ^ (2 : ℝ) =
          ENNReal.ofReal ((deriv ψ (e r))⁻¹) ^ (2 : ℕ) := by
        exact_mod_cast ENNReal.rpow_natCast (ENNReal.ofReal ((deriv ψ (e r))⁻¹)) 2
      rw [h1, ENNReal.ofReal_pow (inv_nonneg.2 hd_pos.le) 2]
    rw [hWr, ← hpow2]
    exact ENNReal.rpow_le_rpow hinv_le zero_le_two
  have hwindow : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, t < s →
      (∫⁻ r in Ι t s, metricDerivative u r ^ (2 : ℝ)) / edist s t +
        (∫⁻ r in Ι t s, W r) / edist s t ≤
        ENNReal.ofReal (2 * ((e t - e s) / (s - t))) := by
    intro t ht s hs hts
    have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have hdiss_le := hu.apply_add_dissipation_le htI hsI hts.le
    have hfin_d : dissipation 2 2 g u t s ≠ ∞ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hu.apply_ne_bot hsI),
        top_le_iff] at hdiss_le
      exact hu.apply_ne_top htI hdiss_le
    have hdiss_real : (dissipation 2 2 g u t s).toReal ≤ e t - e s := by
      have h1 := hu.apply_add_dissipation_le htI hsI hts.le
      rw [← EReal.coe_toReal (hu.apply_ne_top htI) (hu.apply_ne_bot htI),
          ← EReal.coe_toReal (hu.apply_ne_top hsI) (hu.apply_ne_bot hsI),
          ← EReal.coe_ennreal_toReal hfin_d, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      dsimp only [e]; linarith
    have hdiss_enn : dissipation 2 2 g u t s ≤ ENNReal.ofReal (e t - e s) := by
      rw [← ENNReal.ofReal_toReal hfin_d]
      exact ENNReal.ofReal_le_ofReal hdiss_real
    have hW_int_le : ∫⁻ r in Ι t s, W r ≤ ∫⁻ r in Ι t s, g (u r) ^ (2 : ℝ) := by
      rw [uIoc_of_le hts.le]
      simp_rw [← restrict_Ioo_eq_restrict_Ioc]
      exact lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo ht.1.le hs.2.le) hW_le_g)
    have hsum_half : ((∫⁻ r in Ι t s, metricDerivative u r ^ (2 : ℝ)) + ∫⁻ r in Ι t s, W r) / 2 ≤
        ENNReal.ofReal (e t - e s) := by
      rw [ENNReal.add_div]
      calc (∫⁻ r in Ι t s, metricDerivative u r ^ (2 : ℝ)) / 2 + (∫⁻ r in Ι t s, W r) / 2
          ≤ (∫⁻ r in Ι t s, metricDerivative u r ^ (2 : ℝ)) / 2 +
              (∫⁻ r in Ι t s, g (u r) ^ (2 : ℝ)) / 2 := by gcongr
        _ = dissipation 2 2 g u t s := by simp [dissipation_def, curveAction_def]
        _ ≤ ENNReal.ofReal (e t - e s) := hdiss_enn
    have hsum_le : (∫⁻ r in Ι t s, metricDerivative u r ^ (2 : ℝ)) + ∫⁻ r in Ι t s, W r ≤
        ENNReal.ofReal (2 * (e t - e s)) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm]
      exact (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).1 hsum_half
    have hed : edist s t = ENNReal.ofReal (s - t) := by
      rw [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.2 hts)]
    rw [← ENNReal.add_div, hed, ← mul_div_assoc, ENNReal.ofReal_div_of_pos (sub_pos.2 hts)]
    exact ENNReal.div_le_div_right hsum_le _
  have hldt_u := ae_tendsto_setLIntegral_uIoc_div
    (hAC.aemeasurable_metricDerivative.pow_const (2 : ℝ)) haction_fin
  have hldt_W := ae_tendsto_setLIntegral_uIoc_div hW_meas hW_fin
  have hmt_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), metricDerivative u t < ∞ := by
    have h1 := ae_lt_top' hAC.aemeasurable_metricDerivative hAC.lintegral_metricDerivative_lt_top.ne
    rwa [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc] at h1
  have hae_le : ∀ᵐ t ∂volume.restrict (Ioo a b),
      metricDerivative u t ≤ ENNReal.ofReal (-deriv H t) := by
    rw [ae_restrict_iff' measurableSet_Ioo] at he_diff hH_diff hmt_ae ⊢
    filter_upwards [he_diff, hH_diff, hldt_u, hldt_W, hmt_ae] with t hde _ hlu hlW hmt ht
    have ht_uIcc : t ∈ uIcc a b := uIcc_of_le hab ▸ Ioo_subset_Icc_self ht
    have hde' := hde ht
    have hchain : deriv H t = deriv ψ (e t) * deriv e t :=
      deriv_comp t (hψ.differentiableAt (he_mem t (Ioo_subset_Icc_self ht))) hde'
    have hLHS_lim : Tendsto (fun s ↦
        (∫⁻ r in Ι t s, metricDerivative u r ^ (2 : ℝ)) / edist s t +
          (∫⁻ r in Ι t s, W r) / edist s t)
        (𝓝[>] t) (𝓝 (metricDerivative u t ^ (2 : ℝ) + W t)) :=
      ((hlu ht_uIcc).mono_left (nhdsGT_le_nhdsNE t)).add
        ((hlW ht_uIcc).mono_left (nhdsGT_le_nhdsNE t))
    have hRHS_real : Tendsto (fun s ↦ 2 * ((e t - e s) / (s - t))) (𝓝[>] t)
        (𝓝 (2 * (-deriv e t))) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hde'.hasDerivAt).mono_left (nhdsGT_le_nhdsNE t)
      refine (h1.neg.const_mul 2).congr' (Eventually.of_forall fun s ↦ ?_)
      rw [slope_def_field]; ring
    have hRHS_lim : Tendsto (fun s ↦ ENNReal.ofReal (2 * ((e t - e s) / (s - t))))
        (𝓝[>] t) (𝓝 (ENNReal.ofReal (2 * (-deriv e t)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hRHS_real
    have hineq : metricDerivative u t ^ (2 : ℝ) + W t ≤ ENNReal.ofReal (2 * (-deriv e t)) := by
      refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      exact hwindow t ht s ⟨ht.1.trans hs.1, hs.2⟩ hs.1
    set m := (metricDerivative u t).toReal
    have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
    have hmt_eq : metricDerivative u t = ENNReal.ofReal m :=
      (ENNReal.ofReal_toReal (hmt ht).ne).symm
    have hdψ_pos : 0 < deriv ψ (e t) := hψ.deriv_pos (he_mem t (Ioo_subset_Icc_self ht))
    have hWt_eq : W t = ENNReal.ofReal ((deriv ψ (e t))⁻¹ ^ 2) := by
      change ENNReal.ofReal ((if t ∈ Ioo a b then (deriv ψ (e t))⁻¹ else 0) ^ 2) = _
      rw [ite_eq_left_iff.2 fun h ↦ absurd ht h]
    have hm2_eq : metricDerivative u t ^ (2 : ℝ) = ENNReal.ofReal (m ^ 2) := by
      have h1 : ENNReal.ofReal m ^ (2 : ℝ) = ENNReal.ofReal m ^ (2 : ℕ) := by
        exact_mod_cast ENNReal.rpow_natCast (ENNReal.ofReal m) 2
      rw [hmt_eq, h1, ENNReal.ofReal_pow hm_nn 2]
    rw [hm2_eq, hWt_eq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hineq
    have hde_nonpos : deriv e t ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact he_anti.derivWithin_nonpos
    have hineq_real : m ^ 2 + (deriv ψ (e t))⁻¹ ^ 2 ≤ 2 * (-deriv e t) :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hineq
    have hamgm : 2 * (m * (deriv ψ (e t))⁻¹) ≤ m ^ 2 + (deriv ψ (e t))⁻¹ ^ 2 := by
      nlinarith [sq_nonneg (m - (deriv ψ (e t))⁻¹)]
    have hm_le : m ≤ -deriv H t := by
      have h1 : m * (deriv ψ (e t))⁻¹ ≤ -deriv e t := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hdψ_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hdψ_pos.ne', mul_one] at hmul
      linarith [hchain]
    rw [hmt_eq]
    exact ENNReal.ofReal_le_ofReal hm_le
  calc ∫⁻ t in Ioc a b, metricDerivative u t
      = ∫⁻ t in Ioo a b, metricDerivative u t := by rw [restrict_Ioo_eq_restrict_Ioc]
    _ ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (-deriv H t) := lintegral_mono_ae hae_le
    _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (-deriv H t) := by rw [restrict_Ioo_eq_restrict_Ioc]
    _ ≤ ENNReal.ofReal (H a - H b) := hH_int

/-- Real-distance form of
`TauCeti.IsCurveOfMaximalSlope.edist_and_lintegral_metricDerivative_le_sub_desingularizing`. -/
theorem IsCurveOfMaximalSlope.dist_le_sub_desingularizing {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X} {a b c_star η : ℝ} {ψ : ℝ → ℝ}
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Icc a b)) (hab : a ≤ b)
    (hψ : IsDesingularizingOn η ψ)
    (hmem : ∀ t ∈ Icc a b, (φ (u t)).toReal ∈ Ioo c_star (c_star + η))
    (hkl : ∀ᵐ t ∂volume.restrict (Ioo a b),
      1 ≤ ENNReal.ofReal (deriv ψ ((φ (u t)).toReal - c_star)) * g (u t)) :
    dist (u a) (u b) ≤ ψ ((φ (u a)).toReal - c_star) - ψ ((φ (u b)).toReal - c_star) := by
  obtain ⟨h1, h2⟩ := hu.edist_and_lintegral_metricDerivative_le_sub_desingularizing hab hψ hmem hkl
  have he_le : (φ (u b)).toReal - c_star ≤ (φ (u a)).toReal - c_star :=
    sub_le_sub_right (EReal.toReal_le_toReal (hu.antitoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
      (hu.apply_ne_bot ⟨hab, le_rfl⟩) (hu.apply_ne_top ⟨le_rfl, hab⟩)) c_star
  have hsub_nn : 0 ≤ ψ ((φ (u a)).toReal - c_star) - ψ ((φ (u b)).toReal - c_star) :=
    sub_nonneg.2 <| hψ.strictMonoOn.monotoneOn
      ⟨(sub_pos.2 (hmem b ⟨hab, le_rfl⟩).1).le, by linarith [(hmem b ⟨hab, le_rfl⟩).2]⟩
      ⟨(sub_pos.2 (hmem a ⟨le_rfl, hab⟩).1).le, by linarith [(hmem a ⟨le_rfl, hab⟩).2]⟩ he_le
  have hed := h1.trans h2
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hsub_nn] at hed

/-- Metric-$\mathrm{KL}$ specialization of the step length estimate when `u ([a, b]) ⊆ U` and `g`
dominates `descendingSlope φ` on finite-energy points of `U`. -/
theorem IsCurveOfMaximalSlope.edist_and_lintegral_metricDerivative_le_of_satisfiesMetricKLOn
    {X : Type*} [MetricSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X} {U : Set X}
    {a b c_star η : ℝ} {ψ : ℝ → ℝ} (hu : IsCurveOfMaximalSlope 2 2 φ g u (Icc a b))
    (hab : a ≤ b) (hmaps : MapsTo u (Icc a b) U)
    (hg : ∀ z ∈ U, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hkl : SatisfiesMetricKLOn φ U c_star η ψ)
    (hmem : ∀ t ∈ Icc a b, (φ (u t)).toReal ∈ Ioo c_star (c_star + η)) :
    edist (u a) (u b) ≤ ∫⁻ t in Ioc a b, metricDerivative u t ∧
      ∫⁻ t in Ioc a b, metricDerivative u t ≤
        ENNReal.ofReal (ψ ((φ (u a)).toReal - c_star) - ψ ((φ (u b)).toReal - c_star)) := by
  refine hu.edist_and_lintegral_metricDerivative_le_sub_desingularizing hab hkl.1 hmem ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  exact (hkl.2 (u t) (hmaps htI) (hu.apply_ne_top htI) (hu.apply_ne_bot htI) (hmem t htI)).trans
    (mul_le_mul_of_nonneg_left (hg (u t) (hmaps htI) (hu.apply_ne_top htI) (hu.apply_ne_bot htI))
      bot_le)

/-- Real-distance form of
`TauCeti.IsCurveOfMaximalSlope.edist_and_lintegral_metricDerivative_le_of_satisfiesMetricKLOn`. -/
theorem IsCurveOfMaximalSlope.dist_le_sub_of_satisfiesMetricKLOn
    {X : Type*} [MetricSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X} {U : Set X}
    {a b c_star η : ℝ} {ψ : ℝ → ℝ} (hu : IsCurveOfMaximalSlope 2 2 φ g u (Icc a b))
    (hab : a ≤ b) (hmaps : MapsTo u (Icc a b) U)
    (hg : ∀ z ∈ U, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hkl : SatisfiesMetricKLOn φ U c_star η ψ)
    (hmem : ∀ t ∈ Icc a b, (φ (u t)).toReal ∈ Ioo c_star (c_star + η)) :
    dist (u a) (u b) ≤ ψ ((φ (u a)).toReal - c_star) - ψ ((φ (u b)).toReal - c_star) := by
  obtain ⟨h1, h2⟩ := hu.edist_and_lintegral_metricDerivative_le_of_satisfiesMetricKLOn
    hab hmaps hg hkl hmem
  have he_le : (φ (u b)).toReal - c_star ≤ (φ (u a)).toReal - c_star :=
    sub_le_sub_right (EReal.toReal_le_toReal (hu.antitoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
      (hu.apply_ne_bot ⟨hab, le_rfl⟩) (hu.apply_ne_top ⟨le_rfl, hab⟩)) c_star
  have hsub_nn : 0 ≤ ψ ((φ (u a)).toReal - c_star) - ψ ((φ (u b)).toReal - c_star) :=
    sub_nonneg.2 <| hkl.1.strictMonoOn.monotoneOn
      ⟨(sub_pos.2 (hmem b ⟨hab, le_rfl⟩).1).le, by linarith [(hmem b ⟨hab, le_rfl⟩).2]⟩
      ⟨(sub_pos.2 (hmem a ⟨le_rfl, hab⟩).1).le, by linarith [(hmem a ⟨le_rfl, hab⟩).2]⟩ he_le
  have hed := h1.trans h2
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hsub_nn] at hed

private lemma setLIntegral_Ioi_eq_iSup_Ioc (f : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ioi t, f s = ⨆ n : ℕ, ∫⁻ s in Ioc t (t + (n : ℝ)), f s := by
  have h_union : Ioi t = ⋃ n : ℕ, Ioc t (t + (n : ℝ)) := by
    ext s; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hs ↦ ?_, fun ⟨_, hn, _⟩ ↦ hn⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (s - t)
    exact ⟨n, hs, by linarith⟩
  have h_mono : Monotone (fun n : ℕ ↦ Ioc t (t + (n : ℝ))) := fun _ _ hmn ↦
    Ioc_subset_Ioc_right (by gcongr)
  rw [h_union]
  exact setLIntegral_iUnion_of_directed f h_mono.directed_le

private lemma length_bound_with_plateau {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X} {a b c_star η : ℝ} {ψ : ℝ → ℝ}
    (hφ : LowerSemicontinuous φ) (hab : a ≤ b)
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Icc a b))
    (hψ : IsDesingularizingOn η ψ)
    (hge : ∀ t ∈ Icc a b, (c_star : EReal) ≤ φ (u t))
    (hlt_a : (φ (u a)).toReal < c_star + η)
    (hstep_pos : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (∀ τ ∈ Icc s t, (φ (u τ)).toReal ∈ Ioo c_star (c_star + η)) →
      ∫⁻ τ in Ioc s t, metricDerivative u τ ≤
        ENNReal.ofReal (ψ ((φ (u s)).toReal - c_star) - ψ ((φ (u t)).toReal - c_star))) :
    ∫⁻ t in Ioc a b, metricDerivative u t ≤
      ENNReal.ofReal (ψ (max ((φ (u a)).toReal - c_star) 0)) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hAC : AbsolutelyContinuousOnInterval u a b := hu.absolutelyContinuousOnInterval haI hbI
  have he_nn : ∀ t ∈ Icc a b, 0 ≤ (φ (u t)).toReal - c_star := fun t ht ↦ by
    have h1 := EReal.toReal_le_toReal (hge t ht) (EReal.coe_ne_bot c_star) (hu.apply_ne_top ht)
    simpa using h1
  have he_lt_η : ∀ t ∈ Icc a b, (φ (u t)).toReal < c_star + η := fun t ht ↦
    (EReal.toReal_le_toReal (hu.antitoneOn haI ht ht.1)
      (hu.apply_ne_bot ht) (hu.apply_ne_top haI)).trans_lt hlt_a
  by_cases hgt_b : c_star < (φ (u b)).toReal
  · have hmem_all : ∀ t ∈ Icc a b, (φ (u t)).toReal ∈ Ioo c_star (c_star + η) := fun t ht ↦
      ⟨hgt_b.trans_le (EReal.toReal_le_toReal (hu.antitoneOn ht hbI ht.2)
        (hu.apply_ne_bot hbI) (hu.apply_ne_top ht)), he_lt_η t ht⟩
    refine (hstep_pos a b le_rfl hab le_rfl hmem_all).trans (ENNReal.ofReal_le_ofReal ?_)
    have hψb_nn : 0 ≤ ψ ((φ (u b)).toReal - c_star) :=
      hψ.nonneg ⟨(sub_pos.2 hgt_b).le, by linarith [he_lt_η b hbI]⟩
    rw [max_eq_left (he_nn a haI)]
    linarith
  · let Z : Set ℝ := Icc a b ∩ (fun s ↦ φ (u s)) ⁻¹' Iic (c_star : EReal)
    have hZ_iff : ∀ s, s ∈ Z ↔ s ∈ Icc a b ∧ (φ (u s)).toReal ≤ c_star := fun s ↦ by
      simp only [Z, mem_inter_iff, mem_preimage, mem_Iic]
      refine ⟨fun ⟨hs, hle⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hle⟩ ↦ ⟨hs, ?_⟩⟩
      · have h1 := EReal.toReal_le_toReal hle (hu.apply_ne_bot hs) (EReal.coe_ne_top c_star)
        simpa using h1
      · rw [← EReal.coe_toReal (hu.apply_ne_top hs) (hu.apply_ne_bot hs), EReal.coe_le_coe_iff]
        exact hle
    have hbZ : b ∈ Z := (hZ_iff b).2 ⟨hbI, le_of_not_gt hgt_b⟩
    have hZ_ne : Z.Nonempty := ⟨b, hbZ⟩
    have hZ_bdd : BddBelow Z := ⟨a, fun _ hs ↦ hs.1.1⟩
    let t₁ := sInf Z
    have ht₁_ge_a : a ≤ t₁ := le_csInf hZ_ne fun _ hs ↦ hs.1.1
    have ht₁_le_b : t₁ ≤ b := csInf_le hZ_bdd hbZ
    have ht₁I : t₁ ∈ Icc a b := ⟨ht₁_ge_a, ht₁_le_b⟩
    have hZ_closed : IsClosed Z := by
      have hcont_u : ContinuousOn u (Icc a b) := by
        simpa [uIcc_of_le hab] using hAC.continuousOn'
      have hlsc_sub : LowerSemicontinuous (fun x : Icc a b ↦ φ (u x)) :=
        hφ.comp (continuousOn_iff_continuous_domRestrict.1 hcont_u)
      obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.1 (hlsc_sub.isClosed_preimage c_star)
      have heq : Z = Icc a b ∩ F := by
        ext s; constructor
        · rintro ⟨hs, hle⟩
          exact ⟨hs, (Set.ext_iff.1 hF_eq ⟨s, hs⟩).2 hle⟩
        · rintro ⟨hs, hF⟩
          exact ⟨hs, (Set.ext_iff.1 hF_eq ⟨s, hs⟩).1 hF⟩
      rw [heq]
      exact isClosed_Icc.inter hF_closed
    have ht₁Z : (φ (u t₁)).toReal ≤ c_star :=
      ((hZ_iff t₁).1 (hZ_closed.csInf_mem hZ_ne hZ_bdd)).2
    have hzero_tail : ∫⁻ t in Ioc t₁ b, metricDerivative u t = 0 := by
      rcases ht₁_le_b.eq_or_lt with h_eq_tb | _
      · rw [h_eq_tb]; simp
      have hdiss_tb := hu.apply_add_dissipation_le ht₁I hbI ht₁_le_b
      have hφ_t₁ : φ (u t₁) = (c_star : EReal) :=
        le_antisymm (by rw [← EReal.coe_toReal (hu.apply_ne_top ht₁I) (hu.apply_ne_bot ht₁I),
          EReal.coe_le_coe_iff]; exact ht₁Z) (hge t₁ ht₁I)
      have hφ_b : φ (u b) = (c_star : EReal) := le_antisymm hbZ.2 (hge b hbI)
      rw [hφ_t₁, hφ_b] at hdiss_tb
      have hdiss0 : dissipation 2 2 g u t₁ b = 0 := by
        by_contra hne0
        rcases eq_or_ne (dissipation 2 2 g u t₁ b) ⊤ with htop | hfin_d
        · rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hdiss_tb
          exact EReal.coe_ne_top _ (top_le_iff.1 hdiss_tb)
        · rw [← EReal.coe_ennreal_toReal hfin_d, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdiss_tb
          linarith [ENNReal.toReal_pos hne0 hfin_d]
      have hact0 : curveAction 2 u t₁ b = 0 := by
        have hle : curveAction 2 u t₁ b / ENNReal.ofReal 2 ≤ dissipation 2 2 g u t₁ b := by
          rw [dissipation_def]; exact le_self_add
        rw [hdiss0, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at hle
        exact hle.resolve_right ENNReal.ofReal_ne_top
      have h_holder : (∫⁻ t in Ι t₁ b, metricDerivative u t) ^ (2 : ℝ) ≤
          (volume.restrict (Ι t₁ b)) univ ^ ((2 : ℝ) - 1) * curveAction 2 u t₁ b := by
        rw [curveAction_def]
        exact rpow_lintegral_le_measure_univ_rpow_mul one_le_two
      rw [hact0, mul_zero, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at h_holder
      have h0 := (h_holder.resolve_right (by norm_num)).1
      rwa [uIoc_of_le ht₁_le_b] at h0
    have hhead : ∫⁻ t in Ioc a t₁, metricDerivative u t ≤
        ENNReal.ofReal (ψ (max ((φ (u a)).toReal - c_star) 0)) := by
      rcases ht₁_ge_a.eq_or_lt with h_eq_at₁ | hlt_at₁
      · rw [← h_eq_at₁]; simp
      let s_seq : ℕ → ℝ := fun n ↦ t₁ - (t₁ - a) / ((n : ℝ) + 2)
      have hs_mem : ∀ n, s_seq n ∈ Ioo a t₁ := fun n ↦ by
        have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hdiv_pos : 0 < (t₁ - a) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hlt_at₁) (by linarith)
        have hdiv_lt : (t₁ - a) / ((n : ℝ) + 2) < t₁ - a := div_lt_self (sub_pos.2 hlt_at₁) hden
        exact ⟨by dsimp [s_seq]; linarith, by dsimp [s_seq]; linarith⟩
      have hs_mono : Monotone s_seq := fun _ _ hmn ↦ by dsimp only [s_seq]; gcongr
      have hunion : Ioo a t₁ = ⋃ n : ℕ, Ioc a (s_seq n) := by
        ext r; simp only [mem_Ioo, mem_iUnion, mem_Ioc]
        refine ⟨fun hr ↦ ?_, fun ⟨n, hra, hrs⟩ ↦ ⟨hra, hrs.trans_lt (hs_mem n).2⟩⟩
        obtain ⟨n, hn⟩ := exists_nat_gt ((t₁ - a) / (t₁ - r))
        refine ⟨n, hr.1, ?_⟩
        have htr : 0 < t₁ - r := sub_pos.2 hr.2
        have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hlt' : (t₁ - a) / (t₁ - r) < (n : ℝ) + 2 := by linarith
        have hdiv_le : (t₁ - a) / ((n : ℝ) + 2) ≤ t₁ - r := by
          rw [div_le_iff₀ hden]; nlinarith [(div_lt_iff₀ htr).1 hlt']
        dsimp [s_seq]; linarith
      rw [← restrict_Ioo_eq_restrict_Ioc, hunion,
        setLIntegral_iUnion_of_directed (metricDerivative u) (fun m n ↦ ⟨max m n,
          Ioc_subset_Ioc_right (hs_mono (le_max_left _ _)),
          Ioc_subset_Ioc_right (hs_mono (le_max_right _ _))⟩)]
      refine iSup_le fun n ↦ ?_
      have hsn_lt : s_seq n < t₁ := (hs_mem n).2
      have hsn_gt_c : c_star < (φ (u (s_seq n))).toReal := by
        by_contra hle
        exact hsn_lt.not_ge (csInf_le hZ_bdd ((hZ_iff (s_seq n)).2
          ⟨⟨(hs_mem n).1.le, hsn_lt.le.trans ht₁_le_b⟩, not_lt.1 hle⟩))
      have hmem_n : ∀ τ ∈ Icc a (s_seq n), (φ (u τ)).toReal ∈ Ioo c_star (c_star + η) := by
        intro τ hτ
        have hτI : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans (hsn_lt.le.trans ht₁_le_b)⟩
        have h1 := EReal.toReal_le_toReal
          (hu.antitoneOn hτI ⟨(hs_mem n).1.le, hsn_lt.le.trans ht₁_le_b⟩ hτ.2)
          (hu.apply_ne_bot ⟨(hs_mem n).1.le, hsn_lt.le.trans ht₁_le_b⟩) (hu.apply_ne_top hτI)
        exact ⟨hsn_gt_c.trans_le h1, he_lt_η τ hτI⟩
      have hstep_n := hstep_pos a (s_seq n) le_rfl (hs_mem n).1.le (hsn_lt.le.trans ht₁_le_b) hmem_n
      refine hstep_n.trans (ENNReal.ofReal_le_ofReal ?_)
      have hψs_nn : 0 ≤ ψ ((φ (u (s_seq n))).toReal - c_star) :=
        hψ.nonneg ⟨(sub_pos.2 hsn_gt_c).le,
          by linarith [he_lt_η (s_seq n) ⟨(hs_mem n).1.le, hsn_lt.le.trans ht₁_le_b⟩]⟩
      rw [max_eq_left (he_nn a haI)]
      linarith
    have hsplit_ab : ∫⁻ t in Ioc a b, metricDerivative u t =
        (∫⁻ t in Ioc a t₁, metricDerivative u t) + ∫⁻ t in Ioc t₁ b, metricDerivative u t := by
      rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc ht₁_ge_a ht₁_le_b]
    rw [hsplit_ab, hzero_tail, add_zero]
    exact hhead

private lemma finite_length_cauchy {X : Type*} [MetricSpace X] [CompleteSpace X]
    {u : ℝ → X} {t₀ : ℝ}
    (hAC : ∀ s t, t₀ ≤ s → s ≤ t → AbsolutelyContinuousOnInterval u s t)
    (hfin : ∫⁻ t in Ioi t₀, metricDerivative u t < ⊤) :
    (∃! x_inf : X, Tendsto u atTop (𝓝 x_inf)) ∧
      ∀ x_inf, Tendsto u atTop (𝓝 x_inf) →
        ∀ t ≥ t₀, dist (u t) x_inf ≤ (∫⁻ s in Ioi t, metricDerivative u s).toReal := by
  have h_split : ∀ T ≥ t₀,
      (∫⁻ s in Ioc t₀ T, metricDerivative u s) + (∫⁻ s in Ioi T, metricDerivative u s) =
        ∫⁻ s in Ioi t₀, metricDerivative u s := by
    intro T hT
    rw [← lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), Ioc_union_Ioi_eq_Ioi hT]
  have h_tendsto_init :
      Tendsto (fun n : ℕ ↦ ∫⁻ s in Ioc t₀ (t₀ + (n : ℝ)), metricDerivative u s) atTop
        (𝓝 (∫⁻ s in Ioi t₀, metricDerivative u s)) := by
    rw [setLIntegral_Ioi_eq_iSup_Ioc]
    exact tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono_set (Ioc_subset_Ioc_right (by gcongr))
  have hcauchy : Cauchy (map u atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hlim_sub : Tendsto (fun n : ℕ ↦ ∫⁻ s in Ioi (t₀ + (n : ℝ)), metricDerivative u s)
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ∫⁻ s in Ioi (t₀ + (n : ℝ)), metricDerivative u s) =
          fun n : ℕ ↦ (∫⁻ s in Ioi t₀, metricDerivative u s) -
            (∫⁻ s in Ioc t₀ (t₀ + (n : ℝ)), metricDerivative u s) := by
        ext n
        have hle : t₀ ≤ t₀ + (n : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hs := h_split (t₀ + (n : ℝ)) hle
        have hfin_init : ∫⁻ s in Ioc t₀ (t₀ + (n : ℝ)), metricDerivative u s ≠ ⊤ :=
          ((lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hfin).ne
        exact (ENNReal.sub_eq_of_eq_add_rev hfin_init hs.symm).symm
      rw [heq, ← tsub_self (∫⁻ s in Ioi t₀, metricDerivative u s)]
      exact ENNReal.Tendsto.sub tendsto_const_nhds h_tendsto_init (Or.inl hfin.ne)
    obtain ⟨N, hN⟩ := (hlim_sub.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    refine ⟨u '' Ici (t₀ + (N : ℝ)), image_mem_map (Ici_mem_atTop _), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm]; exact this t ht s hs (le_of_not_ge hst)
    have ht₀s : t₀ ≤ s := (le_add_of_nonneg_right (Nat.cast_nonneg N)).trans hs
    have hed : edist (u s) (u t) ≤ ∫⁻ r in Ioi (t₀ + (N : ℝ)), metricDerivative u r := by
      calc edist (u s) (u t)
          ≤ ∫⁻ r in Ι s t, metricDerivative u r :=
            (hAC s t ht₀s hst).edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc
        _ = ∫⁻ r in Ioc s t, metricDerivative u r := by rw [uIoc_of_le hst]
        _ ≤ ∫⁻ r in Ioi (t₀ + (N : ℝ)), metricDerivative u r :=
            lintegral_mono_set fun _ hr ↦ lt_of_le_of_lt hs hr.1
    have hlt : edist (u s) (u t) < ENNReal.ofReal ε := hed.trans_lt hN
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  obtain ⟨x_inf, hx_inf⟩ := cauchy_iff_exists_le_nhds.1 hcauchy
  refine ⟨⟨x_inf, hx_inf, fun _ hy ↦ tendsto_nhds_unique hy hx_inf⟩, fun y hy t ht ↦ ?_⟩
  have hfin_tail : ∫⁻ s in Ioi t, metricDerivative u s ≠ ⊤ :=
    ((lintegral_mono_set (Ioi_subset_Ioi ht)).trans_lt hfin).ne
  have hdist_lim : Tendsto (fun s ↦ dist (u t) (u s)) atTop (𝓝 (dist (u t) y)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hy
  refine le_of_tendsto hdist_lim ?_
  filter_upwards [eventually_ge_atTop t] with s hts
  have hed : edist (u t) (u s) ≤ ∫⁻ r in Ioi t, metricDerivative u r := by
    calc edist (u t) (u s)
        ≤ ∫⁻ r in Ι t s, metricDerivative u r :=
          (hAC t s ht hts).edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc
      _ = ∫⁻ r in Ioc t s, metricDerivative u r := by rw [uIoc_of_le hts]
      _ ≤ ∫⁻ r in Ioi t, metricDerivative u r := lintegral_mono_set Ioc_subset_Ioi_self
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_le_iff_le_toReal hfin_tail).1 hed

/-- **Kurdyka--Łojasiewicz uniform ball trapping, finite trajectory length, and strong
convergence.** Let `u` be a `2`-curve of maximal slope on `[t₀, +∞)` for a lower semicontinuous
energy `φ : X → EReal` with slope `g` dominating `descendingSlope φ` on finite-energy points of a
complete metric space `X`. If `φ` satisfies `SatisfiesMetricKLOn` on `Metric.ball x_star r`
at level `c_star`, `φ (u t) ≥ c_star` for `t ≥ t₀`, `(φ (u t₀)).toReal < c_star + η`, and
`dist (u t₀) x_star + ψ (max ((φ (u t₀)).toReal - c_star) 0) < r`, then `u t ∈ Metric.ball x_star r`
for all `t ≥ t₀`,
`∫⁻ t in Ioi t₀, metricDerivative u t ≤ ENNReal.ofReal (ψ (max ((φ (u t₀)).toReal - c_star) 0))`,
and `u t` converges as `t → +∞` to a unique limit `x_inf ∈ Metric.ball x_star r` satisfying
`φ x_inf ≤ liminf (fun t ↦ φ (u t)) atTop` and explicit tail bounds for every `t ≥ t₀`. -/
theorem IsCurveOfMaximalSlope.mem_ball_and_tendsto_of_satisfiesMetricKLOn_ball
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
    {x_star : X} {t₀ r c_star η : ℝ} {ψ : ℝ → ℝ}
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici t₀))
    (hφ : LowerSemicontinuous φ)
    (hg : ∀ z, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hkl : SatisfiesMetricKLOn φ (Metric.ball x_star r) c_star η ψ)
    (hge : ∀ t ≥ t₀, (c_star : EReal) ≤ φ (u t))
    (hlt₀ : (φ (u t₀)).toReal < c_star + η)
    (hrho : dist (u t₀) x_star + ψ (max ((φ (u t₀)).toReal - c_star) 0) < r) :
    (∀ t ≥ t₀, u t ∈ Metric.ball x_star r) ∧
      ∫⁻ t in Ioi t₀, metricDerivative u t ≤
        ENNReal.ofReal (ψ (max ((φ (u t₀)).toReal - c_star) 0)) ∧
      (∃! x_inf : X, Tendsto u atTop (𝓝 x_inf)) ∧
      ∀ x_inf : X, Tendsto u atTop (𝓝 x_inf) →
        x_inf ∈ Metric.ball x_star r ∧
        φ x_inf ≤ liminf (fun t ↦ φ (u t)) atTop ∧
        ∀ t ≥ t₀,
          dist (u t) x_inf ≤ (∫⁻ s in Ioi t, metricDerivative u s).toReal ∧
          ∫⁻ s in Ioi t, metricDerivative u s ≤
            ENNReal.ofReal (ψ (max ((φ (u t)).toReal - c_star) 0)) := by
  have hψ := hkl.1
  set B := ψ (max ((φ (u t₀)).toReal - c_star) 0)
  have hmax₀_mem : max ((φ (u t₀)).toReal - c_star) 0 ∈ Ico 0 η :=
    ⟨le_max_right _ _, max_lt (by linarith) hψ.eta_pos⟩
  have hB_nn : 0 ≤ B := hψ.nonneg hmax₀_mem
  have hAC_pair : ∀ s t, t₀ ≤ s → s ≤ t → AbsolutelyContinuousOnInterval u s t := fun _ _ hs hst ↦
    hu.absolutelyContinuousOnInterval hs (hs.trans hst)
  have hlen_on_ball : ∀ a b, t₀ ≤ a → a ≤ b →
      (∀ τ ∈ Icc a b, u τ ∈ Metric.ball x_star r) →
      ∫⁻ τ in Ioc a b, metricDerivative u τ ≤
        ENNReal.ofReal (ψ (max ((φ (u a)).toReal - c_star) 0)) := by
    intro a b ha hab hmaps
    have hlt_a : (φ (u a)).toReal < c_star + η :=
      (EReal.toReal_le_toReal (hu.antitoneOn (le_rfl : t₀ ∈ Ici t₀) ha ha)
        (hu.apply_ne_bot ha) (hu.apply_ne_top (le_rfl : t₀ ∈ Ici t₀))).trans_lt hlt₀
    refine length_bound_with_plateau hφ hab
      (hu.mono fun _ (hτ : _ ∈ Icc a b) ↦ (ha.trans hτ.1 : _ ∈ Ici t₀)) hψ
      (fun τ hτ ↦ hge τ (ha.trans hτ.1)) hlt_a ?_
    intro s t has hst htb hmem_st
    exact ((hu.mono fun _ (hτ : _ ∈ Icc s t) ↦
      (ha.trans (has.trans hτ.1) : _ ∈ Ici t₀))
        |>.edist_and_lintegral_metricDerivative_le_of_satisfiesMetricKLOn
      hst (fun _ hτ ↦ hmaps _ ⟨has.trans hτ.1, hτ.2.trans htb⟩)
      (fun z _ ↦ hg z) hkl hmem_st).2
  -- Bootstrap trapping on [t₀, +∞):
  let A : Set ℝ := {T | t₀ ≤ T ∧ ∀ s ∈ Icc t₀ T, u s ∈ Metric.ball x_star r}
  have ht₀_ball : u t₀ ∈ Metric.ball x_star r := by rw [Metric.mem_ball]; linarith
  have ht₀A : t₀ ∈ A := ⟨le_rfl, fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; exact ht₀_ball⟩
  have hA_ne : A.Nonempty := ⟨t₀, ht₀A⟩
  have hdist_le : ∀ T ∈ A, dist (u T) x_star ≤ dist (u t₀) x_star + B := by
    intro T hT
    have hed : edist (u t₀) (u T) ≤ ENNReal.ofReal B := by
      calc edist (u t₀) (u T)
          ≤ ∫⁻ s in Ι t₀ T, metricDerivative u s :=
            (hAC_pair t₀ T le_rfl hT.1).edist_le_lintegral_metricDerivative
              left_mem_uIcc right_mem_uIcc
        _ = ∫⁻ s in Ioc t₀ T, metricDerivative u s := by rw [uIoc_of_le hT.1]
        _ ≤ ENNReal.ofReal B := hlen_on_ball t₀ T le_rfl hT.1 hT.2
    rw [edist_dist] at hed
    have hd : dist (u t₀) (u T) ≤ B := (ENNReal.ofReal_le_ofReal_iff hB_nn).1 hed
    calc dist (u T) x_star ≤ dist (u T) (u t₀) + dist (u t₀) x_star := dist_triangle _ _ _
      _ = dist (u t₀) (u T) + dist (u t₀) x_star := by rw [dist_comm (u T)]
      _ ≤ dist (u t₀) x_star + B := by linarith
  have htrap : ∀ t ≥ t₀, u t ∈ Metric.ball x_star r := by
    intro t ht
    by_contra hnot
    have hbdd : BddAbove A := ⟨t, fun T hT ↦ by
      by_contra hgt
      exact hnot (hT.2 t ⟨ht, (lt_of_not_ge hgt).le⟩)⟩
    let T_star := sSup A
    have hT_ge : t₀ ≤ T_star := le_csSup hbdd ht₀A
    have hcont : ContinuousOn u (Icc t₀ (T_star + 1)) := by
      simpa [uIcc_of_le (by linarith : t₀ ≤ T_star + 1)] using
        (hAC_pair t₀ (T_star + 1) le_rfl (by linarith)).continuousOn'
    have hT_star_A : T_star ∈ A := by
      refine ⟨hT_ge, fun s hs ↦ ?_⟩
      rcases lt_or_eq_of_le hs.2 with hslt | rfl
      · obtain ⟨T, hTA, hsT⟩ := exists_lt_of_lt_csSup hA_ne hslt
        exact hTA.2 s ⟨hs.1, hsT.le⟩
      · have hdist_Tstar : dist (u T_star) x_star ≤ dist (u t₀) x_star + B := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have hcont_at : ContinuousWithinAt (fun τ ↦ dist (u τ) x_star)
              (Icc t₀ (T_star + 1)) T_star :=
            (continuous_id.dist continuous_const).continuousAt.comp_continuousWithinAt
              (hcont T_star ⟨hT_ge, by linarith⟩)
          rw [Metric.continuousWithinAt_iff] at hcont_at
          obtain ⟨δ, hδ, hclose⟩ := hcont_at ε hε
          obtain ⟨T, hTA, hT_gt⟩ := exists_lt_of_lt_csSup hA_ne (sub_lt_self T_star hδ)
          have hT_le : T ≤ T_star := le_csSup hbdd hTA
          have h1 := hclose ⟨hTA.1, by linarith⟩
            (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hT_le)]; linarith)
          rw [Real.dist_eq] at h1
          linarith [abs_lt.1 h1, hdist_le T hTA]
        rw [Metric.mem_ball]; linarith
    have hcont_at : ContinuousWithinAt u (Icc t₀ (T_star + 1)) T_star :=
      hcont T_star ⟨hT_ge, by linarith⟩
    have hball_nhds : Metric.ball x_star r ∈ 𝓝 (u T_star) :=
      Metric.isOpen_ball.mem_nhds (hT_star_A.2 T_star ⟨hT_ge, le_rfl⟩)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 (hcont_at hball_nhds)
    let δ' := min (δ / 2) 1
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) zero_lt_one
    have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
    have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have h_ext : T_star + δ' ∈ A := by
      refine ⟨by linarith, fun s hs ↦ ?_⟩
      rcases le_or_gt s T_star with hs_le | hs_gt
      · exact hT_star_A.2 s ⟨hs.1, hs_le⟩
      · apply hδ_sub
        refine ⟨?_, ⟨hs.1, by linarith [hs.2]⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs_gt)]
        linarith [hs.2]
    exact (le_csSup hbdd h_ext).not_gt (by linarith)
  have htail_len : ∀ t ≥ t₀, ∫⁻ s in Ioi t, metricDerivative u s ≤
      ENNReal.ofReal (ψ (max ((φ (u t)).toReal - c_star) 0)) := by
    intro t ht
    rw [setLIntegral_Ioi_eq_iSup_Ioc]
    refine iSup_le fun n ↦ ?_
    have hle_n : t ≤ t + (n : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact hlen_on_ball t (t + (n : ℝ)) ht hle_n fun τ hτ ↦ htrap τ (ht.trans hτ.1)
  have htot_len : ∫⁻ t in Ioi t₀, metricDerivative u t ≤ ENNReal.ofReal B := htail_len t₀ le_rfl
  have hfin_len : ∫⁻ t in Ioi t₀, metricDerivative u t < ⊤ :=
    htot_len.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hex_uniq, hdist_tail⟩ := finite_length_cauchy hAC_pair hfin_len
  refine ⟨htrap, htot_len, hex_uniq, fun x_inf hx_inf ↦ ?_⟩
  have hx_ball : x_inf ∈ Metric.ball x_star r := by
    have hd₀ := hdist_tail x_inf hx_inf t₀ le_rfl
    have hlen_toReal : (∫⁻ s in Ioi t₀, metricDerivative u s).toReal ≤ B := by
      rw [← ENNReal.toReal_ofReal hB_nn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_len
    rw [Metric.mem_ball]
    calc dist x_inf x_star ≤ dist x_inf (u t₀) + dist (u t₀) x_star := dist_triangle _ _ _
      _ = dist (u t₀) x_inf + dist (u t₀) x_star := by rw [dist_comm x_inf]
      _ ≤ B + dist (u t₀) x_star := by linarith
      _ < r := by linarith [hrho]
  have hφ_liminf : φ x_inf ≤ liminf (fun t ↦ φ (u t)) atTop := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hopen : {z : X | c < φ z} ∈ 𝓝 x_inf := (hφ.isOpen_preimage c).mem_nhds hc
    exact le_liminf_of_le (by isBoundedDefault) ((hx_inf.eventually hopen).mono fun _ hy ↦ hy.le)
  exact ⟨hx_ball, hφ_liminf, fun t ht ↦ ⟨hdist_tail x_inf hx_inf t ht, htail_len t ht⟩⟩

/-- **Convergence from a single local $\mathrm{KL}$ cluster point.** If `x_star` is an asymptotic
cluster point of a `2`-curve of maximal slope `u` on `[t₀, +∞)` (`MapClusterPt x_star atTop u`),
`φ (u t) → φ x_star` as `t → +∞`, and `φ` satisfies `HasLocalMetricKLAt φ x_star`, then the total
metric length `∫⁻ t in Ioi t₀, metricDerivative u t` is finite and `u t → x_star` as `t → +∞`. -/
theorem IsCurveOfMaximalSlope.lintegral_lt_top_and_tendsto_of_mapClusterPt_of_hasLocalMetricKLAt
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
    {x_star : X} {t₀ : ℝ}
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici t₀))
    (hφ : LowerSemicontinuous φ)
    (hg : ∀ z, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hclus : MapClusterPt x_star atTop u)
    (hlim_φ : Tendsto (fun t ↦ φ (u t)) atTop (𝓝 (φ x_star)))
    (hkl : HasLocalMetricKLAt φ x_star) :
    ∫⁻ t in Ioi t₀, metricDerivative u t < ⊤ ∧ Tendsto u atTop (𝓝 x_star) := by
  obtain ⟨hx_top, hx_bot, U, hU_nhds, η, ψ, hψ_kl⟩ := hkl
  have hψ := hψ_kl.1
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
  have hball_kl : SatisfiesMetricKLOn φ (Metric.ball x_star r) (φ x_star).toReal η ψ :=
    hψ_kl.mono_set hr_sub
  set c_star := (φ x_star).toReal
  have hφ_eq : φ x_star = (c_star : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  have hge_all : ∀ t ≥ t₀, (c_star : EReal) ≤ φ (u t) := by
    intro t ht
    rw [← hφ_eq]
    refine le_of_tendsto hlim_φ ?_
    filter_upwards [eventually_ge_atTop t] with s hts
    exact hu.antitoneOn ht (ht.trans hts) hts
  have hlim_real : Tendsto (fun t ↦ (φ (u t)).toReal) atTop (𝓝 c_star) :=
    (EReal.tendsto_toReal hx_top hx_bot).comp hlim_φ
  have hcont0 : ContinuousWithinAt ψ (Ico 0 η) 0 := hψ.continuousOn 0 ⟨le_rfl, hψ.eta_pos⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1 hcont0 (r / 2) (half_pos hr_pos)
  let δ := min (δ₁ / 2) (η / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hψ.eta_pos)
  have hδ_lt_η : δ < η := (min_le_right _ _).trans_lt (half_lt_self hψ.eta_pos)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hev_φ : ∀ᶠ t in atTop, (φ (u t)).toReal < c_star + δ :=
    hlim_real.eventually (gt_mem_nhds (lt_add_of_pos_right c_star hδ_pos))
  have hfreq_ball : ∃ᶠ t in atTop, u t ∈ Metric.ball x_star (r / 2) :=
    hclus.frequently (Metric.ball_mem_nhds x_star (half_pos hr_pos))
  obtain ⟨t₁, ht₁_ball, ht₁_ge, ht₁_φ⟩ :=
    (hfreq_ball.and_eventually ((eventually_ge_atTop t₀).and hev_φ)).exists
  have hmax_mem : max ((φ (u t₁)).toReal - c_star) 0 ∈ Ico 0 δ :=
    ⟨le_max_right _ _, max_lt (by linarith) hδ_pos⟩
  have hψ_lt : ψ (max ((φ (u t₁)).toReal - c_star) 0) < r / 2 := by
    have h1 := hδ₁ ⟨hmax_mem.1, hmax_mem.2.trans hδ_lt_η⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hmax_mem.1]; exact hmax_mem.2.trans hδ_lt_δ₁)
    rwa [hψ.map_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (hψ.nonneg ⟨hmax_mem.1, hmax_mem.2.trans hδ_lt_η⟩)] at h1
  have hrho₁ : dist (u t₁) x_star + ψ (max ((φ (u t₁)).toReal - c_star) 0) < r := by
    rw [Metric.mem_ball] at ht₁_ball; linarith
  have hu₁ : IsCurveOfMaximalSlope 2 2 φ g u (Ici t₁) := hu.mono (Ici_subset_Ici.2 ht₁_ge)
  obtain ⟨-, hlen_tail, ⟨x_inf, hx_inf, -⟩, -⟩ :=
    hu₁.mem_ball_and_tendsto_of_satisfiesMetricKLOn_ball hφ hg hball_kl
      (fun t ht ↦ hge_all t (ht₁_ge.trans ht)) (by linarith) hrho₁
  have hc : ClusterPt x_star (map u atTop) := hclus
  have heq_star : x_inf = x_star := (eq_of_nhds_neBot (hc.mono hx_inf)).symm
  subst heq_star
  have hAC₀₁ := hu.absolutelyContinuousOnInterval (le_rfl : t₀ ∈ Ici t₀) ht₁_ge
  have hhead_lt : ∫⁻ t in Ioc t₀ t₁, metricDerivative u t < ⊤ := by
    simpa [uIoc_of_le ht₁_ge] using hAC₀₁.lintegral_metricDerivative_lt_top
  have hsplit : ∫⁻ t in Ioi t₀, metricDerivative u t =
      (∫⁻ t in Ioc t₀ t₁, metricDerivative u t) + ∫⁻ t in Ioi t₁, metricDerivative u t := by
    rw [← lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), Ioc_union_Ioi_eq_Ioi ht₁_ge]
  rw [hsplit]
  exact ⟨ENNReal.add_lt_top.2 ⟨hhead_lt, hlen_tail.trans_lt ENNReal.ofReal_lt_top⟩, hx_inf⟩

end TrajectoryConvergence

end TauCeti

end

end
