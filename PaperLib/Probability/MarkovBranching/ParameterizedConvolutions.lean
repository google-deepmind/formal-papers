module

public import PaperLib.Probability.MarkovBranching.ConvolutionAsymptotics

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameterized Laplace and Stable-Regime Convolution Limits

This module establishes parameterized Laplace-type and stable-regime convolution limits
$\int_0^t r(t - u) h(t, u)\,\mathrm{d}u$ for Borel measurable regularly varying intensities $r$
and non-increasing kernels $h(t, \cdot)$.

## Main declarations

- `Asymptotics.tendsto_convolution_div_of_ge_one`
- `Asymptotics.tendsto_convolution_div_of_lt_one`
- `Asymptotics.tendsto_convolution_stable_regime`

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

private lemma antitoneOn_extend_measurable {q : ℝ → ℝ}
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u) :
    ∃ q' : ℝ → ℝ, Measurable q' ∧ LocallyIntegrableOn q' (Ici 0) volume ∧
      AntitoneOn q' (Ici 0) ∧ (∀ u ≥ 0, 0 ≤ q' u) ∧ (∀ u ≥ 0, q' u = q u) := by
  let q' : ℝ → ℝ := fun u ↦ if 0 ≤ u then q u else q 0
  have h_anti : Antitone q' := fun x y hxy ↦ by
    dsimp only [q']
    split_ifs with hy hx hx
    · exact hq_anti hx hy hxy
    · exact hq_anti le_rfl hy hy
    · exact absurd (hx.trans hxy) hy
    · exact le_rfl
  have h_meas : Measurable q' := h_anti.measurable
  have h_nn : ∀ u, 0 ≤ q' u := fun u ↦ by
    dsimp only [q']; split_ifs with hu
    · exact hq_nn u hu
    · exact hq_nn 0 le_rfl
  have h_eq : ∀ u ≥ 0, q' u = q u := fun u hu ↦ ite_eq_left hu
  have h_int : LocallyIntegrable q' volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    refine (integrableOn_const (C := q 0) (hs := hK.measure_lt_top.ne)).mono'
      h_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (h_nn u)]
    dsimp only [q']; split_ifs with hu
    · exact hq_anti le_rfl hu hu
    · exact le_rfl
  exact ⟨q', h_meas, h_int.locallyIntegrableOn (Ici 0), h_anti.antitoneOn (Ici 0),
    fun u _ ↦ h_nn u, h_eq⟩


private lemma eventually_pos_primitive_of_rv {r : ℝ → ℝ} {θ : ℝ}
    (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ)) :
    ∀ᶠ t in atTop, 0 < ∫ u in (0 : ℝ)..t, r u := by
  let L : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL_sv : IsSlowlyVarying L :=
    ((isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hr).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [L]; rw [ite_eq_left ht, neg_neg]))
  exact eventually_pos_integral_of_rpow_mul hL_sv hr_loc hr_nn fun t ht ↦ by
    dsimp only [L]; rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, one_mul]

private lemma isSlowlyVarying_rpow_pos_mul {r : ℝ → ℝ} {θ : ℝ}
    (hr : IsRegularlyVarying r (-θ)) :
    IsSlowlyVarying (fun t ↦ if 0 < t then t ^ θ * r t else 0) ∧
    ∀ t > 0, r t = t ^ (-θ) * (if 0 < t then t ^ θ * r t else 0) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have h1 : IsSlowlyVarying (fun t ↦ t ^ θ * r t) := by
      simpa only [neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hr
    exact h1.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (ite_eq_left ht).symm)
  · rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma tendsto_primitive_scaled_div_of_ge_one {r : ℝ → ℝ} {θ δ : ℝ}
    (hθ : 1 ≤ θ) (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hδ0 : 0 < δ) :
    Tendsto (fun t ↦ (∫ u in (0 : ℝ)..(δ * t), r u) / ∫ u in (0 : ℝ)..t, r u)
      atTop (𝓝 1) := by
  obtain ⟨hL_sv, hr_eq⟩ := isSlowlyVarying_rpow_pos_mul hr
  have hR_sv := isSlowlyVarying_integral_of_ge_one hθ hL_sv hr_meas hr_loc hr_nn hr_eq
  exact hR_sv.tendsto_div hδ0

private lemma tendsto_mul_div_primitive_of_ge_one {r : ℝ → ℝ} {θ : ℝ}
    (hθ : 1 ≤ θ) (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ)) :
    Tendsto (fun t ↦ t * r t / ∫ u in (0 : ℝ)..t, r u) atTop (𝓝 0) := by
  obtain ⟨hL_sv, hr_eq⟩ := isSlowlyVarying_rpow_pos_mul hr
  exact tendsto_mul_div_integral_atTop_of_ge_one hθ hL_sv hr_meas hr_loc hr_nn hr_eq

private lemma tendsto_primitive_scaled_div_of_lt_one {r : ℝ → ℝ} {θ δ : ℝ}
    (hθ : θ < 1) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr : IsRegularlyVarying r (-θ)) (hδ0 : 0 < δ) :
    Tendsto (fun t ↦ (∫ u in (0 : ℝ)..(δ * t), r u) / (t * r t))
      atTop (𝓝 (δ ^ (1 - θ) / (1 - θ))) := by
  obtain ⟨hL_sv, hr_eq⟩ := isSlowlyVarying_rpow_pos_mul hr
  have h_eq := isEquivalent_integral_of_lt_one hθ hL_sv hr_loc hr_eq
  have h_pos : ∀ᶠ t in atTop, 0 < t * r t / (1 - θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hr.1] with t ht hrt
    exact div_pos (mul_pos ht hrt) (sub_pos.mpr hθ)
  have h_ratio := (isEquivalent_iff_tendsto_one (h_pos.mono fun _ ht ↦ ht.ne')).mp h_eq
  have h_comp := h_ratio.comp (tendsto_id.const_mul_atTop hδ0)
  have h_div_r := hr.tendsto_div hδ0
  have h_prod := (h_comp.mul h_div_r).const_mul (δ / (1 - θ))
  have h_val : (δ / (1 - θ)) * (1 * δ ^ (-θ)) = δ ^ (1 - θ) / (1 - θ) := by
    rw [one_mul]
    have h_rpow : δ ^ (1 - θ) = δ ^ (-θ) * δ := by
      rw [← Real.rpow_add_one hδ0.ne' (-θ), neg_add_eq_sub]
    rw [h_rpow]
    ring
  rw [h_val] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hr.1,
    (tendsto_id.const_mul_atTop hδ0).eventually hr.1] with t ht hrt hrδt
  dsimp only [Function.comp_apply, id_eq, Pi.div_apply] at hrδt ⊢
  have h1θ : (1 - θ) ≠ 0 := (sub_pos.mpr hθ).ne'
  field_simp [ht.ne', hrt.ne', hrδt.ne', hδ0.ne', h1θ]

private lemma eventually_left_convolution_bounds {r q : ℝ → ℝ} {θ δ ε : ℝ}
    (hθ : 0 < θ) (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr : IsRegularlyVarying r (-θ))
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      (1 - ε) * (r t * ∫ u in (0 : ℝ)..(δ * t), q u) ≤
        ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u ∧
      ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u ≤
        (1 + ε) * (1 - δ) ^ (-θ) * (r t * ∫ u in (0 : ℝ)..(δ * t), q u) := by
  have ha : 0 < 1 - δ := by linarith
  have h_unif : TendstoUniformlyOn (fun t c ↦ r (c * t) / r t) (fun c ↦ c ^ (-θ)) atTop
      (Icc (1 - δ) 1) :=
    hr.tendstoUniformlyOn_div hr_meas ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hr.1.and (Metric.tendstoUniformlyOn_iff.mp h_unif ε hε)
  refine eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hrt_pos, hunif⟩ := hT t ht
  have hδt_nn : 0 ≤ δ * t := mul_nonneg hδ0.le ht_pos.le
  have hδt_le : δ * t ≤ t := mul_le_of_le_one_left ht_pos.le (by linarith)
  have hint_prod : IntervalIntegrable (fun u ↦ r (t - u) * q u) volume 0 (δ * t) :=
    (convolution_intervalIntegrable hr_meas hr_loc hq_anti hq_nn ht_pos.le).mono_set
      (uIcc_subset_uIcc_left (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨hδt_nn, hδt_le⟩))
  obtain ⟨q', _, hq'_loc, _, hq'_eq⟩ := antitoneOn_extend_measurable hq_anti hq_nn
  have hint_q : IntervalIntegrable q volume 0 (δ * t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδt_nn).mpr
      (((hq'_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).congr_fun
        (fun u hu ↦ hq'_eq.2 u hu.1) measurableSet_Icc)
  have h_r_bounds : ∀ u ∈ Icc 0 (δ * t),
      (1 - ε) * r t ≤ r (t - u) ∧ r (t - u) ≤ (1 + ε) * (1 - δ) ^ (-θ) * r t := by
    intro u hu
    let c : ℝ := (t - u) / t
    have hc_mem : c ∈ Icc (1 - δ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ ht_pos]; nlinarith [hu.2]
      · rw [div_le_one ht_pos]; linarith [hu.1]
    have h_dist := hunif c hc_mem
    rw [Real.dist_eq, abs_sub_comm, abs_sub_lt_iff] at h_dist
    have hct : c * t = t - u := div_mul_cancel₀ _ ht_pos.ne'
    rw [hct] at h_dist
    have hc_pow_lo : 1 ≤ c ^ (-θ) := by
      simpa using Real.rpow_le_rpow_of_nonpos (ha.trans_le hc_mem.1) hc_mem.2
        (neg_nonpos.mpr hθ.le)
    have hc_pow_hi : c ^ (-θ) ≤ (1 - δ) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos ha hc_mem.1 (neg_nonpos.mpr hθ.le)
    have h_lo : (1 - ε) * r t ≤ r (t - u) := by
      have h1 : 1 - ε ≤ r (t - u) / r t := by linarith [h_dist.2, hc_pow_lo]
      exact (le_div_iff₀ hrt_pos).mp h1
    have h_hi : r (t - u) ≤ (1 + ε) * (1 - δ) ^ (-θ) * r t := by
      have h1 : r (t - u) / r t ≤ (1 - δ) ^ (-θ) + ε := by linarith [h_dist.1, hc_pow_hi]
      have h2 : (1 - δ) ^ (-θ) + ε ≤ (1 + ε) * (1 - δ) ^ (-θ) := by
        have h_one_le : 1 ≤ (1 - δ) ^ (-θ) := hc_pow_lo.trans hc_pow_hi
        nlinarith [hε]
      exact (div_le_iff₀ hrt_pos).mp (h1.trans h2)
    exact ⟨h_lo, h_hi⟩
  constructor
  · have h_mono : ∫ u in (0 : ℝ)..(δ * t), ((1 - ε) * r t) * q u ≤
        ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u := by
      refine intervalIntegral.integral_mono_on hδt_nn (hint_q.const_mul _) hint_prod
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_right (h_r_bounds u hu).1 (hq_nn u hu.1)
    rwa [intervalIntegral.integral_const_mul, mul_assoc] at h_mono
  · have h_mono : ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u ≤
        ∫ u in (0 : ℝ)..(δ * t), ((1 + ε) * (1 - δ) ^ (-θ) * r t) * q u := by
      refine intervalIntegral.integral_mono_on hδt_nn hint_prod (hint_q.const_mul _)
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_right (h_r_bounds u hu).2 (hq_nn u hu.1)
    rwa [intervalIntegral.integral_const_mul, mul_assoc] at h_mono


private lemma split_three_intervals {f : ℝ → ℝ} {a b t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    ∫ u in (0 : ℝ)..t, f u =
      (∫ u in (0 : ℝ)..a, f u) + (∫ u in a..b, f u) + (∫ u in b..t, f u) := by
  have hat : a ≤ t := hab.trans hbt
  have h0b : 0 ≤ b := ha0.trans hab
  have h0a_sub : uIcc 0 a ⊆ uIcc 0 t :=
    uIcc_subset_uIcc_left (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨ha0, hat⟩)
  have hab_sub : uIcc a b ⊆ uIcc 0 t :=
    (uIcc_subset_uIcc_right (Icc_subset_uIcc (a := (0 : ℝ)) (b := b) ⟨ha0, hab⟩)).trans
      (uIcc_subset_uIcc_left (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h0b, hbt⟩))
  have h0b_sub : uIcc 0 b ⊆ uIcc 0 t :=
    uIcc_subset_uIcc_left (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h0b, hbt⟩)
  have hbt_sub : uIcc b t ⊆ uIcc 0 t :=
    uIcc_subset_uIcc_right (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h0b, hbt⟩)
  have hA := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set h0a_sub) (hf.mono_set hab_sub)
  have hB := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set h0b_sub) (hf.mono_set hbt_sub)
  linarith


/-! ### Parameterized Laplace and Stable-Regime Convolution Limits -/

private lemma intervalIntegrable_sub_left_of_locallyIntegrableOn {r : ℝ → ℝ}
    (hr_loc : LocallyIntegrableOn r (Ici 0) volume) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    IntervalIntegrable (fun u ↦ r (t - u)) volume a t := by
  have ht0 : 0 ≤ t := ha.trans hat
  have hr0t : IntervalIntegrable r volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      ((hr_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  have hr0t' : IntervalIntegrable (fun u ↦ r (t - u)) volume 0 t := by
    simpa only [sub_self, sub_zero] using (hr0t.comp_sub_left t).symm
  exact hr0t'.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨ha, hat⟩))

private lemma rpow_add_inv_eq {v lam α γ : ℝ} (hlam : 0 < lam) (hγ : γ ≠ 0) (hv : 0 ≤ v) :
    (v + lam ^ (-γ)) ^ (-α / γ) = lam ^ α * (v * lam ^ γ + 1) ^ (-α / γ) := by
  have h1 : v + lam ^ (-γ) = lam ^ (-γ) * (v * lam ^ γ + 1) := by
    rw [mul_add, mul_one, ← mul_assoc (lam ^ (-γ)) v (lam ^ γ), mul_comm (lam ^ (-γ)) v,
      mul_assoc v (lam ^ (-γ)) (lam ^ γ), ← Real.rpow_add hlam, neg_add_cancel,
      Real.rpow_zero, mul_one, add_comm]
  have h_pos1 : 0 < lam ^ (-γ) := Real.rpow_pos_of_pos hlam (-γ)
  have h_pos2 : 0 < v * lam ^ γ + 1 := by positivity
  rw [h1, Real.mul_rpow h_pos1.le h_pos2.le, ← Real.rpow_mul hlam.le,
    show -γ * (-α / γ) = α by field_simp [hγ]]

/-- Parameterized Laplace convolution limit in the regime $\theta \ge 1$:
$$\lim_{t \to \infty} \frac{\int_0^t r(t - u) h(t, u)\,\mathrm{d}u}{R(t) q(t)} =
\frac{\lambda^\alpha}{(1 + \lambda^\gamma)^{\alpha/\gamma}}.$$ -/
theorem tendsto_convolution_div_of_ge_one {r q : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {θ α γ lam : ℝ}
    (hθ : 1 ≤ θ) (_hα : 0 < α) (hγ : 0 < γ) (hlam : 0 < lam)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_pos : ∀ᶠ t in atTop, 0 < q t)
    (hh_nn : ∀ t ≥ 0, ∀ u ≥ 0, 0 ≤ h t u)
    (_hh_le : ∀ t ≥ 0, ∀ u ≥ 0, h t u ≤ q u)
    (hh_anti : ∀ t ≥ 0, AntitoneOn (h t) (Ici 0))
    (hh_zero : Tendsto (fun t ↦ h t 0 / q t) atTop (𝓝 (lam ^ α)))
    (hh_lim : ∀ c > 0, Tendsto (fun t ↦ h t (c * t) / q t) atTop
      (𝓝 ((c + lam ^ (-γ)) ^ (-α / γ)))) :
    Tendsto
      (fun t ↦ (∫ u in (0 : ℝ)..t, r (t - u) * h t u) /
        ((∫ u in (0 : ℝ)..t, r u) * q t))
      atTop (𝓝 (lam ^ α / (1 + lam ^ γ) ^ (α / γ))) := by
  obtain ⟨R, hR_eq⟩ : ∃ R : ℝ → ℝ, ∀ x, R x = ∫ u in (0 : ℝ)..x, r u := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨D, hD_eq⟩ : ∃ D : ℝ → ℝ, ∀ x, D x = R x * q x := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨L_target, hL_eq⟩ : ∃ L : ℝ, L = lam ^ α / (1 + lam ^ γ) ^ (α / γ) := ⟨_, rfl⟩
  have hL_nn : 0 ≤ L_target := by rw [hL_eq]; positivity
  simp_rw [← hR_eq, ← hD_eq, ← hL_eq]
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hR_pos : ∀ᶠ t in atTop, 0 < R t := by
    simpa only [← hR_eq] using eventually_pos_primitive_of_rv hr_loc hr_nn hr
  have h_target_eq : (1 + lam ^ (-γ)) ^ (-α / γ) = L_target := by
    have h : (1 + lam ^ (-γ)) ^ (-α / γ) = lam ^ α * (1 * lam ^ γ + 1) ^ (-α / γ) :=
      rpow_add_inv_eq hlam hγ.ne' zero_le_one
    have h_inv : (1 * lam ^ γ + 1) ^ (-α / γ) = ((1 + lam ^ γ) ^ (α / γ))⁻¹ := by
      have h_neg : -α / γ = -(α / γ) := by ring
      rw [one_mul, add_comm (lam ^ γ) 1, h_neg,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + lam ^ γ)]
    rw [h_inv, ← div_eq_mul_inv] at h
    exact h.trans hL_eq.symm
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ0, hδ1, hδ_lim⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      (1 - δ + lam ^ (-γ)) ^ (-α / γ) < L_target + ε / 8 := by
    have hc : ContinuousAt (fun x : ℝ ↦ (x + lam ^ (-γ)) ^ (-α / γ)) 1 :=
      ((continuous_id.add continuous_const).continuousAt.rpow_const
        (Or.inl (by positivity : (1 : ℝ) + lam ^ (-γ) ≠ 0)))
    obtain ⟨d, hd0, hd⟩ := Metric.continuousAt_iff.mp hc (ε / 8) (by positivity)
    let δ₀ : ℝ := min (d / 2) (1 / 4)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hd0) (by norm_num)
    refine ⟨δ₀, hδ₀_pos, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have hlt := hd (by
      rw [Real.dist_eq, show (1 - δ₀) - 1 = -δ₀ by ring, abs_neg, abs_of_pos hδ₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hd0))
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2, h_target_eq]
  have h_unif_left : TendstoUniformlyOn (fun t c ↦ r (c * t) / r t) (fun c ↦ c ^ (-θ)) atTop
      (Icc (1 - δ) 1) :=
    hr.tendstoUniformlyOn_div hr_meas (by linarith : (0 : ℝ) < 1 - δ)
  have h_unif_mid : TendstoUniformlyOn (fun t c ↦ r (c * t) / r t) (fun c ↦ c ^ (-θ)) atTop
      (Icc δ (1 - δ)) :=
    hr.tendstoUniformlyOn_div hr_meas hδ0
  have h_R_div : Tendsto (fun t ↦ R (δ * t) / R t) atTop (𝓝 1) := by
    simpa only [← hR_eq] using tendsto_primitive_scaled_div_of_ge_one hθ hr_meas hr_loc hr_nn hr hδ0
  have h_tr_div : Tendsto (fun t ↦ t * r t / R t) atTop (𝓝 0) := by
    simpa only [← hR_eq] using tendsto_mul_div_primitive_of_ge_one hθ hr_meas hr_loc hr_nn hr
  have h_lim_1 := hh_lim 1 zero_lt_one
  simp only [one_mul, h_target_eq] at h_lim_1
  have h_lim_1δ := hh_lim (1 - δ) (by linarith)
  have h_lim_δ := hh_lim δ hδ0
  obtain ⟨C_left, hCl_eq⟩ :
      ∃ C : ℝ, C = 2 * (1 - δ) ^ (-θ) * (lam ^ α + 1) * δ := ⟨_, rfl⟩
  obtain ⟨C_mid, hCm_eq⟩ :
      ∃ C : ℝ, C = 2 * δ ^ (-θ) * ((δ + lam ^ (-γ)) ^ (-α / γ) + 1) := ⟨_, rfl⟩
  have h_left_zero : Tendsto (fun t ↦ C_left * (t * r t / R t)) atTop (𝓝 0) := by
    simpa using h_tr_div.const_mul C_left
  have h_mid_zero : Tendsto (fun t ↦ C_mid * (t * r t / R t)) atTop (𝓝 0) := by
    simpa using h_tr_div.const_mul C_mid
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = min (ε / 4) (ε / (4 * (L_target + ε / 4))) := ⟨_, rfl⟩
  have hm_pos : 0 < m := by
    rw [hm_eq]; exact lt_min (by positivity) (div_pos hε (by positivity))
  have hm_right : m ≤ ε / (4 * (L_target + ε / 4)) := by rw [hm_eq]; exact min_le_right _ _
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hR_pos.and <| hr.1.and <| hq_pos.and <|
    (Metric.tendstoUniformlyOn_iff.mp h_unif_left 1 zero_lt_one).and <|
    (Metric.tendstoUniformlyOn_iff.mp h_unif_mid 1 zero_lt_one).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp hh_zero 1 zero_lt_one)).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_lim_δ 1 zero_lt_one)).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_lim_1 (ε / 4) (by positivity))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_lim_1δ (ε / 8) (by positivity))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_R_div m hm_pos)).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_left_zero (ε / 4) (by positivity))).and
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_mid_zero (ε / 4) (by positivity)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hRt, hrt, hqt, hunif_l, hunif_m, hz_b, hδ_b, h1_d, h1δ_d, hR_d, hl_d, hm_d⟩ :=
    hT t ht
  have hDt : 0 < D t := by rw [hD_eq]; exact mul_pos hRt hqt
  have hint_all := convolution_intervalIntegrable hr_meas hr_loc
    (hh_anti t ht_pos.le) (hh_nn t ht_pos.le) ht_pos.le
  have hδt_nn : 0 ≤ δ * t := mul_nonneg hδ0.le ht_pos.le
  have hδt_le : δ * t ≤ t := mul_le_of_le_one_left ht_pos.le (by linarith)
  have h1δ_nn : 0 ≤ (1 - δ) * t := mul_nonneg (by linarith) ht_pos.le
  have h1δ_le : (1 - δ) * t ≤ t := mul_le_of_le_one_left ht_pos.le (by linarith)
  have h_mid_le : δ * t ≤ (1 - δ) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
  have h_split := split_three_intervals (a := δ * t) (b := (1 - δ) * t) hint_all
    hδt_nn h_mid_le h1δ_le
  have h_mem1 : δ * t ∈ uIcc 0 t := Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨hδt_nn, hδt_le⟩
  have h_mem2 : (1 - δ) * t ∈ uIcc 0 t :=
    Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h1δ_nn, h1δ_le⟩
  have h_left_bound : (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / D t < ε / 4 := by
    have h_r_le : ∀ u ∈ uIoc 0 (δ * t), r (t - u) ≤ 2 * (1 - δ) ^ (-θ) * r t := by
      intro u hu
      rw [uIoc_of_le hδt_nn] at hu
      let c : ℝ := (t - u) / t
      have hc_mem : c ∈ Icc (1 - δ) 1 :=
        ⟨by rw [le_div_iff₀ ht_pos]; nlinarith [hu.2], by rw [div_le_one ht_pos]; linarith [hu.1]⟩
      have hd := hunif_l c hc_mem
      rw [Real.dist_eq, abs_sub_comm, div_mul_cancel₀ _ ht_pos.ne'] at hd
      have h1 : r (t - u) / r t ≤ c ^ (-θ) + 1 := (abs_lt.mp hd).2 |> fun h ↦ by linarith
      have h2 : c ^ (-θ) ≤ (1 - δ) ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hc_mem.1 (neg_nonpos.mpr hθ_pos.le)
      have h3 : 1 ≤ (1 - δ) ^ (-θ) := by
        simpa using Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < 1 - δ)
          (by linarith : 1 - δ ≤ 1) (neg_nonpos.mpr hθ_pos.le)
      exact (div_le_iff₀ hrt).mp (by linarith)
    have h_h_le : ∀ u ≥ 0, h t u ≤ (lam ^ α + 1) * q t := fun u hu ↦ by
      have h1 : h t u ≤ h t 0 := hh_anti t ht_pos.le le_rfl hu hu
      rw [Real.dist_eq] at hz_b
      have h2 : h t 0 / q t ≤ lam ^ α + 1 := by linarith [(abs_lt.mp hz_b).2]
      exact h1.trans ((div_le_iff₀ hqt).mp h2)
    have h_int_le : ∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u ≤
        ∫ u in (0 : ℝ)..(δ * t), (2 * (1 - δ) ^ (-θ) * r t) * ((lam ^ α + 1) * q t) := by
      refine intervalIntegral.integral_mono_on hδt_nn
        (hint_all.mono_set (uIcc_subset_uIcc_left h_mem1))
        intervalIntegrable_const fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · have h0_le : r t ≤ 2 * (1 - δ) ^ (-θ) * r t := by
          have h1 : (1 : ℝ) ≤ 2 * (1 - δ) ^ (-θ) := by
            have : (1 : ℝ) ≤ (1 - δ) ^ (-θ) := by
              simpa using Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < 1 - δ)
                (by linarith : 1 - δ ≤ 1) (neg_nonpos.mpr hθ_pos.le)
            linarith
          exact le_mul_of_one_le_left hrt.le h1
        simpa only [sub_zero] using
          mul_le_mul h0_le (h_h_le 0 le_rfl) (hh_nn t ht_pos.le 0 le_rfl)
            (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) hrt.le)
      · have hu' : u ∈ uIoc 0 (δ * t) := (uIoc_of_le hδt_nn).symm ▸ ⟨hu_pos, hu.2⟩
        exact mul_le_mul (h_r_le u hu') (h_h_le u hu.1) (hh_nn t ht_pos.le u hu.1)
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) hrt.le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int_le
    have h_div_le : (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / D t ≤
        C_left * (t * r t / R t) := by
      have h_eq : (δ * t) * ((2 * (1 - δ) ^ (-θ) * r t) * ((lam ^ α + 1) * q t)) / D t =
          C_left * (t * r t / R t) := by
        rw [hCl_eq, hD_eq]; field_simp [hRt.ne', hqt.ne']
      exact (div_le_div_of_nonneg_right h_int_le hDt.le).trans_eq h_eq
    rw [Real.dist_eq, sub_zero] at hl_d
    exact h_div_le.trans_lt (lt_of_le_of_lt (le_abs_self _) hl_d)
  have h_mid_bound : (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / D t < ε / 4 := by
    have h_r_le : ∀ u ∈ uIoc (δ * t) ((1 - δ) * t), r (t - u) ≤ 2 * δ ^ (-θ) * r t := by
      intro u hu
      rw [uIoc_of_le h_mid_le] at hu
      let c : ℝ := (t - u) / t
      have hc_mem : c ∈ Icc δ (1 - δ) :=
        ⟨by rw [le_div_iff₀ ht_pos]; nlinarith [hu.2],
         by rw [div_le_iff₀ ht_pos]; nlinarith [hu.1]⟩
      have hd := hunif_m c hc_mem
      rw [Real.dist_eq, abs_sub_comm, div_mul_cancel₀ _ ht_pos.ne'] at hd
      have h1 : r (t - u) / r t ≤ c ^ (-θ) + 1 := (abs_lt.mp hd).2 |> fun h ↦ by linarith
      have h2 : c ^ (-θ) ≤ δ ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos hδ0 hc_mem.1 (neg_nonpos.mpr hθ_pos.le)
      have h3 : 1 ≤ δ ^ (-θ) := by
        simpa using Real.rpow_le_rpow_of_nonpos hδ0 (by linarith : δ ≤ 1)
          (neg_nonpos.mpr hθ_pos.le)
      exact (div_le_iff₀ hrt).mp (by linarith)
    have h_h_le : ∀ u ≥ δ * t, h t u ≤ ((δ + lam ^ (-γ)) ^ (-α / γ) + 1) * q t := fun u hu ↦ by
      have h1 : h t u ≤ h t (δ * t) := hh_anti t ht_pos.le hδt_nn (hδt_nn.trans hu) hu
      rw [Real.dist_eq] at hδ_b
      have h2 : h t (δ * t) / q t ≤ (δ + lam ^ (-γ)) ^ (-α / γ) + 1 := by
        linarith [(abs_lt.mp hδ_b).2]
      exact h1.trans ((div_le_iff₀ hqt).mp h2)
    have h_mid_sub : uIcc (δ * t) ((1 - δ) * t) ⊆ uIcc 0 t :=
      (uIcc_subset_uIcc_right
        (Icc_subset_uIcc (a := (0 : ℝ)) (b := (1 - δ) * t) ⟨hδt_nn, h_mid_le⟩)).trans
        (uIcc_subset_uIcc_left h_mem2)
    have h_int_le : ∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u ≤
        ∫ u in (δ * t)..((1 - δ) * t),
          (2 * δ ^ (-θ) * r t) * (((δ + lam ^ (-γ)) ^ (-α / γ) + 1) * q t) := by
      refine intervalIntegral.integral_mono_on h_mid_le
        (hint_all.mono_set h_mid_sub) intervalIntegrable_const fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hu_lt
      · have h0_le : r (t - δ * t) ≤ 2 * δ ^ (-θ) * r t := by
          have hd := hunif_m (1 - δ) ⟨by linarith, le_rfl⟩
          rw [Real.dist_eq, abs_sub_comm, show (1 - δ) * t = t - δ * t by ring] at hd
          have h1 : r (t - δ * t) / r t ≤ (1 - δ) ^ (-θ) + 1 := by
            linarith [(abs_lt.mp hd).2]
          have h2 : (1 - δ) ^ (-θ) ≤ δ ^ (-θ) := Real.rpow_le_rpow_of_nonpos
            hδ0 (by linarith : δ ≤ 1 - δ) (neg_nonpos.mpr hθ_pos.le)
          have h3 : 1 ≤ δ ^ (-θ) := by
            simpa using Real.rpow_le_rpow_of_nonpos hδ0 (by linarith only [hδ1] : δ ≤ 1)
              (neg_nonpos.mpr hθ_pos.le)
          exact (div_le_iff₀ hrt).mp (by linarith)
        have h_nonneg_r : 0 ≤ 2 * δ ^ (-θ) * r t :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hδ0 _).le) hrt.le
        exact mul_le_mul h0_le (h_h_le (δ * t) le_rfl) (hh_nn t ht_pos.le _ hδt_nn) h_nonneg_r
      · have hu' : u ∈ uIoc (δ * t) ((1 - δ) * t) := (uIoc_of_le h_mid_le).symm ▸ ⟨hu_lt, hu.2⟩
        have h_nonneg_r : 0 ≤ 2 * δ ^ (-θ) * r t :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hδ0 _).le) hrt.le
        exact mul_le_mul (h_r_le u hu') (h_h_le u hu.1)
          (hh_nn t ht_pos.le u (hδt_nn.trans hu.1)) h_nonneg_r
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_int_le
    have h_len_le : (1 - δ) * t - δ * t ≤ t := by
      rw [show (1 - δ) * t - δ * t = (1 - 2 * δ) * t by ring]
      exact mul_le_of_le_one_left ht_pos.le (by linarith only [hδ0])
    have h_div_le : (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / D t ≤
        C_mid * (t * r t / R t) := by
      have h_eq : t * ((2 * δ ^ (-θ) * r t) * (((δ + lam ^ (-γ)) ^ (-α / γ) + 1) * q t)) / D t =
          C_mid * (t * r t / R t) := by
        rw [hCm_eq, hD_eq]; field_simp [hRt.ne', hqt.ne']
      have h_factor_nn : 0 ≤
          (2 * δ ^ (-θ) * r t) * (((δ + lam ^ (-γ)) ^ (-α / γ) + 1) * q t) := by
        have h1 : 0 ≤ 2 * δ ^ (-θ) * r t :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hδ0 _).le) hrt.le
        have h2 : 0 < δ + lam ^ (-γ) := add_pos hδ0 (Real.rpow_pos_of_pos hlam _)
        have h3 : 0 ≤ (δ + lam ^ (-γ)) ^ (-α / γ) + 1 :=
          add_nonneg (Real.rpow_pos_of_pos h2 _).le zero_le_one
        exact mul_nonneg h1 (mul_nonneg h3 hqt.le)
      have h_len : ((1 - δ) * t - δ * t) *
          ((2 * δ ^ (-θ) * r t) * (((δ + lam ^ (-γ)) ^ (-α / γ) + 1) * q t)) ≤
          t * ((2 * δ ^ (-θ) * r t) * (((δ + lam ^ (-γ)) ^ (-α / γ) + 1) * q t)) :=
        mul_le_mul_of_nonneg_right h_len_le h_factor_nn
      exact (div_le_div_of_nonneg_right (h_int_le.trans h_len) hDt.le).trans_eq h_eq
    rw [Real.dist_eq, sub_zero] at hm_d
    exact h_div_le.trans_lt (lt_of_le_of_lt (le_abs_self _) hm_d)
  have h_right_bounds :
      (h t t / q t) * (R (δ * t) / R t) ≤
        (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / D t ∧
      (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / D t ≤
        (h t ((1 - δ) * t) / q t) * (R (δ * t) / R t) := by
    have hint_r : IntervalIntegrable (fun u ↦ r (t - u)) volume ((1 - δ) * t) t :=
      intervalIntegrable_sub_left_of_locallyIntegrableOn hr_loc h1δ_nn h1δ_le
    have h_int_r : ∫ u in ((1 - δ) * t)..t, r (t - u) = R (δ * t) := by
      have hcomp := intervalIntegral.integral_comp_sub_left r t (a := (1 - δ) * t) (b := t)
      rw [show t - (1 - δ) * t = δ * t by ring, sub_self] at hcomp
      exact hcomp.trans (hR_eq (δ * t)).symm
    have h_lo_int : ∫ u in ((1 - δ) * t)..t, r (t - u) * h t t ≤
        ∫ u in ((1 - δ) * t)..t, r (t - u) * h t u := by
      refine intervalIntegral.integral_mono_on h1δ_le (hint_r.mul_const _)
        (hint_all.mono_set (uIcc_subset_uIcc_right h_mem2)) fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (hh_anti t ht_pos.le (h1δ_nn.trans hu.1) ht_pos.le hu.2)
        (hr_nn _ (sub_nonneg.mpr hu.2))
    have h_hi_int : ∫ u in ((1 - δ) * t)..t, r (t - u) * h t u ≤
        ∫ u in ((1 - δ) * t)..t, r (t - u) * h t ((1 - δ) * t) := by
      refine intervalIntegral.integral_mono_on h1δ_le
        (hint_all.mono_set (uIcc_subset_uIcc_right h_mem2)) (hint_r.mul_const _)
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (hh_anti t ht_pos.le h1δ_nn (h1δ_nn.trans hu.1) hu.1)
        (hr_nn _ (sub_nonneg.mpr hu.2))
    rw [intervalIntegral.integral_mul_const, h_int_r] at h_lo_int h_hi_int
    have h_eq1 : (R (δ * t) * h t t) / D t = (h t t / q t) * (R (δ * t) / R t) := by
      rw [hD_eq]; field_simp [hRt.ne', hqt.ne']
    have h_eq2 : (R (δ * t) * h t ((1 - δ) * t)) / D t =
        (h t ((1 - δ) * t) / q t) * (R (δ * t) / R t) := by
      rw [hD_eq]; field_simp [hRt.ne', hqt.ne']
    exact ⟨h_eq1 ▸ div_le_div_of_nonneg_right h_lo_int hDt.le,
      (div_le_div_of_nonneg_right h_hi_int hDt.le).trans_eq h_eq2⟩
  have h_left_nn : 0 ≤ (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / D t :=
    div_nonneg (intervalIntegral.integral_nonneg hδt_nn fun u hu ↦
      mul_nonneg (hr_nn _ (sub_nonneg.mpr (hu.2.trans hδt_le))) (hh_nn t ht_pos.le u hu.1)) hDt.le
  have h_mid_nn : 0 ≤ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / D t :=
    div_nonneg (intervalIntegral.integral_nonneg h_mid_le fun u hu ↦
      mul_nonneg (hr_nn _ (sub_nonneg.mpr (hu.2.trans h1δ_le)))
        (hh_nn t ht_pos.le u (hδt_nn.trans hu.1))) hDt.le
  rw [Real.dist_eq] at h1_d h1δ_d hR_d
  rw [Real.dist_eq]
  have hR_le : R (δ * t) / R t < 1 + m := by linarith only [(abs_lt.mp hR_d).2]
  have hR_ge : 1 - m < R (δ * t) / R t := by linarith only [(abs_lt.mp hR_d).1]
  have hR_ge1 : 1 - ε / (4 * (L_target + ε / 4)) < R (δ * t) / R t := by
    linarith only [hm_right, hR_ge]
  have hpos : 0 < L_target + ε / 4 := add_pos_of_nonneg_of_pos hL_nn (div_pos hε (by norm_num))
  have h_upper_right : (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / D t < L_target + ε / 2 := by
    have h1 : h t ((1 - δ) * t) / q t < L_target + ε / 4 := by
      linarith only [(abs_lt.mp h1δ_d).2, hδ_lim]
    have hRδ_nn : 0 ≤ R (δ * t) := by
      rw [hR_eq]; exact intervalIntegral.integral_nonneg hδt_nn fun u hu ↦ hr_nn u hu.1
    have h_prod : (h t ((1 - δ) * t) / q t) * (R (δ * t) / R t) <
        (L_target + ε / 4) * (1 + m) :=
      mul_lt_mul'' h1 hR_le
        (div_nonneg (hh_nn t ht_pos.le _ h1δ_nn) hqt.le) (div_nonneg hRδ_nn hRt.le)
    have h_step : (L_target + ε / 4) * (1 + m) ≤ L_target + ε / 2 := by
      have hx1 : ∀ x : ℝ, x ≠ 0 → x * (1 + ε / (4 * x)) = x + ε / 4 := fun x hx0 ↦ by
        rw [mul_add, mul_one, mul_comm 4 x, ← div_div, mul_div_left_comm,
          div_mul_div_cancel₀ hx0]
      calc (L_target + ε / 4) * (1 + m)
          ≤ (L_target + ε / 4) * (1 + ε / (4 * (L_target + ε / 4))) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hm_right 1) hpos.le
        _ = (L_target + ε / 4) + ε / 4 := hx1 _ hpos.ne'
        _ = L_target + ε / 2 := by ring
    exact h_right_bounds.2.trans_lt (h_prod.trans_le h_step)
  have h_lower_right : L_target - ε / 2 < (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / D t := by
    have h1 : L_target - ε / 4 < h t t / q t := by linarith only [(abs_lt.mp h1_d).1]
    rcases le_or_gt (L_target - ε / 4) 0 with h_np | h_pos
    · have hr_nn' : 0 ≤ (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / D t :=
        div_nonneg (intervalIntegral.integral_nonneg h1δ_le fun u hu ↦
          mul_nonneg (hr_nn _ (sub_nonneg.mpr hu.2))
            (hh_nn t ht_pos.le u (h1δ_nn.trans hu.1))) hDt.le
      linarith only [h_np, hr_nn', hε]
    · have hR_pos' : 0 < 1 - ε / (4 * (L_target + ε / 4)) := by
        have h1' : ε / (4 * (L_target + ε / 4)) < 1 := by
          rw [div_lt_one (mul_pos (by norm_num) hpos)]
          linarith only [h_pos, hε]
        linarith only [h1']
      have h_prod := mul_lt_mul'' h1 hR_ge1 h_pos.le hR_pos'.le
      have h_step : L_target - ε / 2 ≤
          (L_target - ε / 4) * (1 - ε / (4 * (L_target + ε / 4))) := by
        have hle : (L_target - ε / 4) / (L_target + ε / 4) ≤ 1 :=
          (div_le_one hpos).mpr (by linarith only [hε])
        have hx2 : ∀ x y : ℝ, x ≠ 0 → y - (ε / 4) * (y / x) = y * (1 - ε / (4 * x)) :=
          fun x y _ ↦ by ring
        calc L_target - ε / 2
            = (L_target - ε / 4) - (ε / 4) * 1 := by ring
          _ ≤ (L_target - ε / 4) - (ε / 4) * ((L_target - ε / 4) / (L_target + ε / 4)) :=
              sub_le_sub_left (mul_le_mul_of_nonneg_left hle (div_nonneg hε.le (by norm_num))) _
          _ = (L_target - ε / 4) * (1 - ε / (4 * (L_target + ε / 4))) := hx2 _ _ hpos.ne'
      exact h_step.trans_lt (h_prod.trans_le h_right_bounds.1)
  rw [h_split, add_div, add_div, abs_lt]
  constructor
  · linarith only [h_left_nn, h_mid_nn, h_lower_right, hε]
  · linarith only [h_left_bound, h_mid_bound, h_upper_right]

/-- Parameterized Laplace convolution limit in the Beta-integral regime $0 < \theta < 1$,
$0 < \alpha / \gamma < 1$:
$$\lim_{t \to \infty} \frac{\int_0^t r(t - u) h(t, u)\,\mathrm{d}u}{t r(t) q(t)} =
\lambda^\alpha \int_0^1 (1 - u)^{-\theta} (u \lambda^\gamma + 1)^{-\alpha/\gamma}\,\mathrm{d}u.$$ -/
theorem tendsto_convolution_div_of_lt_one {r q : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {θ η α γ lam : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (_hη0 : 0 < η)
    (hα : 0 < α) (hγ : 0 < γ) (hαγ : α / γ < 1) (hlam : 0 < lam)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (_hq_meas : Measurable q) (hq_loc : LocallyIntegrableOn q (Ici 0) volume)
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η))
    (hh_nn : ∀ t ≥ 0, ∀ u ≥ 0, 0 ≤ h t u)
    (hh_le : ∀ t ≥ 0, ∀ u ≥ 0, h t u ≤ q u)
    (hh_anti : ∀ t ≥ 0, AntitoneOn (h t) (Ici 0))
    (hh_lim : ∀ c > 0, Tendsto (fun t ↦ h t (c * t) / q t) atTop
      (𝓝 ((c + lam ^ (-γ)) ^ (-α / γ)))) :
    Tendsto
      (fun t ↦ (∫ u in (0 : ℝ)..t, r (t - u) * h t u) / (t * r t * q t))
      atTop
      (𝓝 (lam ^ α * ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (-α / γ))) := by
  have hη1 : η < 1 := by
    have hη_le : η ≤ α / γ := by
      by_contra h_gt; push Not at h_gt
      have h_log_lim : Tendsto
          (fun c : ℝ ↦ (α / γ) * (Real.log (c + lam ^ (-γ)) / Real.log c))
          atTop (𝓝 ((α / γ) * 1)) := by
        refine Tendsto.const_mul (α / γ) ?_
        have h_eq : ∀ᶠ c : ℝ in atTop,
            Real.log (c + lam ^ (-γ)) / Real.log c =
            1 + Real.log (1 + lam ^ (-γ) / c) / Real.log c := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with c hc
          have hc0 : 0 < c := zero_lt_one.trans hc
          have hlog0 : Real.log c ≠ 0 := (Real.log_pos hc).ne'
          have h_id : c + lam ^ (-γ) = c * (1 + lam ^ (-γ) / c) := by
            field_simp [hc0.ne']
          rw [h_id, Real.log_mul hc0.ne' (by positivity), add_div, div_self hlog0]
        have h_num : Tendsto (fun c : ℝ ↦ Real.log (1 + lam ^ (-γ) / c)) atTop
            (𝓝 (Real.log (1 + 0))) :=
          (Real.continuousAt_log (by norm_num)).tendsto.comp
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
        rw [add_zero, Real.log_one] at h_num
        have h_lim_sum : Tendsto (fun c : ℝ ↦ (1 : ℝ) + Real.log (1 + lam ^ (-γ) / c) / Real.log c)
            atTop (𝓝 ((1 : ℝ) + 0)) :=
          tendsto_const_nhds.add (h_num.div_atTop Real.tendsto_log_atTop)
        rw [add_zero] at h_lim_sum
        exact h_lim_sum.congr' (Filter.EventuallyEq.symm h_eq)
      rw [mul_one] at h_log_lim
      obtain ⟨c, hc1, h_lt_η⟩ := ((eventually_gt_atTop (1 : ℝ)).and
        (h_log_lim.eventually (Iio_mem_nhds h_gt))).exists
      have hc0 : 0 < c := zero_lt_one.trans hc1
      have h_le_pow : (c + lam ^ (-γ)) ^ (-α / γ) ≤ c ^ (-η) := by
        refine le_of_tendsto_of_tendsto (hh_lim c hc0) (hq.tendsto_div hc0) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ), hq.1] with t ht hqt
        exact div_le_div_of_nonneg_right (hh_le t ht.le (c * t) (mul_nonneg hc0.le ht.le)) hqt.le
      have h_log_le := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) h_le_pow
      rw [Real.log_rpow (by positivity : 0 < c + lam ^ (-γ)), Real.log_rpow hc0] at h_log_le
      have h_le1 : η ≤ (α / γ) * (Real.log (c + lam ^ (-γ)) / Real.log c) := by
        have h_neg : -α / γ = -(α / γ) := by ring
        rw [mul_div_assoc', le_div_iff₀ (Real.log_pos hc1)]
        rw [h_neg, neg_mul, neg_mul] at h_log_le
        linarith
      exact absurd (h_le1.trans_lt h_lt_η) (lt_irrefl η)
    exact hη_le.trans_lt hαγ
  let g_lim : ℝ → ℝ := fun v ↦ (1 - v) ^ (-θ) * (v + lam ^ (-γ)) ^ (-α / γ)
  have h_target_eq :
      lam ^ α * ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (-α / γ) =
      ∫ v in (0 : ℝ)..1, g_lim v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hv
    dsimp only [g_lim]
    rw [rpow_add_inv_eq hlam hγ.ne' hv.1.le]
    ring
  rw [h_target_eq]
  set I_target : ℝ := ∫ v in (0 : ℝ)..1, g_lim v
  have hg_int : IntervalIntegrable g_lim volume 0 1 := by
    have h_dom : IntervalIntegrable (fun v : ℝ ↦ (1 - v) ^ (-θ) * lam ^ α) volume 0 1 := by
      have h1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (-θ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1' : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (-θ)) volume 0 1 := by
        simpa only [sub_self, sub_zero] using (h1.comp_sub_left 1).symm
      exact h1'.mul_const (lam ^ α)
    have h_meas : AEStronglyMeasurable g_lim (volume.restrict (uIoc 0 1)) := by
      have hm : Measurable g_lim :=
        ((measurable_const.sub measurable_id).pow_const (-θ)).mul
          ((measurable_id.add measurable_const).pow_const (-α / γ))
      exact hm.aestronglyMeasurable
    refine h_dom.mono_fun' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [uIoc_of_le zero_le_one] at hv
    have h1v : 0 ≤ 1 - v := by linarith [hv.2]
    have h_pos1 : 0 < lam ^ (-γ) := Real.rpow_pos_of_pos hlam (-γ)
    have h_pow_nn : 0 ≤ (v + lam ^ (-γ)) ^ (-α / γ) :=
      Real.rpow_nonneg (add_pos_of_nonneg_of_pos hv.1.le h_pos1).le _
    have h_pow_le : (v + lam ^ (-γ)) ^ (-α / γ) ≤ lam ^ α := by
      have h1 : lam ^ (-γ) ≤ v + lam ^ (-γ) := le_add_of_nonneg_left hv.1.le
      have h2' : (v + lam ^ (-γ)) ^ (-α / γ) ≤ (lam ^ (-γ)) ^ (-α / γ) := by
        simpa only [neg_div] using
          Real.rpow_le_rpow_of_nonpos h_pos1 h1 (neg_nonpos.mpr (div_pos hα hγ).le)
      have h3 : (lam ^ (-γ)) ^ (-α / γ) = lam ^ α := by
        rw [← Real.rpow_mul hlam.le, show -γ * (-α / γ) = α by field_simp [hγ.ne']]
      exact h2'.trans_eq h3
    dsimp only [g_lim]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1v _) h_pow_nn)]
    exact mul_le_mul_of_nonneg_left h_pow_le (Real.rpow_nonneg h1v _)
  let a : ℝ := 1 - η
  let b : ℝ := 1 - θ
  have ha : 0 < a := sub_pos.mpr hη1
  have hb : 0 < b := sub_pos.mpr hθ1
  have h_tendsto_delta : Tendsto
      (fun δ : ℝ ↦ 2 ^ (1 + θ) * (δ ^ a / a) + (lam ^ α + 1) * (δ ^ b / b) +
        |(∫ v in δ..(1 - δ), g_lim v) - I_target|)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ 2 ^ (1 + θ) * (δ ^ a / a)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ δ ^ a) 0 :=
        continuous_id.continuousAt.rpow_const (Or.inr ha.le)
      have h0 : Tendsto (fun δ : ℝ ↦ 2 ^ (1 + θ) * (δ ^ a / a)) (𝓝 0)
          (𝓝 (2 ^ (1 + θ) * (0 ^ a / a))) :=
        ((hc.tendsto.div_const a).const_mul _)
      rw [Real.zero_rpow ha.ne', zero_div, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ (lam ^ α + 1) * (δ ^ b / b)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ δ ^ b) 0 :=
        continuous_id.continuousAt.rpow_const (Or.inr hb.le)
      have h0 : Tendsto (fun δ : ℝ ↦ (lam ^ α + 1) * (δ ^ b / b)) (𝓝 0)
          (𝓝 ((lam ^ α + 1) * (0 ^ b / b))) :=
        ((hc.tendsto.div_const b).const_mul _)
      rw [Real.zero_rpow hb.ne', zero_div, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun δ : ℝ ↦ |(∫ v in δ..(1 - δ), g_lim v) - I_target|) (𝓝[>] 0) (𝓝 0) := by
      let G : ℝ → ℝ := fun x ↦ ∫ v in (0 : ℝ)..x, g_lim v
      have hG_cont : ContinuousOn G (Icc 0 1) :=
        (intervalIntegral.continuousOn_primitive_interval (by
          rw [uIcc_of_le zero_le_one]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hg_int)).mono
          Icc_subset_uIcc
      have hG0 : G 0 = 0 := intervalIntegral.integral_same
      have hG1 : G 1 = I_target := rfl
      have h_eq : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
          ∫ v in δ..(1 - δ), g_lim v = G (1 - δ) - G δ := fun δ hδ ↦ by
        have hsub1 : uIcc 0 δ ⊆ uIcc 0 1 :=
          uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hδ.1.le, by linarith [hδ.2]⟩)
        have hsub2 : uIcc δ (1 - δ) ⊆ uIcc 0 (1 - δ) :=
          uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hδ.1.le, by linarith [hδ.2]⟩)
        have hsub3 : uIcc 0 (1 - δ) ⊆ uIcc 0 1 :=
          uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          (hg_int.mono_set hsub1) (hg_int.mono_set (hsub2.trans hsub3))
        dsimp only [G]; linarith
      have h_sub_lim : Tendsto (fun δ : ℝ ↦ G (1 - δ) - G δ) (𝓝[>] 0) (𝓝 (I_target - 0)) := by
        have h_right_lim : Tendsto (fun δ : ℝ ↦ G (1 - δ)) (𝓝[>] 0) (𝓝 I_target) := by
          rw [← hG1]
          refine (hG_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp ?_
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc0 : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[>] 0) (𝓝 (1 - 0)) :=
              (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            rw [sub_zero] at hc0; exact hc0
          · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
            exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
        have h_left_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
          have h_nhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := fun s hs ↦ by
            obtain ⟨u, hu_open, hu0, hus⟩ := mem_nhdsWithin.mp hs
            exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hu_open.mem_nhds hu0))
              (Ioo_mem_nhdsGT zero_lt_one)) fun x hx ↦ hus ⟨hx.1, Ioo_subset_Icc_self hx.2⟩
          have h0 := (hG_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left h_nhds_le
          rwa [hG0] at h0
        exact h_right_lim.sub h_left_lim
      rw [sub_zero] at h_sub_lim
      have h_abs := (h_sub_lim.sub_const I_target).abs
      rw [sub_self, abs_zero] at h_abs
      refine h_abs.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      rw [h_eq δ hδ]
    simpa using (h1.add h2).add h3
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨d, hd0, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_tendsto_delta (ε / 3) (by positivity)
  let δ : ℝ := min (d / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hd0) (by norm_num)
  have hδ1 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_small := hd hδ0 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hd0))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hδ_small
  have hδ_le : δ ≤ 1 - δ := by linarith
  have h_mid_dct : Tendsto
      (fun t ↦ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t))
      atTop (𝓝 (∫ v in δ..(1 - δ), g_lim v)) := by
    let μ : Measure ℝ := volume.restrict (Ioc δ (1 - δ))
    let F : ℝ → ℝ → ℝ := fun t v ↦ (r (t * (1 - v)) / r t) * (h t (t * v) / q t)
    let M_r : ℝ := max (δ ^ (-θ)) ((1 - δ) ^ (-θ)) + 1
    let M_h : ℝ := (δ + lam ^ (-γ)) ^ (-α / γ) + 1
    let bound : ℝ → ℝ := fun _ ↦ M_r * M_h
    have hM_r_pos : 0 ≤ M_r := by
      have : 0 < δ ^ (-θ) := Real.rpow_pos_of_pos hδ0 _
      linarith [le_max_left (δ ^ (-θ)) ((1 - δ) ^ (-θ))]
    have h_bound_int : Integrable bound μ := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hF_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) μ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      let h_ext : ℝ → ℝ := fun u ↦ if 0 ≤ u then h t u else h t 0
      have h_ext_anti : Antitone h_ext := fun x y hxy ↦ by
        dsimp only [h_ext]; split_ifs with hy hx hx
        · exact hh_anti t ht.le hx hy hxy
        · exact hh_anti t ht.le le_rfl hy hy
        · exact absurd (hx.trans hxy) hy
        · exact le_rfl
      have h_ext_meas : Measurable h_ext := h_ext_anti.measurable
      have hm_prod : Measurable (fun v : ℝ ↦ (r (t * (1 - v)) / r t) * (h_ext (t * v) / q t)) :=
        ((hr_meas.comp (measurable_id.const_sub 1 |>.const_mul t)).div_const _).mul
          ((h_ext_meas.comp (measurable_id.const_mul t)).div_const _)
      refine hm_prod.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have htv : 0 ≤ t * v := mul_nonneg ht.le (hδ0.trans hv.1).le
      dsimp only [F, h_ext]
      rw [ite_eq_left htv]
    have h_unif_r : TendstoUniformlyOn (fun t c ↦ r (c * t) / r t) (fun c ↦ c ^ (-θ)) atTop
        (Icc δ (1 - δ)) :=
      hr.tendstoUniformlyOn_div hr_meas hδ0
    have hF_le : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖F t v‖ ≤ bound v := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hq.1,
        Metric.tendstoUniformlyOn_iff.mp h_unif_r 1 zero_lt_one,
        eventually_atTop.mpr (Metric.tendsto_atTop.mp (hh_lim δ hδ0) 1 zero_lt_one)]
        with t ht hqt hunif_r hδ_b
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv_mem : v ∈ Icc δ (1 - δ) := Ioc_subset_Icc_self hv
      have h1v_mem : 1 - v ∈ Icc δ (1 - δ) := ⟨by linarith [hv_mem.2], by linarith [hv_mem.1]⟩
      have hdr := hunif_r (1 - v) h1v_mem
      rw [Real.dist_eq, abs_sub_comm] at hdr
      have hr_le : |r (t * (1 - v)) / r t| ≤ M_r := by
        rw [mul_comm (1 - v) t] at hdr
        have h1 : |r (t * (1 - v)) / r t| ≤ |(1 - v) ^ (-θ)| + 1 := by
          have := abs_sub_abs_le_abs_sub (r (t * (1 - v)) / r t) ((1 - v) ^ (-θ))
          linarith
        have h2 : |(1 - v) ^ (-θ)| ≤ max (δ ^ (-θ)) ((1 - δ) ^ (-θ)) := by
          rw [abs_of_pos (Real.rpow_pos_of_pos (hδ0.trans_le h1v_mem.1) _)]
          exact le_max_of_le_left
            (Real.rpow_le_rpow_of_nonpos hδ0 h1v_mem.1 (neg_nonpos.mpr hθ0.le))
        linarith
      have hh_b : |h t (t * v) / q t| ≤ M_h := by
        have hnn : 0 ≤ h t (t * v) / q t :=
          div_nonneg (hh_nn t ht.le _ (mul_nonneg ht.le (hδ0.trans hv.1).le)) hqt.le
        rw [abs_of_nonneg hnn]
        have h1 : h t (t * v) ≤ h t (δ * t) := by
          rw [mul_comm t v]
          exact hh_anti t ht.le (mul_nonneg hδ0.le ht.le)
            (mul_nonneg (hδ0.trans hv.1).le ht.le) (mul_le_mul_of_nonneg_right hv.1.le ht.le)
        rw [Real.dist_eq] at hδ_b
        have h2 : h t (δ * t) / q t ≤ M_h := by linarith [(abs_lt.mp hδ_b).2]
        exact (div_le_div_of_nonneg_right h1 hqt.le).trans h2
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hr_le hh_b (abs_nonneg _) hM_r_pos
    have hF_lim : ∀ᵐ v ∂μ, Tendsto (fun t ↦ F t v) atTop (𝓝 (g_lim v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv0 : 0 < v := hδ0.trans hv.1
      have h1v0 : 0 < 1 - v := by linarith [hv.2]
      have h_lim_v := (hh_lim v hv0).congr fun t ↦ by rw [mul_comm v t]
      exact ((hr.tendsto_div h1v0).congr fun t ↦ by rw [mul_comm (1 - v) t]).mul h_lim_v
    have h_dct :=
      tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le h_bound_int hF_lim
    rw [intervalIntegral.integral_of_le hδ_le]
    refine h_dct.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hr.1, hq.1] with t ht hrt hqt
    change ∫ v in Ioc δ (1 - δ), F t v =
      (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t)
    symm
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (f := fun u ↦ r (t - u) * h t u) (a := δ) (b := 1 - δ) t
    rw [mul_comm t δ, mul_comm t (1 - δ)] at hcomp
    rw [← hcomp, smul_eq_mul, intervalIntegral.integral_of_le hδ_le]
    have h_eq : ∫ v in Ioc δ (1 - δ), r (t - t * v) * h t (t * v) =
        ∫ v in Ioc δ (1 - δ), (r t * q t) * F t v :=
      setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by
        dsimp only [F]
        rw [show t - t * v = t * (1 - v) by ring]
        field_simp [hrt.ne', hqt.ne']
    rw [h_eq, MeasureTheory.integral_const_mul]
    field_simp [ht.ne', hrt.ne', hqt.ne']
  have h_left_q := eventually_left_convolution_bounds hθ0 hr_meas hr_loc hr hq_anti hq_nn
    hδ0 hδ1 zero_lt_one
  have h_Q_div := tendsto_primitive_scaled_div_of_lt_one hη1 hq_loc hq hδ0
  have h_R_div := tendsto_primitive_scaled_div_of_lt_one hθ1 hr_loc hr hδ0
  have h_unif_right : TendstoUniformlyOn (fun t c ↦ r (c * t) / r t) (fun c ↦ c ^ (-θ)) atTop
      (Icc (1 - δ) 1) :=
    hr.tendstoUniformlyOn_div hr_meas (by linarith : (0 : ℝ) < 1 - δ)
  have h_lim_1δ := hh_lim (1 - δ) (by linarith)
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  let Q : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, q u
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hr.1.and <| hq.1.and <| h_left_q.and <|
    (Metric.tendstoUniformlyOn_iff.mp h_unif_right 1 zero_lt_one).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_lim_1δ (1 / 2) (by norm_num))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_mid_dct (ε / 3) (by positivity))).and <|
    (eventually_atTop.mpr
      (Metric.tendsto_atTop.mp h_Q_div (ε / (12 * 2 ^ (1 + θ))) (by positivity))).and
    (eventually_atTop.mpr
      (Metric.tendsto_atTop.mp h_R_div (ε / (12 * (lam ^ α + 1))) (by positivity)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hrt, hqt, ⟨_, hl_hi⟩, hunif_r, h1δ_b, hmd, hQd, hRd⟩ := hT t ht
  have hden_pos : 0 < t * r t * q t := mul_pos (mul_pos ht_pos hrt) hqt
  have hint_all := convolution_intervalIntegrable hr_meas hr_loc
    (hh_anti t ht_pos.le) (hh_nn t ht_pos.le) ht_pos.le
  have h_split := split_three_intervals (a := δ * t) (b := (1 - δ) * t) hint_all
    (mul_nonneg hδ0.le ht_pos.le)
    (mul_le_mul_of_nonneg_right (by linarith) ht_pos.le)
    (mul_le_of_le_one_left ht_pos.le (by linarith))
  rw [Real.dist_eq] at hmd hQd hRd ⊢
  have h_left_nn : 0 ≤ (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) :=
    div_nonneg (intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦
      mul_nonneg (hr_nn _
        (by linarith [hu.2, mul_le_of_le_one_left ht_pos.le (by linarith : δ ≤ 1)]))
        (hh_nn t ht_pos.le u hu.1)) hden_pos.le
  have h_right_nn : 0 ≤ (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t) := by
    have hle : (1 - δ) * t ≤ t := by nlinarith
    exact div_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
      mul_nonneg (hr_nn _ (by linarith [hu.2]))
        (hh_nn t ht_pos.le u
          (by linarith [hu.1, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) ht_pos.le])))
      hden_pos.le
  have h_left_lt : (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) <
      2 ^ (1 + θ) * (δ ^ a / a) + ε / 6 := by
    have h_mem1 : δ * t ∈ uIcc 0 t :=
      Icc_subset_uIcc (a := (0 : ℝ)) (b := t)
        ⟨mul_nonneg hδ0.le ht_pos.le, mul_le_of_le_one_left ht_pos.le (by linarith)⟩
    have h_le_q : ∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u ≤
        ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u := by
      refine intervalIntegral.integral_mono_on (mul_nonneg hδ0.le ht_pos.le)
        (hint_all.mono_set (uIcc_subset_uIcc_left h_mem1))
        ((convolution_intervalIntegrable hr_meas hr_loc hq_anti hq_nn ht_pos.le).mono_set
          (uIcc_subset_uIcc_left h_mem1))
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left (hh_le t ht_pos.le u hu.1)
        (hr_nn _ (by linarith [hu.2, mul_le_of_le_one_left ht_pos.le (by linarith : δ ≤ 1)]))
    have h_pow_θ : (1 - δ) ^ (-θ) ≤ 2 ^ θ := by
      have h2 : (2 : ℝ) ^ θ = (2⁻¹ : ℝ) ^ (-θ) := by
        rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      rw [h2]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (neg_nonpos.mpr hθ0.le)
    have h2θ : (1 + 1) * (1 - δ) ^ (-θ) ≤ 2 ^ (1 + θ) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; linarith
    have hQ_nn : 0 ≤ Q (δ * t) :=
      intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦ hq_nn u hu.1
    have h1 : (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) ≤
        2 ^ (1 + θ) * (Q (δ * t) / (t * q t)) := by
      have h_eq : 2 ^ (1 + θ) * (Q (δ * t) / (t * q t)) =
          (2 ^ (1 + θ) * (r t * Q (δ * t))) / (t * r t * q t) := by
        dsimp only [Q]; field_simp [ht_pos.ne', hrt.ne', hqt.ne']
      rw [h_eq]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      exact h_le_q.trans (hl_hi.trans (mul_le_mul_of_nonneg_right h2θ (mul_nonneg hrt.le hQ_nn)))
    have h2 : Q (δ * t) / (t * q t) < δ ^ a / a + ε / (12 * 2 ^ (1 + θ)) := by
      dsimp only [Q, a]; linarith [(abs_lt.mp hQd).2]
    have h2pos : (0 : ℝ) < 2 ^ (1 + θ) := Real.rpow_pos_of_pos two_pos _
    calc (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t)
        ≤ 2 ^ (1 + θ) * (Q (δ * t) / (t * q t)) := h1
      _ < 2 ^ (1 + θ) * (δ ^ a / a + ε / (12 * 2 ^ (1 + θ))) :=
          mul_lt_mul_of_pos_left h2 h2pos
      _ = 2 ^ (1 + θ) * (δ ^ a / a) + ε / 12 := by field_simp [h2pos.ne']
      _ < 2 ^ (1 + θ) * (δ ^ a / a) + ε / 6 := by linarith
  have h_right_lt : (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t) <
      (lam ^ α + 1) * (δ ^ b / b) + ε / 6 := by
    have hle : (1 - δ) * t ≤ t := by nlinarith
    have h1δ_nn : 0 ≤ (1 - δ) * t := mul_nonneg (by linarith) ht_pos.le
    have h_mem2 : (1 - δ) * t ∈ uIcc 0 t :=
      Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h1δ_nn, hle⟩
    have h_h_le : ∀ u ≥ (1 - δ) * t, h t u ≤ (lam ^ α + 1) * q t := fun u hu ↦ by
      have h1 : h t u ≤ h t ((1 - δ) * t) :=
        hh_anti t ht_pos.le h1δ_nn (h1δ_nn.trans hu) hu
      rw [Real.dist_eq] at h1δ_b
      have h2 : h t ((1 - δ) * t) / q t < (1 - δ + lam ^ (-γ)) ^ (-α / γ) + 1 / 2 := by
        linarith [(abs_lt.mp h1δ_b).2]
      have h3 : (1 - δ + lam ^ (-γ)) ^ (-α / γ) ≤ lam ^ α := by
        have h_pos1 : 0 < lam ^ (-γ) := Real.rpow_pos_of_pos hlam (-γ)
        have h_le1 : lam ^ (-γ) ≤ (1 - δ) + lam ^ (-γ) := le_add_of_nonneg_left (by linarith)
        have h_pow : (1 - δ + lam ^ (-γ)) ^ (-α / γ) ≤ (lam ^ (-γ)) ^ (-α / γ) := by
          simpa only [neg_div] using
            Real.rpow_le_rpow_of_nonpos h_pos1 h_le1 (neg_nonpos.mpr (div_pos hα hγ).le)
        have h_id : (lam ^ (-γ)) ^ (-α / γ) = lam ^ α := by
          rw [← Real.rpow_mul hlam.le, show -γ * (-α / γ) = α by field_simp [hγ.ne']]
        exact h_pow.trans_eq h_id
      exact h1.trans ((div_le_iff₀ hqt).mp (by linarith))
    have hint_r : IntervalIntegrable (fun u ↦ r (t - u)) volume ((1 - δ) * t) t :=
      intervalIntegrable_sub_left_of_locallyIntegrableOn hr_loc h1δ_nn hle
    have h_int_r : ∫ u in ((1 - δ) * t)..t, r (t - u) = R (δ * t) := by
      have hcomp := intervalIntegral.integral_comp_sub_left r t (a := (1 - δ) * t) (b := t)
      rw [show t - (1 - δ) * t = δ * t by ring, sub_self] at hcomp
      exact hcomp
    have h_int_le : ∫ u in ((1 - δ) * t)..t, r (t - u) * h t u ≤
        ∫ u in ((1 - δ) * t)..t, r (t - u) * ((lam ^ α + 1) * q t) := by
      refine intervalIntegral.integral_mono_on hle
        (hint_all.mono_set (uIcc_subset_uIcc_right h_mem2))
        (hint_r.mul_const _) fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left (h_h_le u hu.1) (hr_nn _ (by linarith [hu.2]))
    rw [intervalIntegral.integral_mul_const, h_int_r] at h_int_le
    have h1 : (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t) ≤
        (lam ^ α + 1) * (R (δ * t) / (t * r t)) := by
      have h_eq : (lam ^ α + 1) * (R (δ * t) / (t * r t)) =
          (R (δ * t) * ((lam ^ α + 1) * q t)) / (t * r t * q t) := by
        dsimp only [R]; field_simp [ht_pos.ne', hrt.ne', hqt.ne']
      rw [h_eq]
      exact div_le_div_of_nonneg_right h_int_le hden_pos.le
    have h2 : R (δ * t) / (t * r t) < δ ^ b / b + ε / (12 * (lam ^ α + 1)) := by
      dsimp only [R, b]; linarith [(abs_lt.mp hRd).2]
    have hpos : 0 < lam ^ α + 1 := by positivity
    calc (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t)
        ≤ (lam ^ α + 1) * (R (δ * t) / (t * r t)) := h1
      _ < (lam ^ α + 1) * (δ ^ b / b + ε / (12 * (lam ^ α + 1))) :=
          mul_lt_mul_of_pos_left h2 hpos
      _ = (lam ^ α + 1) * (δ ^ b / b) + ε / 12 := by field_simp [hpos.ne']
      _ < (lam ^ α + 1) * (δ ^ b / b) + ε / 6 := by linarith
  rw [h_split, add_div, add_div]
  have h_tri :
      |(∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) +
        (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t) +
        (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t) - I_target| ≤
      (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) +
      (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t) +
      |(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t) -
        ∫ v in δ..(1 - δ), g_lim v| +
      |(∫ v in δ..(1 - δ), g_lim v) - I_target| := by
    calc |(∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) +
          (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t) +
          (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t) - I_target|
        = |((∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) +
            (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t)) +
            (((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t) -
              ∫ v in δ..(1 - δ), g_lim v) + ((∫ v in δ..(1 - δ), g_lim v) - I_target))| := by
            congr 1; ring
      _ ≤ |(∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) +
            (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t)| +
            |((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t) -
              ∫ v in δ..(1 - δ), g_lim v) + ((∫ v in δ..(1 - δ), g_lim v) - I_target)| :=
            abs_add_le _ _
      _ ≤ (|(∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t)| +
            |(∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t)|) +
            (|(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t) -
              ∫ v in δ..(1 - δ), g_lim v| + |(∫ v in δ..(1 - δ), g_lim v) - I_target|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = (∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u) / (t * r t * q t) +
            (∫ u in ((1 - δ) * t)..t, r (t - u) * h t u) / (t * r t * q t) +
            |(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * h t u) / (t * r t * q t) -
              ∫ v in δ..(1 - δ), g_lim v| +
            |(∫ v in δ..(1 - δ), g_lim v) - I_target| := by
            rw [abs_of_nonneg h_left_nn, abs_of_nonneg h_right_nn]; ring
  linarith

/-- Parameterized convolution limit in the stable regime $0 < \theta < 1$,
$t r(t) q(t) \to \infty$:
$$\lim_{t \to \infty} \int_0^t r(t - u) h(t, u)\,\mathrm{d}u = \lambda^\alpha.$$ -/
theorem tendsto_convolution_stable_regime {r : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {θ α lam : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (_hα : 0 < α) (hlam : 0 < lam)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hh_nn : ∀ t ≥ 0, ∀ u ≥ 0, 0 ≤ h t u)
    (hh_anti : ∀ t ≥ 0, AntitoneOn (h t) (Ici 0))
    (hh_zero : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * h t 0) atTop (𝓝 (lam ^ α)))
    (hh_lim : ∀ c ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * h t (c * t)) atTop (𝓝 (lam ^ α))) :
    Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * h t u) atTop (𝓝 (lam ^ α)) := by
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  have hR_pos : ∀ᶠ t in atTop, 0 < R t := eventually_pos_primitive_of_rv hr_loc hr_nn hr
  have hR_rv : IsRegularlyVarying R (1 - θ) := by
    let L : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
    have hL_sv : IsSlowlyVarying L :=
      ((isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hr).congr
        ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
          dsimp only [L]; rw [ite_eq_left ht, neg_neg]))
    exact isRegularlyVarying_integral_of_lt_one hθ1 hL_sv hr_loc fun t ht ↦ by
      dsimp only [L]; rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel,
        Real.rpow_zero, one_mul]
  have h_tendsto_delta : Tendsto
      (fun δ : ℝ ↦ 8 * (1 - δ) ^ (-θ) * (1 - θ) * lam ^ α * δ +
        (1 - (1 - δ) ^ (1 - θ)) * lam ^ α)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ 8 * (1 - δ) ^ (-θ) * (1 - θ) * lam ^ α * δ)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ 8 * (1 - δ) ^ (-θ) * (1 - θ) * lam ^ α * δ) 0 := by
        refine ContinuousAt.mul (ContinuousAt.mul_const (ContinuousAt.mul_const
          (ContinuousAt.const_mul
            ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))) 8)
          (1 - θ)) (lam ^ α)) continuousAt_id
      have h0 := hc.tendsto
      simp only [sub_zero, Real.one_rpow, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ (1 - (1 - δ) ^ (1 - θ)) * lam ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ (1 - (1 - δ) ^ (1 - θ)) * lam ^ α) 0 :=
        (continuousAt_const.sub ((continuous_const.sub continuous_id).continuousAt.rpow_const
          (Or.inl (by norm_num)))).mul_const _
      have h0 := hc.tendsto
      simp only [sub_zero, Real.one_rpow, sub_self, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using h1.add h2
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right _ _
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨d, hd0, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_tendsto_delta (ε₀ / 3) (by positivity)
  let δ : ℝ := min (d / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hd0) (by norm_num)
  have hδ1 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_small := hd hδ0 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hd0))
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_le : (1 - δ) ^ (1 - θ) ≤ 1 :=
    Real.rpow_le_one h1δ_pos.le (by linarith) (sub_pos.mpr hθ1).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have hpow_pos : 0 < (1 - δ) ^ (-θ) := Real.rpow_pos_of_pos h1δ_pos _
    have hlam_pos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam _
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
    nlinarith [mul_pos (mul_pos hpow_pos h1θ_pos) (mul_pos hlam_pos hδ0),
      mul_nonneg (sub_nonneg.mpr h1δ_le) hlam_pos.le])] at hδ_small
  have h_unif : TendstoUniformlyOn (fun t c ↦ r (c * t) / r t) (fun c ↦ c ^ (-θ)) atTop
      (Icc (1 - δ) 1) :=
    hr.tendstoUniformlyOn_div hr_meas h1δ_pos
  have h_R_div := hR_rv.tendsto_div h1δ_pos
  have h_tr_R := tendsto_primitive_scaled_div_of_lt_one hθ1 hr_loc hr zero_lt_one
  have h_tr_lim : Tendsto (fun t ↦ t * r t / R t) atTop (𝓝 (1 - θ)) := by
    have h1 : Tendsto (fun t ↦ (R t / (t * r t))⁻¹) atTop (𝓝 ((1 ^ (1 - θ) / (1 - θ))⁻¹)) :=
      (h_tr_R.congr fun t ↦ by rw [one_mul]).inv₀
        (by rw [Real.one_rpow, one_div]; exact inv_ne_zero (sub_pos.mpr hθ1).ne')
    rw [Real.one_rpow, one_div, inv_inv] at h1
    exact h1.congr fun t ↦ by rw [inv_div]
  have h_lim_1 := hh_lim 1 ⟨zero_lt_one, le_rfl⟩
  simp only [one_mul] at h_lim_1
  have h_lim_δ := hh_lim δ ⟨hδ0, hδ1.le.trans (by norm_num)⟩
  let η₁ : ℝ := min (ε₀ / 6) (ε₀ / (6 * ((1 - δ) ^ (1 - θ) + 1)))
  have hη₁ : 0 < η₁ := by
    have hpos : 0 < (1 - δ) ^ (1 - θ) + 1 := by positivity
    exact lt_min (by positivity) (div_pos hε₀ (by positivity))
  let η₂ : ℝ := min (ε₀ / 6) (ε₀ / (6 * (lam ^ α + 1)))
  have hη₂ : 0 < η₂ := by
    have hpos : 0 < lam ^ α + 1 := by positivity
    exact lt_min (by positivity) (div_pos hε₀ (by positivity))
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hR_pos.and <| hr.1.and <|
    (Metric.tendstoUniformlyOn_iff.mp h_unif 1 zero_lt_one).and <|
    (eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hh_zero (lam ^ α) (Real.rpow_pos_of_pos hlam _))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_tr_lim (1 - θ) (sub_pos.mpr hθ1))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_lim_1 η₁ hη₁)).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_lim_δ η₁ hη₁)).and
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_R_div η₂ hη₂))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hRt, hrt, hunif, hz_b, htr_b, h1_d, hδ_d, hR_d⟩ := hT t ht
  have hint_all := convolution_intervalIntegrable hr_meas hr_loc
    (hh_anti t ht_pos.le) (hh_nn t ht_pos.le) ht_pos.le
  have h_mem : δ * t ∈ uIcc 0 t :=
    Icc_subset_uIcc (a := (0 : ℝ)) (b := t)
      ⟨mul_nonneg hδ0.le ht_pos.le, mul_le_of_le_one_left ht_pos.le (by linarith)⟩
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (uIcc_subset_uIcc_left h_mem))
    (hint_all.mono_set (uIcc_subset_uIcc_right h_mem))
  have h_left_nn : 0 ≤ ∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u :=
    intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦
      mul_nonneg (hr_nn _
        (by linarith [hu.2, mul_le_of_le_one_left ht_pos.le (by linarith : δ ≤ 1)]))
        (hh_nn t ht_pos.le u hu.1)
  have h_left_lt : ∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u <
      8 * (1 - δ) ^ (-θ) * (1 - θ) * lam ^ α * δ := by
    have h_r_le : ∀ u ∈ uIoc 0 (δ * t), r (t - u) ≤ 2 * (1 - δ) ^ (-θ) * r t := by
      intro u hu
      rw [uIoc_of_le (mul_nonneg hδ0.le ht_pos.le)] at hu
      let c : ℝ := (t - u) / t
      have hc_mem : c ∈ Icc (1 - δ) 1 :=
        ⟨by rw [le_div_iff₀ ht_pos]; nlinarith [hu.2], by rw [div_le_one ht_pos]; linarith [hu.1]⟩
      have hd := hunif c hc_mem
      rw [Real.dist_eq, abs_sub_comm, div_mul_cancel₀ _ ht_pos.ne'] at hd
      have h1 : r (t - u) / r t ≤ c ^ (-θ) + 1 := (abs_lt.mp hd).2 |> fun h ↦ by linarith
      have h2 : c ^ (-θ) ≤ (1 - δ) ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos h1δ_pos hc_mem.1 (neg_nonpos.mpr hθ0.le)
      have h3 : 1 ≤ (1 - δ) ^ (-θ) := by
        simpa using Real.rpow_le_rpow_of_nonpos h1δ_pos (by linarith : 1 - δ ≤ 1)
          (neg_nonpos.mpr hθ0.le)
      exact (div_le_iff₀ hrt).mp (by linarith)
    have h_h_le : ∀ u ≥ 0, h t u ≤ h t 0 := fun u hu ↦
      hh_anti t ht_pos.le le_rfl hu hu
    have h_int_le : ∫ u in (0 : ℝ)..(δ * t), r (t - u) * h t u ≤
        ∫ u in (0 : ℝ)..(δ * t), (2 * (1 - δ) ^ (-θ) * r t) * h t 0 := by
      refine intervalIntegral.integral_mono_on (mul_nonneg hδ0.le ht_pos.le)
        (hint_all.mono_set (uIcc_subset_uIcc_left h_mem)) intervalIntegrable_const
        fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · have h0_le : r t ≤ 2 * (1 - δ) ^ (-θ) * r t := by
          have h1 : (1 : ℝ) ≤ 2 * (1 - δ) ^ (-θ) := by
            have : (1 : ℝ) ≤ (1 - δ) ^ (-θ) := by
              simpa using Real.rpow_le_rpow_of_nonpos h1δ_pos (by linarith : 1 - δ ≤ 1)
                (neg_nonpos.mpr hθ0.le)
            linarith
          exact le_mul_of_one_le_left hrt.le h1
        simpa only [sub_zero] using
          mul_le_mul h0_le (h_h_le 0 le_rfl) (hh_nn t ht_pos.le 0 le_rfl)
            (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) hrt.le)
      · have hu' : u ∈ uIoc 0 (δ * t) := (uIoc_of_le (mul_nonneg hδ0.le ht_pos.le)).symm ▸
          ⟨hu_pos, hu.2⟩
        exact mul_le_mul (h_r_le u hu') (h_h_le u hu.1) (hh_nn t ht_pos.le u hu.1) (by positivity)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int_le
    rw [Real.dist_eq] at hz_b htr_b
    have hRh0 : R t * h t 0 < 2 * lam ^ α := by dsimp only [R]; linarith [(abs_lt.mp hz_b).2]
    have htr : t * r t / R t < 2 * (1 - θ) := by dsimp only [R]; linarith [(abs_lt.mp htr_b).2]
    have h_eq : (δ * t) * ((2 * (1 - δ) ^ (-θ) * r t) * h t 0) =
        2 * (1 - δ) ^ (-θ) * δ * (t * r t / R t) * (R t * h t 0) := by
      have hRt' : ∫ u in (0 : ℝ)..t, r u ≠ 0 := hRt.ne'
      dsimp only [R]; field_simp [hRt']
    have h_prod_lt : 2 * (1 - δ) ^ (-θ) * δ * (t * r t / R t) * (R t * h t 0) <
        2 * (1 - δ) ^ (-θ) * δ * (2 * (1 - θ)) * (2 * lam ^ α) := by
      have h1 : 2 * (1 - δ) ^ (-θ) * δ * (t * r t / R t) <
          2 * (1 - δ) ^ (-θ) * δ * (2 * (1 - θ)) :=
        mul_lt_mul_of_pos_left htr (by positivity)
      exact mul_lt_mul'' h1 hRh0
        (mul_nonneg (by positivity) (div_nonneg (mul_nonneg ht_pos.le hrt.le) hRt.le))
        (mul_nonneg hRt.le (hh_nn t ht_pos.le 0 le_rfl))
    have h_ring : 2 * (1 - δ) ^ (-θ) * δ * (2 * (1 - θ)) * (2 * lam ^ α) =
        8 * (1 - δ) ^ (-θ) * (1 - θ) * lam ^ α * δ := by ring
    exact h_int_le.trans_lt (h_eq ▸ h_prod_lt.trans_eq h_ring)
  have h_right_bounds :
      (R t * h t t) * (R ((1 - δ) * t) / R t) ≤
        ∫ u in (δ * t)..t, r (t - u) * h t u ∧
      ∫ u in (δ * t)..t, r (t - u) * h t u ≤
        (R t * h t (δ * t)) * (R ((1 - δ) * t) / R t) := by
    have hle : δ * t ≤ t := by nlinarith
    have hint_r : IntervalIntegrable (fun u ↦ r (t - u)) volume (δ * t) t :=
      intervalIntegrable_sub_left_of_locallyIntegrableOn hr_loc (mul_nonneg hδ0.le ht_pos.le) hle
    have h_int_r : ∫ u in (δ * t)..t, r (t - u) = R ((1 - δ) * t) := by
      have hcomp := intervalIntegral.integral_comp_sub_left r t (a := δ * t) (b := t)
      rw [show t - δ * t = (1 - δ) * t by ring, sub_self] at hcomp
      exact hcomp
    have h_lo_int : ∫ u in (δ * t)..t, r (t - u) * h t t ≤
        ∫ u in (δ * t)..t, r (t - u) * h t u := by
      refine intervalIntegral.integral_mono_on hle (hint_r.mul_const _)
        (hint_all.mono_set (uIcc_subset_uIcc_right h_mem)) fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (hh_anti t ht_pos.le ((mul_nonneg hδ0.le ht_pos.le).trans hu.1) ht_pos.le hu.2)
        (hr_nn _ (by linarith [hu.2]))
    have h_hi_int : ∫ u in (δ * t)..t, r (t - u) * h t u ≤
        ∫ u in (δ * t)..t, r (t - u) * h t (δ * t) := by
      refine intervalIntegral.integral_mono_on hle
        (hint_all.mono_set (uIcc_subset_uIcc_right h_mem)) (hint_r.mul_const _)
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (hh_anti t ht_pos.le (mul_nonneg hδ0.le ht_pos.le)
          ((mul_nonneg hδ0.le ht_pos.le).trans hu.1) hu.1)
        (hr_nn _ (by linarith [hu.2]))
    rw [intervalIntegral.integral_mul_const, h_int_r] at h_lo_int h_hi_int
    have h_eq1 : R ((1 - δ) * t) * h t t = (R t * h t t) * (R ((1 - δ) * t) / R t) := by
      rw [mul_comm (R t) (h t t), mul_assoc, mul_div_cancel₀ _ hRt.ne', mul_comm]
    have h_eq2 : R ((1 - δ) * t) * h t (δ * t) =
        (R t * h t (δ * t)) * (R ((1 - δ) * t) / R t) := by
      rw [mul_comm (R t) (h t (δ * t)), mul_assoc, mul_div_cancel₀ _ hRt.ne', mul_comm]
    exact ⟨h_eq1 ▸ h_lo_int, h_hi_int.trans_eq h_eq2⟩
  rw [Real.dist_eq] at h1_d hδ_d hR_d ⊢
  have hR_le : R ((1 - δ) * t) / R t < (1 - δ) ^ (1 - θ) + η₂ := by
    linarith [(abs_lt.mp hR_d).2]
  have hR_div_nn : 0 ≤ R ((1 - δ) * t) / R t :=
    div_nonneg (intervalIntegral.integral_nonneg (mul_nonneg h1δ_pos.le ht_pos.le)
      fun u hu ↦ hr_nn u hu.1) hRt.le
  have h_η₁_le : η₁ ≤ ε₀ / 6 := min_le_left _ _
  have h_η₁_le2 : η₁ ≤ ε₀ / (6 * ((1 - δ) ^ (1 - θ) + 1)) := min_le_right _ _
  have h_η₂_le : η₂ ≤ ε₀ / (6 * (lam ^ α + 1)) := min_le_right _ _
  have h_upper_right : ∫ u in (δ * t)..t, r (t - u) * h t u < lam ^ α + ε₀ / 3 := by
    have h1 : R t * h t (δ * t) < lam ^ α + η₁ := by
      dsimp only [R]; linarith [(abs_lt.mp hδ_d).2]
    have h_prod : (R t * h t (δ * t)) * (R ((1 - δ) * t) / R t) <
        (lam ^ α + η₁) * ((1 - δ) ^ (1 - θ) + η₂) :=
      mul_lt_mul'' h1 hR_le
        (mul_nonneg hRt.le (hh_nn t ht_pos.le _ (mul_nonneg hδ0.le ht_pos.le))) hR_div_nn
    have hpos : 0 < lam ^ α + 1 := by positivity
    have h_le1 : η₁ ≤ 1 := by linarith
    have h_step : (lam ^ α + η₁) * ((1 - δ) ^ (1 - θ) + η₂) ≤ lam ^ α + ε₀ / 3 := by
      calc (lam ^ α + η₁) * ((1 - δ) ^ (1 - θ) + η₂)
          ≤ (lam ^ α + η₁) * (1 + η₂) := by gcongr
        _ = lam ^ α + η₁ + (lam ^ α + η₁) * η₂ := by ring
        _ ≤ lam ^ α + ε₀ / 6 + (lam ^ α + 1) * (ε₀ / (6 * (lam ^ α + 1))) := by gcongr
        _ = lam ^ α + ε₀ / 3 := by field_simp [hpos.ne']; ring
    exact h_right_bounds.2.trans_lt (h_prod.trans_le h_step)
  have h_lower_right : (1 - δ) ^ (1 - θ) * lam ^ α - ε₀ / 2 <
      ∫ u in (δ * t)..t, r (t - u) * h t u := by
    let A : ℝ := R t * h t t
    let B : ℝ := R ((1 - δ) * t) / R t
    let A₀ : ℝ := lam ^ α
    let B₀ : ℝ := (1 - δ) ^ (1 - θ)
    have hB_le : B ≤ B₀ + 1 := by
      have : η₂ ≤ 1 := (min_le_left _ _).trans (by linarith)
      linarith
    have h_term1 : |A - A₀| * B ≤ ε₀ / 6 := by
      have hpos : 0 < B₀ + 1 := by positivity
      calc |A - A₀| * B
          ≤ η₁ * (B₀ + 1) := mul_le_mul h1_d.le hB_le hR_div_nn hη₁.le
        _ ≤ (ε₀ / (6 * (B₀ + 1))) * (B₀ + 1) := by gcongr
        _ = ε₀ / 6 := by field_simp [hpos.ne']
    have h_term2 : A₀ * |B - B₀| ≤ ε₀ / 6 := by
      have hpos : 0 < A₀ + 1 := by positivity
      calc A₀ * |B - B₀|
          ≤ (A₀ + 1) * η₂ := mul_le_mul (by linarith) hR_d.le (abs_nonneg _) (by positivity)
        _ ≤ (A₀ + 1) * (ε₀ / (6 * (A₀ + 1))) := by gcongr
        _ = ε₀ / 6 := by field_simp [hpos.ne']
    have h_diff : |A * B - B₀ * A₀| ≤ ε₀ / 3 := by
      have h_id : A * B - B₀ * A₀ = (A - A₀) * B + A₀ * (B - B₀) := by ring
      rw [h_id]
      calc |(A - A₀) * B + A₀ * (B - B₀)|
          ≤ |(A - A₀) * B| + |A₀ * (B - B₀)| := abs_add_le _ _
        _ = |A - A₀| * B + A₀ * |B - B₀| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hR_div_nn,
                abs_of_nonneg (Real.rpow_pos_of_pos hlam _).le]
        _ ≤ ε₀ / 6 + ε₀ / 6 := add_le_add h_term1 h_term2
        _ = ε₀ / 3 := by ring
    have h_lt1 : B₀ * A₀ - ε₀ / 2 < A * B := by
      have := (abs_le.mp h_diff).1
      linarith
    exact h_lt1.trans_le h_right_bounds.1
  have h_delta1_lt : 8 * (1 - δ) ^ (-θ) * (1 - θ) * lam ^ α * δ < ε₀ / 3 := by
    have h_nn2 : 0 ≤ (1 - (1 - δ) ^ (1 - θ)) * lam ^ α :=
      mul_nonneg (sub_nonneg.mpr h1δ_le) (Real.rpow_pos_of_pos hlam _).le
    linarith
  have h_delta2_lt : (1 - (1 - δ) ^ (1 - θ)) * lam ^ α < ε₀ / 3 := by
    have h_nn1 : 0 ≤ 8 * (1 - δ) ^ (-θ) * (1 - θ) * lam ^ α * δ := by
      have hpow_pos : 0 < (1 - δ) ^ (-θ) := Real.rpow_pos_of_pos h1δ_pos _
      have hlam_pos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam _
      have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
      nlinarith [mul_pos (mul_pos hpow_pos h1θ_pos) (mul_pos hlam_pos hδ0)]
    linarith
  have h_sub_eq : lam ^ α - (1 - δ) ^ (1 - θ) * lam ^ α = (1 - (1 - δ) ^ (1 - θ)) * lam ^ α := by
    ring
  rw [← h_split, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Asymptotics
