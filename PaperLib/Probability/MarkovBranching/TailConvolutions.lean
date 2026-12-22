module

public import PaperLib.Probability.MarkovBranching.ConvolutionAsymptotics

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tail-Equivalent Fixed-Parameter Convolution Asymptotics

This module establishes Karamata asymptotic equivalents for convolutions
$\int_0^t r(t - u) f(u)\,\mathrm{d}u$ when $f \sim q$ at $+\infty$ for a regularly varying
kernel $q$, covering both the integrable tail case ($q \in L^1(0, \infty)$) and the divergent
primitive case ($\int_0^t q(u)\,\mathrm{d}u \to +\infty$).

## Main declarations

- `Asymptotics.convolution_tail_isEquivalent_of_integrable`
- `Asymptotics.convolution_tail_isEquivalent_of_divergent`

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

private lemma isEquivalent_add_of_pos {a₁ b₁ a₂ b₂ : ℝ → ℝ}
    (h₁ : a₁ ~[atTop] b₁) (h₂ : a₂ ~[atTop] b₂)
    (hb₁ : ∀ᶠ t in atTop, 0 < b₁ t) (hb₂ : ∀ᶠ t in atTop, 0 < b₂ t) :
    (fun t ↦ a₁ t + a₂ t) ~[atTop] (fun t ↦ b₁ t + b₂ t) := by
  refine isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  have hr₁ := (isEquivalent_iff_tendsto_one (hb₁.mono fun _ ht ↦ ht.ne')).mp h₁
  have hr₂ := (isEquivalent_iff_tendsto_one (hb₂.mono fun _ ht ↦ ht.ne')).mp h₂
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    hb₁.and <| hb₂.and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp hr₁ (ε / 2) (half_pos hε))).and
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp hr₂ (ε / 2) (half_pos hε)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨h1_pos, h2_pos, hd1, hd2⟩ := hT t ht
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have hden_pos : 0 < b₁ t + b₂ t := add_pos h1_pos h2_pos
  have h_id : (a₁ t + a₂ t) / (b₁ t + b₂ t) - 1 =
      (b₁ t / (b₁ t + b₂ t)) * (a₁ t / b₁ t - 1) +
      (b₂ t / (b₁ t + b₂ t)) * (a₂ t / b₂ t - 1) := by
    field_simp [h1_pos.ne', h2_pos.ne', hden_pos.ne']
    ring
  have hw1 : |b₁ t / (b₁ t + b₂ t)| ≤ 1 := by
    rw [abs_of_pos (div_pos h1_pos hden_pos)]
    exact (div_le_one hden_pos).mpr (le_add_of_nonneg_right h2_pos.le)
  have hw2 : |b₂ t / (b₁ t + b₂ t)| ≤ 1 := by
    rw [abs_of_pos (div_pos h2_pos hden_pos)]
    exact (div_le_one hden_pos).mpr (le_add_of_nonneg_left h1_pos.le)
  calc |(a₁ t + a₂ t) / (b₁ t + b₂ t) - 1|
      = |(b₁ t / (b₁ t + b₂ t)) * (a₁ t / b₁ t - 1) +
          (b₂ t / (b₁ t + b₂ t)) * (a₂ t / b₂ t - 1)| := by rw [h_id]
    _ ≤ |(b₁ t / (b₁ t + b₂ t)) * (a₁ t / b₁ t - 1)| +
        |(b₂ t / (b₁ t + b₂ t)) * (a₂ t / b₂ t - 1)| := abs_add_le _ _
    _ = |b₁ t / (b₁ t + b₂ t)| * |a₁ t / b₁ t - 1| +
        |b₂ t / (b₁ t + b₂ t)| * |a₂ t / b₂ t - 1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |a₁ t / b₁ t - 1| + 1 * |a₂ t / b₂ t - 1| := by gcongr
    _ < ε / 2 + ε / 2 := by rw [one_mul, one_mul]; exact add_lt_add hd1 hd2
    _ = ε := add_halves ε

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

private lemma integral_pos_of_eventually_pos {f : ℝ → ℝ}
    (hf_nn : ∀ u ≥ 0, 0 ≤ f u)
    (hf_pos : ∀ᶠ u in atTop, 0 < f u) (hf_int : IntegrableOn f (Ioi 0) volume) :
    0 < ∫ u in Ioi (0 : ℝ), f u := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and hf_pos)
  have hT_pos : 0 < T := (hT T le_rfl).1
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hf_nn u hu.le) hf_int).mpr ?_
  have hsub : Ioo T (T + 1) ⊆ Function.support f ∩ Ioi 0 := fun u hu ↦
    ⟨(hT u hu.1.le).2.ne', hT_pos.trans hu.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith)

/-- Convolution asymptotic for a fixed parameter kernel $f \sim q$ when $q$ is integrable on
$(0, \infty)$:
- If $\theta \ge 1$: $\int_0^t r(t - u) f(u)\,\mathrm{d}u \sim R(t) q(t) + \Delta r(t)$,
- If $0 < \theta < 1$: $\int_0^t r(t - u) f(u)\,\mathrm{d}u \sim \Delta r(t)$,
where $R(t) = \int_0^t r(u)\,\mathrm{d}u$ and
$\Delta = \int_{(0, \infty)} f(u)\,\mathrm{d}u$. -/
theorem convolution_tail_isEquivalent_of_integrable {r f q : ℝ → ℝ} {θ η : ℝ}
    (hθ : 0 < θ) (hη : 1 ≤ η)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hf_meas : Measurable f) (hf_loc : LocallyIntegrableOn f (Ici 0) volume)
    (hf_anti : AntitoneOn f (Ici 0)) (hf_nn : ∀ u ≥ 0, 0 ≤ f u)
    (hq_int : IntegrableOn q (Ioi 0) volume)
    (hq : IsRegularlyVarying q (-η))
    (hf_le : ∀ u ≥ 0, f u ≤ q u) (hf_eq : f ~[atTop] q) :
    (1 ≤ θ → (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * f u) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * q t + (∫ u in Ioi (0 : ℝ), f u) * r t)) ∧
    (θ < 1 → (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * f u) ~[atTop]
      (fun t ↦ (∫ u in Ioi (0 : ℝ), f u) * r t)) := by
  have hf_rv : IsRegularlyVarying f (-η) := hq.of_isEquivalent hf_eq
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    refine hq_int.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn u hu.le)]
    exact hf_le u hu.le
  set Δ : ℝ := ∫ u in Ioi (0 : ℝ), f u
  have hΔ_pos : 0 < Δ := integral_pos_of_eventually_pos hf_nn hf_rv.1 hf_int
  have hF_lim : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 Δ) :=
    intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hf_int tendsto_id
  have hF_eq : (fun t ↦ ∫ u in (0 : ℝ)..t, f u) ~[atTop] (fun _ ↦ Δ) := by
    have hF_div : Tendsto ((fun t ↦ ∫ u in (0 : ℝ)..t, f u) / fun _ ↦ Δ)
        atTop (𝓝 (Δ / Δ)) := hF_lim.div tendsto_const_nhds hΔ_pos.ne'
    rw [div_self hΔ_pos.ne'] at hF_div
    exact isEquivalent_of_tendsto_one hF_div
  have hR_pos : ∀ᶠ t in atTop, 0 < ∫ u in (0 : ℝ)..t, r u :=
    eventually_pos_primitive_of_rv hr_loc hr_nn hr
  constructor
  · intro hθ1
    have h_conv := convolution_isEquivalent_of_ge_one_ge_one hθ1 hη
      hr_meas hr_loc hr_nn hr hf_meas hf_loc hf_anti hf_nn hf_rv
    have h_term1 : (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * f t) ~[atTop]
        (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * q t) :=
      Asymptotics.IsEquivalent.mul (Asymptotics.IsEquivalent.refl) hf_eq
    have h_term2 : (fun t ↦ (∫ u in (0 : ℝ)..t, f u) * r t) ~[atTop] (fun t ↦ Δ * r t) :=
      Asymptotics.IsEquivalent.mul hF_eq (Asymptotics.IsEquivalent.refl)
    refine h_conv.trans (isEquivalent_add_of_pos h_term1 h_term2 ?_ ?_)
    · filter_upwards [hR_pos, hq.1] with t hRt hqt; exact mul_pos hRt hqt
    · filter_upwards [hr.1] with t hrt; exact mul_pos hΔ_pos hrt
  · intro hθ1
    have h_conv := convolution_isEquivalent_of_lt_one_ge_one hθ hθ1 hη
      hr_meas hr_loc hr_nn hr hf_meas hf_loc hf_anti hf_nn hf_rv
    have h_term : (fun t ↦ r t * ∫ u in (0 : ℝ)..t, f u) ~[atTop] (fun t ↦ Δ * r t) :=
      ((Asymptotics.IsEquivalent.refl : r ~[atTop] r).mul hF_eq).congr_right
        (Eventually.of_forall fun t ↦ mul_comm (r t) Δ)
    exact h_conv.trans h_term

/-- Convolution asymptotic for a fixed parameter kernel $f \sim q$ when $\int_0^t q(u)\,\mathrm{d}u
\to +\infty$ and $\theta \ge 1, \eta \ge 1$:
$$\int_0^t r(t - u) f(u)\,\mathrm{d}u \sim R(t) q(t) + Q(t) r(t) \qquad (t \to +\infty),$$
where $R(t) = \int_0^t r(u)\,\mathrm{d}u$ and $Q(t) = \int_0^t q(u)\,\mathrm{d}u$. -/
theorem convolution_tail_isEquivalent_of_divergent {r f q : ℝ → ℝ} {θ η : ℝ}
    (hθ : 1 ≤ θ) (hη : 1 ≤ η)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hf_meas : Measurable f) (hf_loc : LocallyIntegrableOn f (Ici 0) volume)
    (hf_anti : AntitoneOn f (Ici 0)) (hf_nn : ∀ u ≥ 0, 0 ≤ f u)
    (hq_loc : LocallyIntegrableOn q (Ici 0) volume) (_hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η))
    (hQ_top : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, q u) atTop atTop)
    (hf_eq : f ~[atTop] q) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * f u) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * q t + (∫ u in (0 : ℝ)..t, q u) * r t) := by
  have hf_rv : IsRegularlyVarying f (-η) := hq.of_isEquivalent hf_eq
  have h_conv := convolution_isEquivalent_of_ge_one_ge_one hθ hη
    hr_meas hr_loc hr_nn hr hf_meas hf_loc hf_anti hf_nn hf_rv
  have hF_eq_Q : (fun t ↦ ∫ u in (0 : ℝ)..t, f u) ~[atTop]
      (fun t ↦ ∫ u in (0 : ℝ)..t, q u) := by
    refine isEquivalent_of_tendsto_one ?_
    rw [Metric.tendsto_atTop]; intro ε hε
    let ε₁ : ℝ := min (ε / 2) (1 / 2)
    have hε₁ : 0 < ε₁ := lt_min (half_pos hε) (by norm_num)
    have hε₁_le : ε₁ ≤ ε / 2 := min_le_left _ _
    have h_ratio := (isEquivalent_iff_tendsto_one (hq.1.mono fun _ hu ↦ hu.ne')).mp hf_eq
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp <|
      (eventually_gt_atTop (0 : ℝ)).and <|
      hq.1.and (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_ratio ε₁ hε₁))
    let F_T₀ : ℝ := ∫ u in (0 : ℝ)..T₀, f u
    let Q_T₀ : ℝ := ∫ u in (0 : ℝ)..T₀, q u
    have hT₀_pos : 0 < T₀ := (hT₀ T₀ le_rfl).1
    have h_tail_lim : Tendsto (fun t ↦ (F_T₀ - (1 - ε₁) * Q_T₀) / ∫ u in (0 : ℝ)..t, q u)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hQ_top
    have h_tail_lim2 : Tendsto (fun t ↦ (F_T₀ - (1 + ε₁) * Q_T₀) / ∫ u in (0 : ℝ)..t, q u)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hQ_top
    obtain ⟨T, hT⟩ := eventually_atTop.mp <|
      (eventually_ge_atTop T₀).and <|
      (hQ_top.eventually_gt_atTop 0).and <|
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_tail_lim (ε / 2) (half_pos hε))).and
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_tail_lim2 (ε / 2) (half_pos hε)))
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨ht_T₀, hQt_pos, ht1, ht2⟩ := hT t ht
    have hf0 : IntervalIntegrable f volume 0 T₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT₀_pos.le).mpr
        ((hf_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have hft : IntervalIntegrable f volume T₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht_T₀).mpr
        ((hf_loc.mono_set (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hT₀_pos.le))).integrableOn_isCompact isCompact_Icc)
    have hq0 : IntervalIntegrable q volume 0 T₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT₀_pos.le).mpr
        ((hq_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have hqt : IntervalIntegrable q volume T₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht_T₀).mpr
        ((hq_loc.mono_set (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hT₀_pos.le))).integrableOn_isCompact isCompact_Icc)
    have h_tail_lo : ∫ u in T₀..t, (1 - ε₁) * q u ≤ ∫ u in T₀..t, f u := by
      refine intervalIntegral.integral_mono_on ht_T₀ (hqt.const_mul _) hft fun u hu ↦ ?_
      obtain ⟨_, hqu, hdu⟩ := hT₀ u hu.1
      rw [Real.dist_eq, abs_sub_comm, abs_sub_lt_iff] at hdu
      dsimp only [Pi.div_apply] at hdu
      exact (le_div_iff₀ hqu).mp (by linarith [hdu.2])
    have h_tail_hi : ∫ u in T₀..t, f u ≤ ∫ u in T₀..t, (1 + ε₁) * q u := by
      refine intervalIntegral.integral_mono_on ht_T₀ hft (hqt.const_mul _) fun u hu ↦ ?_
      obtain ⟨_, hqu, hdu⟩ := hT₀ u hu.1
      rw [Real.dist_eq, abs_sub_comm, abs_sub_lt_iff] at hdu
      dsimp only [Pi.div_apply] at hdu
      exact (div_le_iff₀ hqu).mp (by linarith [hdu.1])
    rw [intervalIntegral.integral_const_mul] at h_tail_lo h_tail_hi
    have hF_split := intervalIntegral.integral_add_adjacent_intervals hf0 hft
    have hQ_split := intervalIntegral.integral_add_adjacent_intervals hq0 hqt
    rw [Real.dist_eq] at ht1 ht2 ⊢
    rw [sub_zero] at ht1 ht2
    have h_lo_F : (1 - ε₁) * (∫ u in (0 : ℝ)..t, q u) + (F_T₀ - (1 - ε₁) * Q_T₀) ≤
        ∫ u in (0 : ℝ)..t, f u := by
      dsimp only [F_T₀, Q_T₀]
      linear_combination hF_split - (1 - ε₁) * hQ_split + h_tail_lo
    have h_hi_F : ∫ u in (0 : ℝ)..t, f u ≤
        (1 + ε₁) * (∫ u in (0 : ℝ)..t, q u) + (F_T₀ - (1 + ε₁) * Q_T₀) := by
      dsimp only [F_T₀, Q_T₀]
      linear_combination -hF_split + (1 + ε₁) * hQ_split + h_tail_hi
    have h_div_lo : (1 - ε₁) + (F_T₀ - (1 - ε₁) * Q_T₀) / (∫ u in (0 : ℝ)..t, q u) ≤
        (∫ u in (0 : ℝ)..t, f u) / (∫ u in (0 : ℝ)..t, q u) := by
      have := div_le_div_of_nonneg_right h_lo_F hQt_pos.le
      rwa [add_div, mul_div_cancel_right₀ _ hQt_pos.ne'] at this
    have h_div_hi : (∫ u in (0 : ℝ)..t, f u) / (∫ u in (0 : ℝ)..t, q u) ≤
        (1 + ε₁) + (F_T₀ - (1 + ε₁) * Q_T₀) / (∫ u in (0 : ℝ)..t, q u) := by
      have := div_le_div_of_nonneg_right h_hi_F hQt_pos.le
      rwa [add_div, mul_div_cancel_right₀ _ hQt_pos.ne'] at this
    dsimp only [Pi.div_apply]
    rw [abs_lt]
    constructor
    · linarith [(abs_lt.mp ht1).1, hε₁_le]
    · linarith [(abs_lt.mp ht2).2, hε₁_le]
  have hR_pos : ∀ᶠ t in atTop, 0 < ∫ u in (0 : ℝ)..t, r u :=
    eventually_pos_primitive_of_rv hr_loc hr_nn hr
  have hQ_pos : ∀ᶠ t in atTop, 0 < ∫ u in (0 : ℝ)..t, q u :=
    hQ_top.eventually_gt_atTop 0
  have h_term1 : (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * f t) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * q t) :=
    (Asymptotics.IsEquivalent.refl : (fun t ↦ ∫ u in (0 : ℝ)..t, r u) ~[atTop] _).mul hf_eq
  have h_term2 : (fun t ↦ (∫ u in (0 : ℝ)..t, f u) * r t) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, q u) * r t) :=
    Asymptotics.IsEquivalent.mul hF_eq_Q (Asymptotics.IsEquivalent.refl)
  refine h_conv.trans (isEquivalent_add_of_pos h_term1 h_term2 ?_ ?_)
  · filter_upwards [hR_pos, hq.1] with t hRt hqt; exact mul_pos hRt hqt
  · filter_upwards [hQ_pos, hr.1] with t hQt hrt; exact mul_pos hQt hrt

end Asymptotics
