module

public import PaperLib.Geometry.IsotropicConvex.Berwald.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Harmonic-Mean Inequality for Antitone Profiles

This module extends `Convex.negPowerMean_lintegral_Ioi_le` (from
`PaperLib.Geometry.IsotropicConvex.Berwald.Basic`, where log-concavity was assumed) to general
nonnegative antitone functions $h_1, h_2$ (and finite convex families $\{h_i\}_{i \in s}$) on
$(0, \infty)$ and an arbitrary nonnegative target function $h_3$
(`Convex.negPowerMean_lintegral_Ioi_le_of_antitone`,
`Convex.negPowerMean_integral_Ioi_le_of_antitone`,
`Convex.negPowerMean_finset_lintegral_Ioi_le_of_antitone`), together with the power-substitution
bridge `Convex.ballBodyIntegral_eq_lintegral_rpow_inv` and ray-mixing inequalities
`Convex.ballBodyIntegral_negPowerMean_le_of_antitone` and
`Convex.ballBodyIntegral_negPowerMean_finset_le_of_antitone`.

Because step functions such as radial profiles of discrete covariograms are antitone without being
log-concave or continuous, the proof applies right Steklov mollification $r \mapsto \delta^{-1}
\int_r^{r+\delta} h_i(u)\,\mathrm{d}u$ to produce positive continuous profiles below each $h_i$,
transports mass via quantile inverses, and applies the monotone change-of-variables formula
(`MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn`) without requiring continuity
or measurability of $h_3$.

## Main declarations

- `Convex.negPowerMean_lintegral_Ioi_le_of_antitone`: $\mathbb{R}_{\ge 0}^\infty$ harmonic-mean
  integral inequality for antitone $h_1, h_2$ on $(0, \infty)$.
- `Convex.negPowerMean_integral_Ioi_le_of_antitone`: Bochner integral form for integrable $h_1, h_2,
  h_3$.
- `Convex.negPowerMean_finset_lintegral_Ioi_le_of_antitone` and
  `Convex.negPowerMean_finset_rpow_lintegral_Ioi_le_of_antitone`: finite-family
  $\mathbb{R}_{\ge 0}^\infty$ harmonic-mean integral inequalities (uniform lower bound and sharp
  negative-power-mean bound) for antitone $\{h_i\}_{i \in s}$ on $(0, \infty)$.
- `Convex.ballBodyIntegral_eq_lintegral_rpow_inv`: $p$-th power change of variables
  $I_p(g, x) = \int_{(0, \infty)}^- \mathrm{ofReal}(g(r^{1/p} x))\,\mathrm{d}r$.
- `Convex.ballBodyIntegral_negPowerMean_le_of_antitone` and
  `Convex.ballBodyIntegral_negPowerMean_finset_le_of_antitone`: $L_{-1/p}$-mean inequalities for
  Keith Ball ray integrals of antitone ray profiles.

## References

* David Alonso-Gutiérrez, Eduardo Lucas, Javier Martín Goñi, *A discrete approach to Zhang's
  projection inequality*, arXiv:2509.14986 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

section AntitoneHarmonicMean

private lemma exists_quantile_inverse_Icc' {h : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hh_cont : ContinuousOn h (Icc c d)) (hh_pos : ∀ x ∈ Icc c d, 0 < h x) :
    let A := ∫ t in c..d, h t
    0 < A ∧ ∃ r : ℝ → ℝ, Continuous r ∧ r 0 = c ∧ r 1 = d ∧
      (∀ u ∈ Icc (0 : ℝ) 1, r u ∈ Icc c d) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt r (A / h (r u)) u) := by
  intro A
  set F : ℝ → ℝ := fun x ↦ ∫ t in c..x, h t
  have hint_cd : IntervalIntegrable h volume c d := hh_cont.intervalIntegrable_of_Icc hcd.le
  have hA_pos : 0 < A := intervalIntegral.integral_pos hcd hh_cont
    (fun x hx ↦ (hh_pos x ⟨hx.1.le, hx.2⟩).le) ⟨c, left_mem_Icc.mpr hcd.le, hh_pos c
      (left_mem_Icc.mpr hcd.le)⟩
  have hF_deriv : ∀ x ∈ Ioo c d, HasDerivAt F (h x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (hint_cd.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hcd.le ▸ Ioo_subset_Icc_self hx)))
      ((hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hh_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hF_mono : StrictMonoOn F (Icc c d) := fun x hx y hy hxy ↦ by
    have hpos := intervalIntegral.integral_pos hxy (hh_cont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun t ht ↦ (hh_pos t ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩).le)
      ⟨x, left_mem_Icc.mpr hxy.le, hh_pos x hx⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint_cd.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le hcd.le]; exact Icc_subset_Icc_right hx.2))
      (hint_cd.mono_set (by
        rw [uIcc_of_le hxy.le, uIcc_of_le hcd.le]; exact Icc_subset_Icc hx.1 hy.2))]
  have hF_cont : ContinuousOn F (Icc c d) :=
    uIcc_of_le hcd.le ▸ intervalIntegral.continuousOn_primitive_interval' hint_cd left_mem_uIcc
  have hFc : F c = 0 := intervalIntegral.integral_same
  have hbij : BijOn F (Icc c d) (Icc 0 A) :=
    ⟨fun x hx ↦ ⟨hFc ▸ hF_mono.monotoneOn (left_mem_Icc.mpr hcd.le) hx hx.1,
      hF_mono.monotoneOn hx (right_mem_Icc.mpr hcd.le) hx.2⟩,
      hF_mono.injOn, by
        have hsurj : Icc (F c) (F d) ⊆ F '' Icc c d := intermediate_value_Icc hcd.le hF_cont
        rw [hFc] at hsurj; exact hsurj⟩
  let e : Icc c d ≃ Icc 0 A := hbij.equiv F
  have he_cont : Continuous e :=
    (hF_cont.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
  have : CompactSpace (Icc c d) := isCompact_iff_compactSpace.mp isCompact_Icc
  let he : Icc c d ≃ₜ Icc 0 A := he_cont.homeoOfEquivCompactToT2
  let clamp : ℝ → Icc (0 : ℝ) A := fun y ↦
    ⟨max 0 (min A y), le_max_left _ _, max_le hA_pos.le (min_le_left _ _)⟩
  let r : ℝ → ℝ := fun u ↦ (he.symm (clamp (A * u))).val
  have hr_cont : Continuous r := continuous_subtypeVal.comp (he.symm.continuous.comp
    ((continuous_const.max (continuous_const.min
      (continuous_const.mul continuous_id))).subtype_mk _))
  have hFr : ∀ u ∈ Icc (0 : ℝ) 1, F (r u) = A * u := fun u hu ↦ by
    have hau : A * u ∈ Icc 0 A := ⟨mul_nonneg hA_pos.le hu.1, mul_le_of_le_one_right hA_pos.le hu.2⟩
    have hcl : clamp (A * u) = ⟨A * u, hau⟩ := by
      ext; dsimp [clamp]; rw [min_eq_right hau.2, max_eq_right hau.1]
    exact (congrArg Subtype.val (he.apply_symm_apply (clamp (A * u)))).trans (by rw [hcl])
  have hr_mem : ∀ u ∈ Icc (0 : ℝ) 1, r u ∈ Icc c d := fun _ _ ↦ (he.symm _).property
  refine ⟨hA_pos, r, hr_cont,
    hF_mono.injOn (hr_mem 0 ⟨le_rfl, zero_le_one⟩) (left_mem_Icc.mpr hcd.le)
      (by rw [hFr 0 ⟨le_rfl, zero_le_one⟩, mul_zero, hFc]),
    hF_mono.injOn (hr_mem 1 ⟨zero_le_one, le_rfl⟩) (right_mem_Icc.mpr hcd.le)
      (by rw [hFr 1 ⟨zero_le_one, le_rfl⟩, mul_one]), hr_mem, fun u hu ↦ ?_⟩
  have hru_Ioo : r u ∈ Ioo c d := by
    have hm := hr_mem u (Ioo_subset_Icc_self hu); have h0 := hFr u (Ioo_subset_Icc_self hu)
    refine ⟨lt_of_le_of_ne hm.1 fun heq ↦ ?_, lt_of_le_of_ne hm.2 fun heq ↦ ?_⟩
    · rw [← heq, hFc] at h0; nlinarith [hu.1]
    · rw [heq] at h0; nlinarith [hu.2]
  have hinv_ev : ∀ᶠ v in 𝓝 u, F (r v) / A = v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    rw [hFr v (Ioo_subset_Icc_self hv), mul_div_cancel_left₀ _ hA_pos.ne']
  simpa only [inv_div] using ((hF_deriv (r u) hru_Ioo).div_const A).of_local_left_inverse
    hr_cont.continuousAt
    (div_ne_zero (hh_pos (r u) (hr_mem u (Ioo_subset_Icc_self hu))).ne' hA_pos.ne') hinv_ev

private lemma negPowerMean_pointwise_step' {γ lam r s r' s' f₁ f₂ f₃ A B : ℝ}
    (hγ : 0 < γ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hr : 0 < r) (hs : 0 < s) (hr' : 0 < r') (hs' : 0 < s')
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hA : A = f₁ * r') (hB : B = f₂ * s')
    (hmix :
      let τ := negPowerMean γ lam r s
      let θ := lam * (τ / r) ^ γ
      f₁ ^ θ * f₂ ^ (1 - θ) ≤ f₃) :
    let τ := negPowerMean γ lam r s
    let τ' := τ ^ (γ + 1) * (lam * r ^ (-(γ + 1)) * r' + (1 - lam) * s ^ (-(γ + 1)) * s')
    min A B ≤ f₃ * τ' := by
  intro τ τ'
  have hden_pos : 0 < lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) := by positivity
  have hτ : 0 < τ := negPowerMean_pos γ hlam0.le hlam1.le hr hs
  have hτ_pow : τ ^ (-γ) = lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) := by
    dsimp [τ]
    rw [negPowerMean_def, ← Real.rpow_mul hden_pos.le, neg_mul_neg, inv_mul_cancel₀ hγ.ne',
      Real.rpow_one]
  set θ : ℝ := lam * (τ / r) ^ γ
  have hθ0 : 0 < θ := by positivity
  have h1θ : 1 - θ = (1 - lam) * (τ / s) ^ γ := by
    have hsum : θ + (1 - lam) * (τ / s) ^ γ = 1 := by
      calc θ + (1 - lam) * (τ / s) ^ γ
          = τ ^ γ * (lam * r ^ (-γ) + (1 - lam) * s ^ (-γ)) := by
            rw [show θ = lam * (τ / r) ^ γ by rfl, Real.div_rpow hτ.le hr.le,
              Real.div_rpow hτ.le hs.le, Real.rpow_neg hr.le, Real.rpow_neg hs.le]
            ring
        _ = τ ^ γ * τ ^ (-γ) := by rw [hτ_pow]
        _ = 1 := by rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero]
    linarith
  have hθ1 : θ < 1 := sub_pos.mp (by rw [h1θ]; positivity)
  have hτ' : 0 < τ' := by positivity
  have hf₃ : 0 < f₃ := lt_of_lt_of_le (by positivity) hmix
  have hratio : θ * (r' / r) + (1 - θ) * (s' / s) = τ' / τ := by
    rw [h1θ]; dsimp [θ, τ']
    have hr_id : (r ^ (γ + 1))⁻¹ * r' = (r ^ γ)⁻¹ * (r' / r) := by
      rw [Real.rpow_add hr, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hr γ).ne', hr.ne']
    have hs_id : (s ^ (γ + 1))⁻¹ * s' = (s ^ γ)⁻¹ * (s' / s) := by
      rw [Real.rpow_add hs, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hs γ).ne', hs.ne']
    have hτ_id : τ ^ (γ + 1) / τ = τ ^ γ := by
      rw [Real.rpow_add hτ, Real.rpow_one, mul_div_cancel_right₀ _ hτ.ne']
    rw [Real.div_rpow hτ.le hr.le, Real.div_rpow hτ.le hs.le,
      Real.rpow_neg hr.le, Real.rpow_neg hs.le]
    simp only [mul_assoc, hr_id, hs_id]
    calc lam * (τ ^ γ / r ^ γ * (r' / r)) + (1 - lam) * (τ ^ γ / s ^ γ * (s' / s))
        = τ ^ γ * (lam * ((r ^ γ)⁻¹ * (r' / r)) + (1 - lam) * ((s ^ γ)⁻¹ * (s' / s))) := by
          simp only [div_eq_mul_inv]; ring
      _ = (τ ^ (γ + 1) / τ) *
            (lam * ((r ^ γ)⁻¹ * (r' / r)) + (1 - lam) * ((s ^ γ)⁻¹ * (s' / s))) := by rw [hτ_id]
      _ = _ := by ring
  have hw := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_pos.mpr hθ1).le (div_pos hr' hr).le
    (div_pos hs' hs).le (add_sub_cancel _ _)
  rw [hratio] at hw
  have hmin_pos : 0 < min A B := lt_min (hA ▸ mul_pos hf₁ hr') (hB ▸ mul_pos hf₂ hs')
  have hAB_log : Real.log (min A B) ≤ θ * Real.log A + (1 - θ) * Real.log B := by
    have hA_le := Real.log_le_log hmin_pos (min_le_left A B)
    have hB_le := Real.log_le_log hmin_pos (min_le_right A B)
    nlinarith [hθ0.le, (sub_pos.mpr hθ1).le]
  have hf_log : θ * Real.log f₁ + (1 - θ) * Real.log f₂ ≤ Real.log f₃ := by
    have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hf₁ _) (Real.rpow_pos_of_pos hf₂ _))
      hmix
    rwa [Real.log_mul (Real.rpow_pos_of_pos hf₁ _).ne' (Real.rpow_pos_of_pos hf₂ _).ne',
      Real.log_rpow hf₁, Real.log_rpow hf₂] at h
  have hderiv_log : θ * Real.log (r' / r) + (1 - θ) * Real.log (s' / s) ≤ Real.log (τ' / τ) := by
    have h := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos (div_pos hr' hr) _)
        (Real.rpow_pos_of_pos (div_pos hs' hs) _)) hw
    rwa [Real.log_mul (Real.rpow_pos_of_pos (div_pos hr' hr) _).ne'
        (Real.rpow_pos_of_pos (div_pos hs' hs) _).ne',
      Real.log_rpow (div_pos hr' hr), Real.log_rpow (div_pos hs' hs)] at h
  have hr_log : θ * Real.log r + (1 - θ) * Real.log s ≤ Real.log τ := by
    have hj : θ * (r / τ) ^ γ + (1 - θ) * (s / τ) ^ γ = 1 := by
      rw [h1θ]; dsimp [θ]
      rw [Real.div_rpow hτ.le hr.le, Real.div_rpow hτ.le hs.le,
        Real.div_rpow hr.le hτ.le, Real.div_rpow hs.le hτ.le]
      field_simp [(Real.rpow_pos_of_pos hr γ).ne', (Real.rpow_pos_of_pos hs γ).ne',
        (Real.rpow_pos_of_pos hτ γ).ne']
      ring
    have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_pos.mpr hθ1).le
      (Real.rpow_pos_of_pos (div_pos hr hτ) γ).le (Real.rpow_pos_of_pos (div_pos hs hτ) γ).le
      (add_sub_cancel _ _)
    rw [hj] at hgm
    have hrτ : 0 < (r / τ) ^ γ := Real.rpow_pos_of_pos (div_pos hr hτ) γ
    have hsτ : 0 < (s / τ) ^ γ := Real.rpow_pos_of_pos (div_pos hs hτ) γ
    have hlog_gm := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hrτ θ) (Real.rpow_pos_of_pos hsτ (1 - θ))) hgm
    rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos hrτ θ).ne'
        (Real.rpow_pos_of_pos hsτ (1 - θ)).ne',
      Real.log_rpow hrτ, Real.log_rpow hsτ,
      Real.log_rpow (div_pos hr hτ), Real.log_rpow (div_pos hs hτ),
      Real.log_div hr.ne' hτ.ne', Real.log_div hs.ne' hτ.ne'] at hlog_gm
    nlinarith
  have hlog_A : Real.log A = Real.log f₁ + Real.log (r' / r) + Real.log r := by
    rw [hA, Real.log_mul hf₁.ne' hr'.ne', Real.log_div hr'.ne' hr.ne']; ring
  have hlog_B : Real.log B = Real.log f₂ + Real.log (s' / s) + Real.log s := by
    rw [hB, Real.log_mul hf₂.ne' hs'.ne', Real.log_div hs'.ne' hs.ne']; ring
  have hlog_R : Real.log (f₃ * τ') = Real.log f₃ + Real.log (τ' / τ) + Real.log τ := by
    rw [Real.log_mul hf₃.ne' hτ'.ne', Real.log_div hτ'.ne' hτ.ne']; ring
  have hall : Real.log (min A B) ≤ Real.log (f₃ * τ') := by
    rw [hlog_A, hlog_B] at hAB_log; rw [hlog_R]; nlinarith
  simpa only [Real.exp_log hmin_pos, Real.exp_log (mul_pos hf₃ hτ')] using
    Real.exp_le_exp.mpr hall

private lemma negPowerMean_compact_lintegral_le {γ lam c₁ d₁ c₂ d₂ : ℝ}
    (hγ : 0 < γ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hc₁ : 0 < c₁) (hcd₁ : c₁ < d₁) (hc₂ : 0 < c₂) (hcd₂ : c₂ < d₂)
    {f₁ f₂ h₃ : ℝ → ℝ} (hf₁_cont : ContinuousOn f₁ (Icc c₁ d₁))
    (hf₁_pos : ∀ x ∈ Icc c₁ d₁, 0 < f₁ x)
    (hf₂_cont : ContinuousOn f₂ (Icc c₂ d₂))
    (hf₂_pos : ∀ x ∈ Icc c₂ d₂, 0 < f₂ x)
    (hmix : ∀ r ∈ Icc c₁ d₁, ∀ s ∈ Icc c₂ d₂,
      let τ := negPowerMean γ lam r s
      let θ := lam * (τ / r) ^ γ
      f₁ r ^ θ * f₂ s ^ (1 - θ) ≤ h₃ τ) :
    ENNReal.ofReal (min (∫ t in c₁..d₁, f₁ t) (∫ t in c₂..d₂, f₂ t)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₃ t) := by
  obtain ⟨hA_pos, r, hr_cont, _, _, hr_mem, hr_deriv⟩ :=
    exists_quantile_inverse_Icc' hcd₁ hf₁_cont hf₁_pos
  obtain ⟨hB_pos, s, hs_cont, _, _, hs_mem, hs_deriv⟩ :=
    exists_quantile_inverse_Icc' hcd₂ hf₂_cont hf₂_pos
  set A : ℝ := ∫ t in c₁..d₁, f₁ t
  set B : ℝ := ∫ t in c₂..d₂, f₂ t
  set τ : ℝ → ℝ := fun u ↦ negPowerMean γ lam (r u) (s u)
  set r' : ℝ → ℝ := fun u ↦ A / f₁ (r u)
  set s' : ℝ → ℝ := fun u ↦ B / f₂ (s u)
  set τ' : ℝ → ℝ := fun u ↦
    τ u ^ (γ + 1) * (lam * r u ^ (-(γ + 1)) * r' u + (1 - lam) * s u ^ (-(γ + 1)) * s' u)
  have hr_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < r u := fun u hu ↦ hc₁.trans_le (hr_mem u hu).1
  have hs_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < s u := fun u hu ↦ hc₂.trans_le (hs_mem u hu).1
  have hden_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < lam * r u ^ (-γ) + (1 - lam) * s u ^ (-γ) :=
    fun u hu ↦ by have := hr_pos u hu; have := hs_pos u hu; positivity
  have hτ_cont : ContinuousOn τ (Icc 0 1) := by
    refine ContinuousOn.rpow_const ?_ fun u hu ↦ Or.inl (hden_pos u hu).ne'
    exact (continuousOn_const.mul (hr_cont.continuousOn.rpow_const fun u hu ↦
        Or.inl (hr_pos u hu).ne')).add
      (continuousOn_const.mul (hs_cont.continuousOn.rpow_const fun u hu ↦
        Or.inl (hs_pos u hu).ne'))
  have hτ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt τ (τ' u) u := fun u hu ↦ by
    have hu' := Ioo_subset_Icc_self hu
    have hru := hr_pos u hu'; have hsu := hs_pos u hu'; have hdu := hden_pos u hu'
    have hden_deriv : HasDerivAt (fun v ↦ lam * r v ^ (-γ) + (1 - lam) * s v ^ (-γ))
        (lam * (-γ * r u ^ (-γ - 1) * r' u) + (1 - lam) * (-γ * s u ^ (-γ - 1) * s' u)) u := by
      have hd1 := ((hr_deriv u hu).rpow_const (p := -γ) (Or.inl hru.ne')).const_mul lam
      have hd2 := ((hs_deriv u hu).rpow_const (p := -γ) (Or.inl hsu.ne')).const_mul (1 - lam)
      exact (hd1.add hd2).congr_deriv (by ring)
    have hpow := hden_deriv.rpow_const (p := -γ⁻¹) (Or.inl hdu.ne')
    refine hpow.congr_deriv ?_
    have hpow_id : (lam * r u ^ (-γ) + (1 - lam) * s u ^ (-γ)) ^ (-γ⁻¹ - 1) =
        τ u ^ (γ + 1) := by
      dsimp [τ]; rw [negPowerMean_def,
        show -γ⁻¹ - 1 = (-γ⁻¹) * (γ + 1) by field_simp [hγ.ne']; ring, Real.rpow_mul hdu.le]
    dsimp [τ']
    rw [hpow_id, show -γ - 1 = -(γ + 1) by ring]
    field_simp [hγ.ne']
    ring
  have hτ'_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < τ' u := fun u hu ↦ by
    have h1 := hr_pos u hu; have h2 := hs_pos u hu
    have h3 := negPowerMean_pos γ hlam0.le hlam1.le h1 h2
    have h4 : 0 < r' u := div_pos hA_pos (hf₁_pos (r u) (hr_mem u hu))
    have h5 : 0 < s' u := div_pos hB_pos (hf₂_pos (s u) (hs_mem u hu))
    dsimp [τ']; positivity
  have hint_Icc : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  have hτ_mono : MonotoneOn τ (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hτ_cont
      (fun u hu ↦ (hτ_deriv u (hint_Icc ▸ hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu' : u ∈ Ioo (0 : ℝ) 1 := hint_Icc ▸ hu
        rw [(hτ_deriv u hu').deriv]
        exact (hτ'_pos u (Ioo_subset_Icc_self hu')).le)
  have hLHS : ENNReal.ofReal (min A B) =
      ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (min A B) := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hmono_int : ENNReal.ofReal (min A B) ≤
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (τ' u) * ENNReal.ofReal (h₃ (τ u)) := by
    rw [hLHS]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' := Ioo_subset_Icc_self hu
    have hpw := negPowerMean_pointwise_step' hγ hlam0 hlam1 (hr_pos u hu') (hs_pos u hu')
      (div_pos hA_pos (hf₁_pos (r u) (hr_mem u hu')))
      (div_pos hB_pos (hf₂_pos (s u) (hs_mem u hu')))
      (hf₁_pos (r u) (hr_mem u hu')) (hf₂_pos (s u) (hs_mem u hu'))
      (mul_div_cancel₀ _ (hf₁_pos (r u) (hr_mem u hu')).ne').symm
      (mul_div_cancel₀ _ (hf₂_pos (s u) (hs_mem u hu')).ne').symm
      (hmix (r u) (hr_mem u hu') (s u) (hs_mem u hu'))
    rw [← ENNReal.ofReal_mul (hτ'_pos u hu').le, mul_comm (τ' u)]
    exact ENNReal.ofReal_le_ofReal hpw
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioo (fun u hu ↦ (hτ_deriv u hu).hasDerivWithinAt)
    (hτ_mono.mono Ioo_subset_Icc_self) (fun t ↦ ENNReal.ofReal (h₃ t))
  have himg_sub : τ '' Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' := Ioo_subset_Icc_self hu
    exact negPowerMean_pos γ hlam0.le hlam1.le (hr_pos u hu') (hs_pos u hu')
  exact hmono_int.trans (hchg.symm.le.trans (lintegral_mono_set himg_sub))

private lemma exists_continuous_pos_le_of_antitone {h : ℝ → ℝ}
    (hh_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h t) (hh_anti : AntitoneOn h (Ioi 0))
    {c : ℝ≥0∞} (hc : c < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∃ f : ℝ → ℝ,
      ContinuousOn f (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < f t ∧ f t ≤ h t) ∧
        c ≤ ENNReal.ofReal (∫ t in a..b, f t) := by
  let U : Set ℝ := {t : ℝ | 0 < t ∧ ∃ u : ℝ, t < u ∧ 0 < h u}
  have hU_sub : U ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun t ⟨ht0, u, htu, hu⟩ ↦ by
    refine ⟨min (t / 2) ((u - t) / 2), lt_min (half_pos ht0) (half_pos (sub_pos.mpr htu)),
      fun s hs ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    refine ⟨by linarith [hs.1, min_le_left (t / 2) ((u - t) / 2)], u,
      by linarith [hs.2, min_le_right (t / 2) ((u - t) / 2)], hu⟩
  have hU_conv : Convex ℝ U := convex_iff_ordConnected.mpr ⟨fun t₁ ht₁ t₂ ht₂ s hs ↦ by
    obtain ⟨_, u, htu, hu⟩ := ht₂
    exact ⟨ht₁.1.trans_le hs.1, u, hs.2.trans_lt htu, hu⟩⟩
  have hU_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) =
      ∫⁻ t in U, ENNReal.ofReal (h t) := by
    let E : Set ℝ := {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ 0 < h t} \ U
    have hE_sub : E.Subsingleton := fun t₁ ht₁ t₂ ht₂ ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · exact ht₁.2 ⟨ht₁.1.1, t₂, h12, ht₂.1.2⟩
      · exact ht₂.2 ⟨ht₂.1.1, t₁, h21, ht₁.1.2⟩
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hU_open.measurableSet]
    refine lintegral_congr_ae (ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_)
      (hE_sub.countable.measure_zero volume)))
    simp only [mem_ofPred_eq] at ht
    by_contra hnotE
    by_cases htU : t ∈ U
    · exact ht (by rw [indicator_of_mem (hU_sub htU), indicator_of_mem htU])
    · by_cases htI : t ∈ Ioi (0 : ℝ)
      · have hht : h t ≤ 0 := not_lt.mp fun hpos ↦ hnotE ⟨⟨htI, hpos⟩, htU⟩
        exact ht (by
          rw [indicator_of_mem htI, indicator_of_notMem htU, ENNReal.ofReal_eq_zero.mpr hht])
      · exact ht (by rw [indicator_of_notMem htI, indicator_of_notMem htU])
  let J := {pq : ℚ × ℚ // pq.1 < pq.2 ∧ Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U}
  have hunion : (⋃ pq : J, Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ)) = U := by
    ext t
    refine ⟨fun h ↦ by obtain ⟨_, ⟨pq, rfl⟩, ht⟩ := h; exact pq.property.2 ht, fun ht ↦ ?_⟩
    obtain ⟨δ, _, hB⟩ := Metric.isOpen_iff.mp hU_open t ht
    obtain ⟨q₁, _, h1'⟩ := exists_rat_btwn (show t - δ < t by linarith)
    obtain ⟨q₂, h2, _⟩ := exists_rat_btwn (show t < t + δ by linarith)
    exact mem_iUnion.mpr ⟨⟨(q₁, q₂), Rat.cast_lt.mp (h1'.trans h2), fun s hs ↦ hB (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])⟩,
      ⟨h1'.le, h2.le⟩⟩
  have hdir : Directed (· ⊆ ·) (fun pq : J ↦ Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ)) := fun x y ↦ by
    have haU : ((min x.val.1 y.val.1 : ℚ) : ℝ) ∈ U := by
      rcases min_choice x.val.1 y.val.1 with ha | ha <;> rw [ha]
      · exact x.property.2 (left_mem_Icc.mpr (Rat.cast_le.mpr x.property.1.le))
      · exact y.property.2 (left_mem_Icc.mpr (Rat.cast_le.mpr y.property.1.le))
    have hbU : ((max x.val.2 y.val.2 : ℚ) : ℝ) ∈ U := by
      rcases max_choice x.val.2 y.val.2 with hb | hb <;> rw [hb]
      · exact x.property.2 (right_mem_Icc.mpr (Rat.cast_le.mpr x.property.1.le))
      · exact y.property.2 (right_mem_Icc.mpr (Rat.cast_le.mpr y.property.1.le))
    refine ⟨⟨(min x.val.1 y.val.1, max x.val.2 y.val.2),
      (min_le_left _ _).trans_lt (x.property.1.trans_le (le_max_left _ _)),
      fun _ hs ↦ hU_conv.ordConnected.out haU hbU hs⟩,
      Icc_subset_Icc (Rat.cast_le.mpr (min_le_left _ _)) (Rat.cast_le.mpr (le_max_left _ _)),
      Icc_subset_Icc (Rat.cast_le.mpr (min_le_right _ _)) (Rat.cast_le.mpr (le_max_right _ _))⟩
  have hsup : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) =
      ⨆ pq : J, ENNReal.ofReal (∫ t in (pq.val.1 : ℝ)..(pq.val.2 : ℝ), h t) := by
    rw [hU_eq]
    calc ∫⁻ t in U, ENNReal.ofReal (h t)
        = ∫⁻ t in ⋃ pq : J, Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ), ENNReal.ofReal (h t) := by
          rw [hunion]
      _ = ⨆ pq : J, ∫⁻ t in Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ), ENNReal.ofReal (h t) :=
          setLIntegral_iUnion_of_directed (fun t ↦ ENNReal.ofReal (h t)) hdir
      _ = ⨆ pq : J, ENNReal.ofReal (∫ t in (pq.val.1 : ℝ)..(pq.val.2 : ℝ), h t) := by
          refine iSup_congr fun pq ↦ ?_
          have hsub_Ioi : Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ) ⊆ Ioi (0 : ℝ) :=
            pq.property.2.trans hU_sub
          have hanti_pq : AntitoneOn h (Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ)) :=
            hh_anti.mono hsub_Ioi
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              (hanti_pq.integrableOn_isCompact isCompact_Icc)
              (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hh_nn t (hsub_Ioi ht)),
            integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (Rat.cast_le.mpr pq.property.1.le)]
  rw [hsup] at hc
  obtain ⟨pq, hpq⟩ := lt_iSup_iff.mp hc
  set p : ℝ := (pq.val.1 : ℝ); set q : ℝ := (pq.val.2 : ℝ)
  have hpq_lt : p < q := Rat.cast_lt.mpr pq.property.1
  have hp_pos : 0 < p := (hU_sub (pq.property.2 (left_mem_Icc.mpr hpq_lt.le)))
  obtain ⟨u₀, hqu₀, hu₀_pos⟩ := (pq.property.2 (right_mem_Icc.mpr hpq_lt.le)).2
  set δ : ℝ := min (p / 2) ((u₀ - q) / 2)
  have hδ : 0 < δ := lt_min (half_pos hp_pos) (half_pos (sub_pos.mpr hqu₀))
  set a : ℝ := p - δ
  have ha_pos : 0 < a := by linarith [min_le_left (p / 2) ((u₀ - q) / 2)]
  have hab : a < q := by linarith
  have hqδ_lt : q + δ < u₀ := by linarith [min_le_right (p / 2) ((u₀ - q) / 2)]
  have h_Ioi : Icc a (q + δ) ⊆ Ioi (0 : ℝ) := fun t ht ↦ ha_pos.trans_le ht.1
  have haqd : a ≤ q + δ := by linarith
  have huIcc : uIcc a (q + δ) = Icc a (q + δ) := uIcc_of_le haqd
  have hint_full : IntervalIntegrable h volume a (q + δ) :=
    (hh_anti.mono (huIcc ▸ h_Ioi)).intervalIntegrable
  let f : ℝ → ℝ := fun t ↦ δ⁻¹ * ∫ u in t..(t + δ), h u
  have hf_cont : ContinuousOn f (Icc a q) := by
    let F : ℝ → ℝ := fun x ↦ ∫ u in a..x, h u
    have hF_cont : ContinuousOn F (Icc a (q + δ)) :=
      huIcc ▸ intervalIntegral.continuousOn_primitive_interval' hint_full left_mem_uIcc
    have hf_eq : ∀ t ∈ Icc a q, f t = δ⁻¹ * (F (t + δ) - F t) := fun t ht ↦ by
      dsimp [f, F]
      have h1 : IntervalIntegrable h volume a t := hint_full.mono_set
        (uIcc_subset_uIcc left_mem_uIcc (huIcc.symm ▸ ⟨ht.1, ht.2.trans (by linarith)⟩))
      have h2 : IntervalIntegrable h volume t (t + δ) := hint_full.mono_set
        (uIcc_subset_uIcc (huIcc.symm ▸ ⟨ht.1, ht.2.trans (by linarith)⟩)
          (huIcc.symm ▸ ⟨ht.1.trans (by linarith), by linarith [ht.2]⟩))
      congr 1; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hshift : ContinuousOn (fun t : ℝ ↦ t + δ) (Icc a q) :=
      (continuous_id.add continuous_const).continuousOn
    exact (continuousOn_const.mul ((hF_cont.comp hshift
      fun t ht ↦ ⟨ht.1.trans (by linarith), by linarith [ht.2]⟩).sub
      (hF_cont.mono (Icc_subset_Icc_right (by linarith))))).congr hf_eq
  have hf_bounds : ∀ t ∈ Icc a q, 0 < f t ∧ f t ≤ h t := fun t ht ↦ by
    have hI : IntervalIntegrable h volume t (t + δ) := hint_full.mono_set
      (uIcc_subset_uIcc (huIcc.symm ▸ ⟨ht.1, ht.2.trans (by linarith)⟩)
        (huIcc.symm ▸ ⟨ht.1.trans (by linarith), by linarith [ht.2]⟩))
    have hlo : h u₀ ≤ f t := by
      have hconst : δ⁻¹ * ∫ _ in t..(t + δ), h u₀ = h u₀ := by
        simp [intervalIntegral.integral_const, hδ.ne']
      rw [← hconst]; dsimp [f]
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const hI fun u hu ↦ ?_) (inv_nonneg.mpr hδ.le)
      exact hh_anti (ha_pos.trans_le (ht.1.trans hu.1)) (ha_pos.trans_le (by linarith [ht.1]))
        (hu.2.trans (by linarith [ht.2]))
    have hhi : f t ≤ h t := by
      have hconst : δ⁻¹ * ∫ _ in t..(t + δ), h t = h t := by
        simp [intervalIntegral.integral_const, hδ.ne']
      rw [← hconst]; dsimp [f]
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
        hI intervalIntegrable_const fun u hu ↦ ?_) (inv_nonneg.mpr hδ.le)
      exact hh_anti (ha_pos.trans_le ht.1) (ha_pos.trans_le (ht.1.trans hu.1)) hu.1
    exact ⟨hu₀_pos.trans_le hlo, hhi⟩
  let hExt : ℝ → ℝ := fun t ↦ h (max a (min (q + δ) t))
  have hhExt_anti : Antitone hExt := fun x y hxy ↦
    hh_anti (ha_pos.trans_le (le_max_left _ _)) (ha_pos.trans_le (le_max_left _ _))
      (max_le_max_left a (min_le_min_left (q + δ) hxy))
  have hhExt_eq : ∀ u ∈ Icc a (q + δ), hExt u = h u := fun u hu ↦ by
    dsimp [hExt]; rw [min_eq_right hu.2, max_eq_right hu.1]
  have hhExt_nn : ∀ u ∈ Icc a (q + δ), 0 ≤ hExt u := fun u hu ↦
    (hhExt_eq u hu).symm ▸ hh_nn u (h_Ioi hu)
  have hf_eq_ext : ∀ t ∈ Icc a q, f t = δ⁻¹ * ∫ s in (0 : ℝ)..δ, hExt (t + s) := fun t ht ↦ by
    dsimp [f]; congr 1
    rw [intervalIntegral.integral_comp_add_left hExt t, add_zero]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith : t ≤ t + δ)] at hu
    exact (hhExt_eq u ⟨ht.1.trans hu.1, hu.2.trans (by linarith [ht.2])⟩).symm
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ hExt (z.1 + z.2))
      ((volume.restrict (Ioc a q)).prod (volume.restrict (Ioc 0 δ))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc a q)) := ⟨by simp⟩
    have : IsFiniteMeasure (volume.restrict (Ioc 0 δ)) := ⟨by simp⟩
    refine Integrable.of_bound
      ((hhExt_anti.measurable.comp continuous_add.measurable).aestronglyMeasurable)
      (|h a| + |h (q + δ)|) (ae_of_all _ fun ⟨t, s⟩ ↦ ?_)
    have hlo : h (q + δ) ≤ hExt (t + s) :=
      hh_anti (ha_pos.trans_le (le_max_left _ _)) (ha_pos.trans_le haqd)
        (max_le haqd (min_le_left _ _))
    have hhi : hExt (t + s) ≤ h a :=
      hh_anti (ha_pos.trans_le le_rfl) (ha_pos.trans_le (le_max_left _ _)) (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (h (q + δ)), abs_nonneg (h a)],
      by linarith [le_abs_self (h a), abs_nonneg (h (q + δ))]⟩
  have hswap : ∫ t in Ioc a q, ∫ s in Ioc 0 δ, hExt (t + s) =
      ∫ s in Ioc 0 δ, ∫ t in Ioc a q, hExt (t + s) :=
    MeasureTheory.integral_integral_swap hint_prod
  have hint_pq_le : ∫ u in p..q, h u ≤ ∫ t in a..q, f t := by
    calc ∫ u in p..q, h u = δ⁻¹ * ∫ _ in (0 : ℝ)..δ, ∫ u in p..q, h u := by
          simp [intervalIntegral.integral_const, hδ.ne']
      _ ≤ δ⁻¹ * ∫ s in (0 : ℝ)..δ, ∫ t in a..q, hExt (t + s) := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hδ.le
            intervalIntegrable_const ?_ fun s hs ↦ ?_) (inv_nonneg.mpr hδ.le)
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr
              (IntegrableOn.congr_fun hint_prod.integral_prod_right
                (fun s _ ↦ (intervalIntegral.integral_of_le hab.le).symm) measurableSet_Ioc)
          · rw [intervalIntegral.integral_comp_add_right hExt s]
            rw [show ∫ u in p..q, h u = ∫ u in p..q, hExt u from
              intervalIntegral.integral_congr fun u hu ↦ by
                rw [uIcc_of_le hpq_lt.le] at hu
                exact (hhExt_eq u ⟨by linarith [hu.1], by linarith [hu.2]⟩).symm]
            have h1 : IntervalIntegrable hExt volume (a + s) (q + s) :=
              (hhExt_anti.antitoneOn _).intervalIntegrable
            have hp_ge : a + s ≤ p := by dsimp [a]; linarith [hs.2]
            have hq_le : q ≤ q + s := by linarith [hs.1]
            have huIcc_s : uIcc (a + s) (q + s) = Icc (a + s) (q + s) :=
              uIcc_of_le (by linarith)
            have hI₁ : IntervalIntegrable hExt volume (a + s) p :=
              h1.mono_set (uIcc_subset_uIcc_left (huIcc_s.symm ▸
                ⟨hp_ge, hpq_lt.le.trans hq_le⟩))
            have hI₂ : IntervalIntegrable hExt volume p q :=
              h1.mono_set (uIcc_subset_uIcc (huIcc_s.symm ▸ ⟨hp_ge, hpq_lt.le.trans hq_le⟩)
                (huIcc_s.symm ▸ ⟨hp_ge.trans hpq_lt.le, hq_le⟩))
            have hI₃ : IntervalIntegrable hExt volume q (q + s) :=
              h1.mono_set (uIcc_subset_uIcc_right (huIcc_s.symm ▸
                ⟨hp_ge.trans hpq_lt.le, hq_le⟩))
            have hsplit : ∫ u in (a + s)..(q + s), hExt u =
                (∫ u in (a + s)..p, hExt u) + (∫ u in p..q, hExt u) +
                  (∫ u in q..(q + s), hExt u) := by
              rw [intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂,
                intervalIntegral.integral_add_adjacent_intervals (hI₁.trans hI₂) hI₃]
            have hnn₁ : 0 ≤ ∫ u in (a + s)..p, hExt u := intervalIntegral.integral_nonneg hp_ge
              fun u hu ↦ hhExt_nn u ⟨by linarith [hu.1, hs.1], by linarith [hu.2, hs.2]⟩
            have hnn₃ : 0 ≤ ∫ u in q..(q + s), hExt u := intervalIntegral.integral_nonneg hq_le
              fun u hu ↦ hhExt_nn u ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
            linarith
      _ = δ⁻¹ * ∫ t in a..q, ∫ s in (0 : ℝ)..δ, hExt (t + s) := by
          congr 1
          calc ∫ s in (0 : ℝ)..δ, ∫ t in a..q, hExt (t + s)
              = ∫ s in Ioc 0 δ, ∫ t in a..q, hExt (t + s) := intervalIntegral.integral_of_le hδ.le
            _ = ∫ s in Ioc 0 δ, ∫ t in Ioc a q, hExt (t + s) :=
                setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
                  intervalIntegral.integral_of_le hab.le
            _ = ∫ t in Ioc a q, ∫ s in Ioc 0 δ, hExt (t + s) := hswap.symm
            _ = ∫ t in Ioc a q, ∫ s in (0 : ℝ)..δ, hExt (t + s) :=
                setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
                  (intervalIntegral.integral_of_le hδ.le).symm
            _ = ∫ t in a..q, ∫ s in (0 : ℝ)..δ, hExt (t + s) :=
                (intervalIntegral.integral_of_le hab.le).symm
      _ = ∫ t in a..q, f t := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun t ht ↦ (hf_eq_ext t
            (uIcc_of_le hab.le ▸ ht)).symm
  exact ⟨a, q, ha_pos, hab, f, hf_cont, hf_bounds,
    hpq.le.trans (ENNReal.ofReal_le_ofReal hint_pq_le)⟩

/-- **One-dimensional harmonic-mean integral inequality (`ℝ≥0∞` form, antitone profiles)**:
if $\gamma > 0$, $\lambda \in (0, 1)$, $h_1, h_2 \colon \mathbb{R} \to \mathbb{R}$ are
nonnegative and antitone on $(0, \infty)$, and $h_3 \colon \mathbb{R} \to \mathbb{R}$ satisfies
$h_1(r)^\theta h_2(s)^{1 - \theta} \le h_3(\tau)$ for all $r, s > 0$ with $h_1(r), h_2(s) > 0$,
where $\tau = M_{-\gamma}^{(\lambda)}(r, s) =
(\lambda r^{-\gamma} + (1 - \lambda) s^{-\gamma})^{-1/\gamma}$
and $\theta = \lambda (\tau / r)^\gamma \in (0, 1)$, then
$\min\bigl(\int_0^\infty h_1, \int_0^\infty h_2\bigr) \le \int_0^\infty h_3$
(in `ℝ≥0∞`, with no continuity or measurability assumption on $h_3$). -/
theorem negPowerMean_lintegral_Ioi_le_of_antitone {γ lam : ℝ} (hγ : 0 < γ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {h₁ h₂ h₃ : ℝ → ℝ}
    (hh₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h₁ t) (hh₂_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h₂ t)
    (hh₁_anti : AntitoneOn h₁ (Ioi 0)) (hh₂_anti : AntitoneOn h₂ (Ioi 0))
    (hmix : ∀ {r s : ℝ}, 0 < r → 0 < s → 0 < h₁ r → 0 < h₂ s →
      let τ := negPowerMean γ lam r s
      let θ := lam * (τ / r) ^ γ
      h₁ r ^ θ * h₂ s ^ (1 - θ) ≤ h₃ τ) :
    min (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₁ t))
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₂ t)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₃ t) := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨c₁, d₁, hc₁_pos, hlt₁, f₁, hf₁_cont, hf₁_bnds, hc₁_le⟩ :=
    exists_continuous_pos_le_of_antitone hh₁_nn hh₁_anti (hc.trans_le (min_le_left _ _))
  obtain ⟨c₂, d₂, hc₂_pos, hlt₂, f₂, hf₂_cont, hf₂_bnds, hc₂_le⟩ :=
    exists_continuous_pos_le_of_antitone hh₂_nn hh₂_anti (hc.trans_le (min_le_right _ _))
  have hcomp := negPowerMean_compact_lintegral_le hγ hlam0 hlam1 hc₁_pos hlt₁ hc₂_pos hlt₂
    hf₁_cont (fun x hx ↦ (hf₁_bnds x hx).1) hf₂_cont (fun x hx ↦ (hf₂_bnds x hx).1)
    fun r hr s hs ↦ by
      intro τ θ
      have hrp : 0 < r := hc₁_pos.trans_le hr.1
      have hsp : 0 < s := hc₂_pos.trans_le hs.1
      have hτ : 0 < τ := negPowerMean_pos γ hlam0.le hlam1.le hrp hsp
      have hden_pos : 0 < lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) := by positivity
      have hτ_pow : τ ^ (-γ) = lam * r ^ (-γ) + (1 - lam) * s ^ (-γ) := by
        dsimp [τ]; rw [negPowerMean_def, ← Real.rpow_mul hden_pos.le, neg_mul_neg,
          inv_mul_cancel₀ hγ.ne', Real.rpow_one]
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 := by
        have h1θ : 1 - θ = (1 - lam) * (τ / s) ^ γ := by
          have hsum : θ + (1 - lam) * (τ / s) ^ γ = 1 := by
            calc θ + (1 - lam) * (τ / s) ^ γ
                = τ ^ γ * (lam * r ^ (-γ) + (1 - lam) * s ^ (-γ)) := by
                  rw [show θ = lam * (τ / r) ^ γ by rfl, Real.div_rpow hτ.le hrp.le,
                    Real.div_rpow hτ.le hsp.le, Real.rpow_neg hrp.le, Real.rpow_neg hsp.le]
                  ring
              _ = τ ^ γ * τ ^ (-γ) := by rw [hτ_pow]
              _ = 1 := by rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero]
          linarith
        linarith [(by positivity : 0 ≤ (1 - lam) * (τ / s) ^ γ)]
      have hf₁p := (hf₁_bnds r hr).1
      have hf₂p := (hf₂_bnds s hs).1
      have hh₁p : 0 < h₁ r := hf₁p.trans_le (hf₁_bnds r hr).2
      have hh₂p : 0 < h₂ s := hf₂p.trans_le (hf₂_bnds s hs).2
      have hpow1 := Real.rpow_le_rpow hf₁p.le (hf₁_bnds r hr).2 hθ0
      have hpow2 := Real.rpow_le_rpow hf₂p.le (hf₂_bnds s hs).2 (sub_nonneg.mpr hθ1)
      have hmul := mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hf₂p.le _) (Real.rpow_nonneg hh₁p.le _)
      exact hmul.trans (hmix hrp hsp hh₁p hh₂p)
  have hmin : c ≤ ENNReal.ofReal (min (∫ t in c₁..d₁, f₁ t) (∫ t in c₂..d₂, f₂ t)) := by
    rw [ENNReal.ofReal_min]
    exact le_min hc₁_le hc₂_le
  exact hmin.trans hcomp

/-- **One-dimensional harmonic-mean integral inequality (Bochner form, antitone profiles)**:
under the hypotheses of `negPowerMean_lintegral_Ioi_le_of_antitone` with `IntegrableOn`
$h_1, h_2, h_3$ and $0 \le h_3$ on $(0, \infty)$,
$\min\bigl(\int_0^\infty h_1, \int_0^\infty h_2\bigr) \le \int_0^\infty h_3$. -/
theorem negPowerMean_integral_Ioi_le_of_antitone {γ lam : ℝ} (hγ : 0 < γ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {h₁ h₂ h₃ : ℝ → ℝ}
    (hh₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h₁ t) (hh₂_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h₂ t)
    (hh₃_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h₃ t)
    (hh₁_int : IntegrableOn h₁ (Ioi (0 : ℝ)))
    (hh₂_int : IntegrableOn h₂ (Ioi (0 : ℝ)))
    (hh₃_int : IntegrableOn h₃ (Ioi (0 : ℝ)))
    (hh₁_anti : AntitoneOn h₁ (Ioi 0)) (hh₂_anti : AntitoneOn h₂ (Ioi 0))
    (hmix : ∀ {r s : ℝ}, 0 < r → 0 < s → 0 < h₁ r → 0 < h₂ s →
      let τ := negPowerMean γ lam r s
      let θ := lam * (τ / r) ^ γ
      h₁ r ^ θ * h₂ s ^ (1 - θ) ≤ h₃ τ) :
    min (∫ t in Ioi (0 : ℝ), h₁ t) (∫ t in Ioi (0 : ℝ), h₂ t) ≤
      ∫ t in Ioi (0 : ℝ), h₃ t := by
  have hle := negPowerMean_lintegral_Ioi_le_of_antitone hγ hlam0 hlam1 hh₁_nn hh₂_nn
    hh₁_anti hh₂_anti hmix
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh₁_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hh₁_nn),
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh₂_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hh₂_nn),
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh₃_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hh₃_nn),
    ← ENNReal.ofReal_min, ENNReal.ofReal_le_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi hh₃_nn)] at hle
  exact hle

/-- **Power-substitution identity for Keith Ball's ray integral**: for any $p > 0$ and any
function $g \colon E \to \mathbb{R}$ (with no measurability requirement),
$I_p(g, x) = \int_{(0, \infty)}^- \mathrm{ofReal}(g(r^{1/p} x))\,\mathrm{d}r$. -/
theorem ballBodyIntegral_eq_lintegral_rpow_inv {E : Type*} [SMul ℝ E]
    {p : ℝ} (hp : 0 < p) (g : E → ℝ) (x : E) :
    ballBodyIntegral p g x =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g (r ^ p⁻¹ • x)) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ p
  have hφ_mono : MonotoneOn φ (Ioi 0) := fun a ha b hb hab ↦
    Real.rpow_le_rpow (mem_Ioi.mp ha).le hab hp.le
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (p * t ^ (p - 1)) (Ioi 0) t :=
    fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp ht).ne')).hasDerivWithinAt
  have hφ_img : φ '' Ioi 0 = Ioi 0 := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; exact Real.rpow_pos_of_pos (mem_Ioi.mp ht) p
    · intro hr; exact ⟨r ^ p⁻¹, Real.rpow_pos_of_pos (mem_Ioi.mp hr) _,
        Real.rpow_inv_rpow (mem_Ioi.mp hr).le hp.ne'⟩
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioi hφ_deriv hφ_mono (fun r ↦ ENNReal.ofReal (g (r ^ p⁻¹ • x)))
  rw [hφ_img] at hchg
  rw [hchg, ballBodyIntegral_def]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have htp : 0 < t := mem_Ioi.mp ht
  have hw : 0 ≤ p * t ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg htp.le _)
  dsimp [φ]
  rw [Real.rpow_rpow_inv htp.le hp.ne', ← ENNReal.ofReal_mul hw]

/-- **$L_{-1/p}$-mean inequality for Keith Ball ray integrals of antitone ray profiles**:
if $p > 0$, $\lambda \in (0, 1)$, and $g_1, g_2, g_3 \colon E \to \mathbb{R}$ are nonnegative along
rays $x, y, \lambda x + (1 - \lambda) y$ with $t \mapsto g_1(t x)$ and $t \mapsto g_2(t y)$
antitone on $(0, \infty)$ and satisfying the harmonic-mean mixing bound
$g_1(r x)^\theta g_2(s y)^{1 - \theta} \le g_3\bigl(M(\lambda x + (1 - \lambda) y)\bigr)$
where $M = M_{-1}^{(\lambda)}(r, s)$ and $\theta = \lambda M / r$, then
$M_{-1/p}^{(\lambda)}(I_p(g_1, x), I_p(g_2, y)) \le I_p(g_3, \lambda x + (1 - \lambda) y)$
whenever $0 < I_p(g_1, x), I_p(g_2, y) < \infty$. -/
theorem ballBodyIntegral_negPowerMean_le_of_antitone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {p lam : ℝ} (hp : 0 < p) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {g₁ g₂ g₃ : E → ℝ} {x y : E}
    (hg₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g₁ (t • x))
    (hg₂_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g₂ (t • y))
    (hg₁_anti : AntitoneOn (fun t : ℝ ↦ g₁ (t • x)) (Ioi 0))
    (hg₂_anti : AntitoneOn (fun t : ℝ ↦ g₂ (t • y)) (Ioi 0))
    (hx_pos : 0 < ballBodyIntegral p g₁ x) (hx_fin : ballBodyIntegral p g₁ x < ⊤)
    (hy_pos : 0 < ballBodyIntegral p g₂ y) (hy_fin : ballBodyIntegral p g₂ y < ⊤)
    (hmix : ∀ {r s : ℝ}, 0 < r → 0 < s → 0 < g₁ (r • x) → 0 < g₂ (s • y) →
      let M := negPowerMean 1 lam r s
      let θ := lam * (M / r)
      g₁ (r • x) ^ θ * g₂ (s • y) ^ (1 - θ) ≤ g₃ (M • (lam • x + (1 - lam) • y))) :
    ENNReal.ofReal (negPowerMean p⁻¹ lam (ballBodyIntegral p g₁ x).toReal
        (ballBodyIntegral p g₂ y).toReal) ≤
      ballBodyIntegral p g₃ (lam • x + (1 - lam) • y) := by
  set Ix : ℝ := (ballBodyIntegral p g₁ x).toReal
  set Iy : ℝ := (ballBodyIntegral p g₂ y).toReal
  have hIx : 0 < Ix := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
  have hIy : 0 < Iy := ENNReal.toReal_pos hy_pos.ne' hy_fin.ne
  set α : ℝ := Ix ^ p⁻¹
  set β : ℝ := Iy ^ p⁻¹
  have hα : 0 < α := Real.rpow_pos_of_pos hIx _
  have hβ : 0 < β := Real.rpow_pos_of_pos hIy _
  set den : ℝ := lam / α + (1 - lam) / β
  have hden : 0 < den := by positivity
  set τ : ℝ := den⁻¹
  have hτ : 0 < τ := inv_pos.mpr hden
  have hmean_eq : negPowerMean p⁻¹ lam Ix Iy = τ ^ p := by
    rw [negPowerMean_def, inv_inv]
    have hden_eq : lam * Ix ^ (-p⁻¹) + (1 - lam) * Iy ^ (-p⁻¹) = den := by
      dsimp [den, α, β]
      rw [Real.rpow_neg hIx.le, Real.rpow_neg hIy.le, div_eq_mul_inv, div_eq_mul_inv]
    rw [hden_eq, Real.rpow_neg hden.le, Real.inv_rpow hden.le, inv_eq_one_div, one_div]
  have hIx_unit : ballBodyIntegral p g₁ (α • x) = 1 := by
    rw [ballBodyIntegral_smul hα g₁ x, ← ENNReal.ofReal_toReal hx_fin.ne,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hα.le _)]
    have hmul : α ^ (-p) * Ix = 1 := by
      rw [Real.rpow_neg hα.le, show α ^ p = Ix from Real.rpow_inv_rpow hIx.le hp.ne',
        inv_mul_cancel₀ hIx.ne']
    rw [hmul, ENNReal.ofReal_one]
  have hIy_unit : ballBodyIntegral p g₂ (β • y) = 1 := by
    rw [ballBodyIntegral_smul hβ g₂ y, ← ENNReal.ofReal_toReal hy_fin.ne,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hβ.le _)]
    have hmul : β ^ (-p) * Iy = 1 := by
      rw [Real.rpow_neg hβ.le, show β ^ p = Iy from Real.rpow_inv_rpow hIy.le hp.ne',
        inv_mul_cancel₀ hIy.ne']
    rw [hmul, ENNReal.ofReal_one]
  set lam₁ : ℝ := lam * τ / α
  set lam₂ : ℝ := (1 - lam) * τ / β
  have hlam₁_pos : 0 < lam₁ := by positivity
  have hlam₂_pos : 0 < lam₂ := by positivity
  have hlam : lam₁ + lam₂ = 1 := by
    calc lam₁ + lam₂ = (lam / α + (1 - lam) / β) * τ := by dsimp [lam₁, lam₂]; ring
      _ = den * den⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hden.ne'
  have hlam₁_lt : lam₁ < 1 := by linarith
  let z : E := lam • x + (1 - lam) • y
  have hmin := negPowerMean_lintegral_Ioi_le_of_antitone (γ := p⁻¹) (lam := lam₁)
    (inv_pos.mpr hp) hlam₁_pos hlam₁_lt
    (h₁ := fun r ↦ g₁ (r ^ p⁻¹ • (α • x)))
    (h₂ := fun s ↦ g₂ (s ^ p⁻¹ • (β • y)))
    (h₃ := fun t ↦ g₃ (t ^ p⁻¹ • (τ • z)))
    (fun r hr ↦ by
      rw [smul_smul]; exact hg₁_nn _ (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hr) _) hα))
    (fun s hs ↦ by
      rw [smul_smul]; exact hg₂_nn _ (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hs) _) hβ))
    (fun r₁ hr₁ r₂ hr₂ h12 ↦ by
      dsimp only; rw [smul_smul, smul_smul]
      exact hg₁_anti (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hr₁) _) hα)
        (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hr₂) _) hα)
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (mem_Ioi.mp hr₁).le h12 (inv_nonneg.mpr hp.le)) hα.le))
    (fun s₁ hs₁ s₂ hs₂ h12 ↦ by
      dsimp only; rw [smul_smul, smul_smul]
      exact hg₂_anti (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hs₁) _) hβ)
        (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hs₂) _) hβ)
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (mem_Ioi.mp hs₁).le h12 (inv_nonneg.mpr hp.le)) hβ.le))
    (fun {r s} hr hs hh1 hh2 ↦ by
      intro τ₁ θ₁
      set u : ℝ := r ^ p⁻¹ * α
      set v : ℝ := s ^ p⁻¹ * β
      have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos hr _) hα
      have hv : 0 < v := mul_pos (Real.rpow_pos_of_pos hs _) hβ
      set M : ℝ := negPowerMean 1 lam u v
      have hM : 0 < M := negPowerMean_pos 1 hlam0.le hlam1.le hu hv
      have hτ₁ : 0 < τ₁ := negPowerMean_pos p⁻¹ hlam₁_pos.le hlam₁_lt.le hr hs
      have hτ₁_inv : τ₁ ^ (-p⁻¹) = lam₁ * r ^ (-p⁻¹) + (1 - lam₁) * s ^ (-p⁻¹) := by
        dsimp [τ₁]; rw [negPowerMean_def, ← Real.rpow_mul (by positivity), neg_mul_neg,
          inv_inv, mul_inv_cancel₀ hp.ne', Real.rpow_one]
      have hM_inv : M⁻¹ = lam * u⁻¹ + (1 - lam) * v⁻¹ := by
        dsimp [M]
        rw [negPowerMean_def, inv_one, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one,
          inv_inv]
      have hscale : τ₁ ^ p⁻¹ * τ = M := by
        have hinv_eq : (τ₁ ^ p⁻¹ * τ)⁻¹ = M⁻¹ := by
          rw [mul_inv, ← Real.rpow_neg hτ₁.le, hτ₁_inv, hM_inv, show 1 - lam₁ = lam₂ by linarith]
          dsimp [lam₁, lam₂, u, v]
          have hr1 : (r ^ p⁻¹)⁻¹ = r ^ (-p⁻¹) := (Real.rpow_neg hr.le _).symm
          have hs1 : (s ^ p⁻¹)⁻¹ = s ^ (-p⁻¹) := (Real.rpow_neg hs.le _).symm
          calc (lam * τ / α * r ^ (-p⁻¹) + (1 - lam) * τ / β * s ^ (-p⁻¹)) * τ⁻¹
              = lam * (r ^ (-p⁻¹) * α⁻¹) * (τ * τ⁻¹) +
                  (1 - lam) * (s ^ (-p⁻¹) * β⁻¹) * (τ * τ⁻¹) := by ring
            _ = lam * (r ^ p⁻¹ * α)⁻¹ + (1 - lam) * (s ^ p⁻¹ * β)⁻¹ := by
                rw [mul_inv_cancel₀ hτ.ne', mul_one, mul_one, mul_inv, mul_inv, hr1, hs1]
        exact inv_inj.mp hinv_eq
      have hθ_eq : θ₁ = lam * (M / u) := by
        dsimp [θ₁, lam₁, u]
        rw [Real.div_rpow hτ₁.le hr.le, ← hscale]
        field_simp [hα.ne', (Real.rpow_pos_of_pos hr p⁻¹).ne']
      rw [smul_smul, smul_smul, smul_smul, hscale, hθ_eq] at *
      exact hmix hu hv hh1 hh2)
  rw [← ballBodyIntegral_eq_lintegral_rpow_inv hp g₁ (α • x),
    ← ballBodyIntegral_eq_lintegral_rpow_inv hp g₂ (β • y),
    ← ballBodyIntegral_eq_lintegral_rpow_inv hp g₃ (τ • z),
    hIx_unit, hIy_unit, min_self, ballBodyIntegral_smul hτ g₃ z] at hmin
  have hcancel : ENNReal.ofReal (τ ^ p) * ENNReal.ofReal (τ ^ (-p)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hτ.le _), ← Real.rpow_add hτ, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hmul := mul_le_mul_left hmin (ENNReal.ofReal (τ ^ p))
  rw [one_mul] at hmul
  calc ENNReal.ofReal (negPowerMean p⁻¹ lam Ix Iy) = ENNReal.ofReal (τ ^ p) := by rw [hmean_eq]
    _ ≤ ENNReal.ofReal (τ ^ (-p)) * ballBodyIntegral p g₃ z * ENNReal.ofReal (τ ^ p) := hmul
    _ = (ENNReal.ofReal (τ ^ p) * ENNReal.ofReal (τ ^ (-p))) * ballBodyIntegral p g₃ z := by ring
    _ = ballBodyIntegral p g₃ z := by rw [hcancel, one_mul]

private lemma negPowerMean_finset_pointwise_step {ι : Type*}
    {γ : ℝ} (hγ : 0 < γ) {s : Finset ι} (hs : s.Nonempty)
    {w r r' f A : ι → ℝ} {f₃ : ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i)
    (hr : ∀ i ∈ s, 0 < r i) (hr' : ∀ i ∈ s, 0 < r' i) (hf : ∀ i ∈ s, 0 < f i)
    (hA : ∀ i ∈ s, A i = f i * r' i)
    (hmix :
      let t := (∑ i ∈ s, w i * (r i) ^ (-γ)) ^ (-γ⁻¹)
      let μ := fun i ↦ w i * (r i) ^ (-γ) * t ^ γ
      ∏ i ∈ s, (f i) ^ (μ i) ≤ f₃) :
    let t := (∑ i ∈ s, w i * (r i) ^ (-γ)) ^ (-γ⁻¹)
    let t' := t ^ (γ + 1) * ∑ i ∈ s, w i * (r i) ^ (-(γ + 1)) * r' i
    (∑ i ∈ s, w i * (A i) ^ (-γ)) ^ (-γ⁻¹) ≤ f₃ * t' := by
  intro t t'
  set S : ℝ := ∑ i ∈ s, w i * (r i) ^ (-γ)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw_pos i hi) (Real.rpow_pos_of_pos (hr i hi) _)) hs
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hS_pos _
  have ht_pow : t ^ (-γ) = S := by
    dsimp [t]
    rw [← Real.rpow_mul hS_pos.le, neg_mul_neg, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  set μ : ι → ℝ := fun i ↦ w i * (r i) ^ (-γ) * t ^ γ
  have hμ_nn : ∀ i ∈ s, 0 ≤ μ i := fun i hi ↦ by
    have := hw_pos i hi; have := hr i hi; dsimp [μ]; positivity
  have hμ_sum : ∑ i ∈ s, μ i = 1 := by
    calc ∑ i ∈ s, μ i = S * t ^ γ := by dsimp [μ, S]; rw [Finset.sum_mul]
      _ = t ^ (-γ) * t ^ γ := by rw [ht_pow]
      _ = 1 := by rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
  have hA_pos : ∀ i ∈ s, 0 < A i := fun i hi ↦ hA i hi ▸ mul_pos (hf i hi) (hr' i hi)
  have ht'_eq : ∑ i ∈ s, μ i * (t * r' i / r i) = t' := by
    dsimp [t']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hri := hr i hi
    have hr_pow : (r i) ^ (-γ) / r i = (r i) ^ (-(γ + 1)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (r i), ← Real.rpow_add hri,
        show -γ + (-1 : ℝ) = -(γ + 1) by ring]
    have ht_add : t ^ γ * t = t ^ (γ + 1) := by rw [Real.rpow_add ht_pos, Real.rpow_one]
    dsimp [μ]
    calc w i * (r i) ^ (-γ) * t ^ γ * (t * r' i / r i)
        = (t ^ γ * t) * (w i * ((r i) ^ (-γ) / r i) * r' i) := by ring
      _ = t ^ (γ + 1) * (w i * (r i) ^ (-(γ + 1)) * r' i) := by rw [ht_add, hr_pow]
  have ham1 : ∏ i ∈ s, (t * r' i / r i) ^ (μ i) ≤ t' := by
    rw [← ht'_eq]
    exact Real.geom_mean_le_arith_mean_weighted s μ (fun i ↦ t * r' i / r i)
      hμ_nn hμ_sum fun i hi ↦ by have := hr i hi; have := hr' i hi; positivity
  set z : ι → ℝ := fun i ↦ (r i / (t * A i)) ^ γ
  have hz_pos : ∀ i ∈ s, 0 < z i := fun i hi ↦
    Real.rpow_pos_of_pos (div_pos (hr i hi) (mul_pos ht_pos (hA_pos i hi))) _
  have hμz_sum : ∑ i ∈ s, μ i * z i = ∑ i ∈ s, w i * (A i) ^ (-γ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hri := hr i hi; have hAi := hA_pos i hi
    dsimp [μ, z]
    rw [Real.div_rpow hri.le (mul_pos ht_pos hAi).le, Real.mul_rpow ht_pos.le hAi.le,
      Real.rpow_neg hri.le, Real.rpow_neg hAi.le]
    field_simp [(Real.rpow_pos_of_pos hri γ).ne', (Real.rpow_pos_of_pos ht_pos γ).ne',
      (Real.rpow_pos_of_pos hAi γ).ne']
  have ham2 : ∏ i ∈ s, (z i) ^ (μ i) ≤ ∑ i ∈ s, w i * (A i) ^ (-γ) := by
    rw [← hμz_sum]
    exact Real.geom_mean_le_arith_mean_weighted s μ z hμ_nn hμ_sum fun i hi ↦ (hz_pos i hi).le
  have hprod_z_pos : 0 < ∏ i ∈ s, (z i) ^ (μ i) :=
    Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hz_pos i hi) _
  have hpow2 : (∑ i ∈ s, w i * (A i) ^ (-γ)) ^ (-γ⁻¹) ≤
      (∏ i ∈ s, (z i) ^ (μ i)) ^ (-γ⁻¹) :=
    Real.rpow_le_rpow_of_nonpos hprod_z_pos ham2 (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
  have hprod_eq : (∏ i ∈ s, (z i) ^ (μ i)) ^ (-γ⁻¹) =
      (∏ i ∈ s, (f i) ^ (μ i)) * (∏ i ∈ s, (t * r' i / r i) ^ (μ i)) := by
    rw [← Real.finsetProd_rpow s _ (fun i hi ↦ Real.rpow_nonneg (hz_pos i hi).le _),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hri := hr i hi; have hfi := hf i hi; have hr'i := hr' i hi; have hAi := hA_pos i hi
    rw [← Real.mul_rpow hfi.le (by positivity : 0 ≤ t * r' i / r i),
      ← Real.rpow_mul (hz_pos i hi).le, mul_comm (μ i), Real.rpow_mul (hz_pos i hi).le]
    congr 1
    dsimp [z]
    rw [← Real.rpow_mul (div_pos hri (mul_pos ht_pos hAi)).le, mul_neg,
      mul_inv_cancel₀ hγ.ne', Real.rpow_neg_one, inv_div, hA i hi]
    ring
  rw [hprod_eq] at hpow2
  have hprod_r_nn : 0 ≤ ∏ i ∈ s, (t * r' i / r i) ^ (μ i) :=
    Finset.prod_nonneg fun i hi ↦
      Real.rpow_nonneg (by have := hr i hi; have := hr' i hi; positivity) _
  have hf₃_nn : 0 ≤ f₃ :=
    (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi).le _).trans hmix
  exact hpow2.trans (mul_le_mul hmix ham1 hprod_r_nn hf₃_nn)

private lemma negPowerMean_finset_compact_lintegral_le {ι : Type*}
    {γ : ℝ} (hγ : 0 < γ) {s : Finset ι} (hs : s.Nonempty)
    {w a d : ι → ℝ} (hw_pos : ∀ i ∈ s, 0 < w i)
    (ha : ∀ i ∈ s, 0 < a i) (had : ∀ i ∈ s, a i < d i)
    {f : ι → ℝ → ℝ} {h₃ : ℝ → ℝ}
    (hf_cont : ∀ i ∈ s, ContinuousOn (f i) (Icc (a i) (d i)))
    (hf_pos : ∀ i ∈ s, ∀ x ∈ Icc (a i) (d i), 0 < f i x)
    (hmix : ∀ r : ι → ℝ, (∀ i ∈ s, r i ∈ Icc (a i) (d i)) →
      let t := (∑ i ∈ s, w i * (r i) ^ (-γ)) ^ (-γ⁻¹)
      let μ := fun i ↦ w i * (r i) ^ (-γ) * t ^ γ
      ∏ i ∈ s, (f i (r i)) ^ (μ i) ≤ h₃ t) :
    ENNReal.ofReal ((∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ)) ^ (-γ⁻¹)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₃ t) := by
  have hquant : ∀ i : ι, ∃ r : ℝ → ℝ, i ∈ s →
      0 < (∫ x in a i..d i, f i x) ∧ Continuous r ∧
        (∀ u ∈ Icc (0 : ℝ) 1, r u ∈ Icc (a i) (d i)) ∧
        (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt r ((∫ x in a i..d i, f i x) / f i (r u)) u) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨hA, r, hr_cont, _, _, hr_mem, hr_deriv⟩ :=
        exists_quantile_inverse_Icc' (had i hi) (hf_cont i hi) (hf_pos i hi)
      exact ⟨r, fun _ ↦ ⟨hA, hr_cont, hr_mem, hr_deriv⟩⟩
    · exact ⟨fun _ ↦ 1, fun h' ↦ absurd h' hi⟩
  choose r hr_spec using hquant
  set A : ι → ℝ := fun i ↦ ∫ x in a i..d i, f i x
  have hA_pos : ∀ i ∈ s, 0 < A i := fun i hi ↦ (hr_spec i hi).1
  have hr_cont : ∀ i ∈ s, Continuous (r i) := fun i hi ↦ (hr_spec i hi).2.1
  have hr_mem : ∀ i ∈ s, ∀ u ∈ Icc (0 : ℝ) 1, r i u ∈ Icc (a i) (d i) :=
    fun i hi ↦ (hr_spec i hi).2.2.1
  have hr_deriv : ∀ i ∈ s, ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (r i) (A i / f i (r i u)) u :=
    fun i hi ↦ (hr_spec i hi).2.2.2
  have hr_pos : ∀ i ∈ s, ∀ u ∈ Icc (0 : ℝ) 1, 0 < r i u :=
    fun i hi u hu ↦ (ha i hi).trans_le (hr_mem i hi u hu).1
  set S : ℝ → ℝ := fun u ↦ ∑ i ∈ s, w i * (r i u) ^ (-γ)
  set t : ℝ → ℝ := fun u ↦ (S u) ^ (-γ⁻¹)
  set r' : ι → ℝ → ℝ := fun i u ↦ A i / f i (r i u)
  set t' : ℝ → ℝ := fun u ↦ t u ^ (γ + 1) * ∑ i ∈ s, w i * (r i u) ^ (-(γ + 1)) * r' i u
  have hS_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < S u := fun u hu ↦
    Finset.sum_pos (fun i hi ↦ mul_pos (hw_pos i hi) (Real.rpow_pos_of_pos (hr_pos i hi u hu) _)) hs
  have ht_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < t u := fun u hu ↦ Real.rpow_pos_of_pos (hS_pos u hu) _
  have ht_cont : ContinuousOn t (Icc 0 1) := by
    refine ContinuousOn.rpow_const ?_ fun u hu ↦ Or.inl (hS_pos u hu).ne'
    refine continuousOn_finsetSum s fun i hi ↦ continuousOn_const.mul ?_
    exact (hr_cont i hi).continuousOn.rpow_const fun u hu ↦ Or.inl (hr_pos i hi u hu).ne'
  have ht_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt t (t' u) u := fun u hu ↦ by
    have hu' := Ioo_subset_Icc_self hu
    have hSu := hS_pos u hu'
    have hS_deriv : HasDerivAt S
        (∑ i ∈ s, w i * (-γ * (r i u) ^ (-γ - 1) * r' i u)) u := by
      refine HasDerivAt.fun_sum fun i hi ↦ ?_
      have hd := ((hr_deriv i hi u hu).rpow_const (p := -γ)
        (Or.inl (hr_pos i hi u hu').ne')).const_mul (w i)
      exact hd.congr_deriv (by ring)
    refine (hS_deriv.rpow_const (p := -γ⁻¹) (Or.inl hSu.ne')).congr_deriv ?_
    have hpow_id : (S u) ^ (-γ⁻¹ - 1) = t u ^ (γ + 1) := by
      dsimp [t]
      rw [show -γ⁻¹ - 1 = (-γ⁻¹) * (γ + 1) by field_simp [hγ.ne']; ring, Real.rpow_mul hSu.le]
    have hsum_id : ∑ i ∈ s, w i * (-γ * (r i u) ^ (-γ - 1) * r' i u) =
        (-γ) * ∑ i ∈ s, w i * (r i u) ^ (-(γ + 1)) * r' i u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show -γ - 1 = -(γ + 1) by ring]
      ring
    dsimp [t']
    rw [hpow_id, hsum_id]
    field_simp [hγ.ne']
  have ht'_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < t' u := fun u hu ↦ by
    refine mul_pos (Real.rpow_pos_of_pos (ht_pos u hu) _) (Finset.sum_pos (fun i hi ↦ ?_) hs)
    have := hw_pos i hi; have := hr_pos i hi u hu
    have : 0 < r' i u := div_pos (hA_pos i hi) (hf_pos i hi (r i u) (hr_mem i hi u hu))
    positivity
  have hint_Icc : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  have ht_mono : MonotoneOn t (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ht_cont
      (fun u hu ↦ (ht_deriv u (hint_Icc ▸ hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu' : u ∈ Ioo (0 : ℝ) 1 := hint_Icc ▸ hu
        rw [(ht_deriv u hu').deriv]
        exact (ht'_pos u (Ioo_subset_Icc_self hu')).le)
  set C : ℝ := (∑ i ∈ s, w i * (A i) ^ (-γ)) ^ (-γ⁻¹)
  have hLHS : ENNReal.ofReal C = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal C := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hmono_int : ENNReal.ofReal C ≤
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (t' u) * ENNReal.ofReal (h₃ (t u)) := by
    rw [hLHS]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' := Ioo_subset_Icc_self hu
    have hpw := negPowerMean_finset_pointwise_step hγ hs hw_pos
      (fun i hi ↦ hr_pos i hi u hu')
      (fun i hi ↦ div_pos (hA_pos i hi) (hf_pos i hi (r i u) (hr_mem i hi u hu')))
      (fun i hi ↦ hf_pos i hi (r i u) (hr_mem i hi u hu'))
      (fun i hi ↦ (mul_div_cancel₀ _ (hf_pos i hi (r i u) (hr_mem i hi u hu')).ne').symm)
      (hmix (fun i ↦ r i u) (fun i hi ↦ hr_mem i hi u hu'))
    rw [← ENNReal.ofReal_mul (ht'_pos u hu').le, mul_comm (t' u)]
    exact ENNReal.ofReal_le_ofReal hpw
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioo (fun u hu ↦ (ht_deriv u hu).hasDerivWithinAt)
    (ht_mono.mono Ioo_subset_Icc_self) (fun x ↦ ENNReal.ofReal (h₃ x))
  have himg_sub : t '' Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ht_pos u (Ioo_subset_Icc_self hu)
  exact hmono_int.trans (hchg.symm.le.trans (lintegral_mono_set himg_sub))

/-- **Finite-family 1D harmonic-mean integral inequality for antitone functions**: for `γ > 0`,
a nonempty finite index set `s`, positive weights `w` on `s` summing to `1`, nonnegative antitone
functions `h i` on `(0, ∞)`, and an arbitrary function `h₃` satisfying
`∏ i ∈ s, h i (r i) ^ μ i ≤ h₃ t` whenever `r i > 0` and `h i (r i) > 0` (where
`t = (∑ i ∈ s, w i * (r i) ^ (-γ)) ^ (-γ⁻¹)` and `μ i = w i * (r i) ^ (-γ) * t ^ γ`),
if `∀ i ∈ s, ENNReal.ofReal c ≤ ∫⁻ r in Ioi 0, ENNReal.ofReal (h i r)` (with `c ≥ 0`), then
`ENNReal.ofReal c ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (h₃ t)`. -/
theorem negPowerMean_finset_lintegral_Ioi_le_of_antitone {ι : Type*}
    {γ : ℝ} (hγ : 0 < γ) {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {h : ι → ℝ → ℝ} {h₃ : ℝ → ℝ}
    (hh_nn : ∀ i ∈ s, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ h i x)
    (hh_anti : ∀ i ∈ s, AntitoneOn (h i) (Ioi 0))
    (hmix : ∀ r : ι → ℝ, (∀ i ∈ s, 0 < r i) → (∀ i ∈ s, 0 < h i (r i)) →
      let t := (∑ i ∈ s, w i * (r i) ^ (-γ)) ^ (-γ⁻¹)
      let μ := fun i ↦ w i * (r i) ^ (-γ) * t ^ γ
      ∏ i ∈ s, (h i (r i)) ^ (μ i) ≤ h₃ t)
    {c : ℝ} (hc_nn : 0 ≤ c)
    (hc_le : ∀ i ∈ s, ENNReal.ofReal c ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (h i x)) :
    ENNReal.ofReal c ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₃ t) := by
  rcases hc_nn.eq_or_lt with rfl | hc_pos
  · simp
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hy_ne : y ≠ ⊤ := ne_top_of_lt hy
  have hy_lt : y.toReal < c := by
    rw [← ENNReal.ofReal_toReal hy_ne] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hy
  set b : ℝ := max y.toReal (c / 2)
  have hb_pos : 0 < b := (half_pos hc_pos).trans_le (le_max_right _ _)
  have hb_lt : b < c := max_lt hy_lt (half_lt_self hc_pos)
  have hy_le_b : y ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_toReal hy_ne]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hb_lt_int : ∀ i ∈ s, ENNReal.ofReal b < ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (h i x) :=
    fun i hi ↦ ((ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hb_lt).trans_le (hc_le i hi)
  have hstep : ∀ i : ι, ∃ data : ℝ × ℝ × (ℝ → ℝ), i ∈ s →
      0 < data.1 ∧ data.1 < data.2.1 ∧ ContinuousOn data.2.2 (Icc data.1 data.2.1) ∧
        (∀ x ∈ Icc data.1 data.2.1, 0 < data.2.2 x ∧ data.2.2 x ≤ h i x) ∧
        ENNReal.ofReal b ≤ ENNReal.ofReal (∫ x in data.1..data.2.1, data.2.2 x) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨a, d, ha, had, f, hf_cont, hf_bnds, hle⟩ :=
        exists_continuous_pos_le_of_antitone (hh_nn i hi) (hh_anti i hi) (hb_lt_int i hi)
      exact ⟨(a, d, f), fun _ ↦ ⟨ha, had, hf_cont, hf_bnds, hle⟩⟩
    · exact ⟨(1, 2, fun _ ↦ 1), fun h' ↦ absurd h' hi⟩
  choose data hdata using hstep
  set a : ι → ℝ := fun i ↦ (data i).1
  set d : ι → ℝ := fun i ↦ (data i).2.1
  set f : ι → ℝ → ℝ := fun i ↦ (data i).2.2
  have hcomp := negPowerMean_finset_compact_lintegral_le hγ hs hw_pos
    (fun i hi ↦ (hdata i hi).1) (fun i hi ↦ (hdata i hi).2.1)
    (fun i hi ↦ (hdata i hi).2.2.1) (fun i hi x hx ↦ ((hdata i hi).2.2.2.1 x hx).1)
    fun r hr ↦ by
      intro t μ
      have hr_pos : ∀ i ∈ s, 0 < r i := fun i hi ↦ (hdata i hi).1.trans_le (hr i hi).1
      have hS_pos : 0 < ∑ i ∈ s, w i * (r i) ^ (-γ) :=
        Finset.sum_pos (fun i hi ↦ mul_pos (hw_pos i hi) (Real.rpow_pos_of_pos (hr_pos i hi) _)) hs
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hS_pos _
      have hf_pos : ∀ i ∈ s, 0 < f i (r i) := fun i hi ↦ ((hdata i hi).2.2.2.1 (r i) (hr i hi)).1
      have hf_le : ∀ i ∈ s, f i (r i) ≤ h i (r i) :=
        fun i hi ↦ ((hdata i hi).2.2.2.1 (r i) (hr i hi)).2
      have hh_pos : ∀ i ∈ s, 0 < h i (r i) := fun i hi ↦ (hf_pos i hi).trans_le (hf_le i hi)
      have hprod_le : ∏ i ∈ s, (f i (r i)) ^ (μ i) ≤ ∏ i ∈ s, (h i (r i)) ^ (μ i) := by
        refine Finset.prod_le_prod₀ (fun i hi ↦ Real.rpow_nonneg (hf_pos i hi).le _) fun i hi ↦ ?_
        have hμ_nn : 0 ≤ μ i := by
          have := hw_pos i hi; have := hr_pos i hi; dsimp [μ]; positivity
        exact Real.rpow_le_rpow (hf_pos i hi).le (hf_le i hi) hμ_nn
      exact hprod_le.trans (hmix r hr_pos hh_pos)
  have hb_le_A : ∀ i ∈ s, b ≤ ∫ x in a i..d i, f i x := fun i hi ↦ by
    have hA_nn : 0 ≤ ∫ x in a i..d i, f i x :=
      intervalIntegral.integral_nonneg (hdata i hi).2.1.le fun x hx ↦
        ((hdata i hi).2.2.2.1 x hx).1.le
    exact (ENNReal.ofReal_le_ofReal_iff hA_nn).mp (hdata i hi).2.2.2.2
  have hb_le_mean : b ≤ (∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ)) ^ (-γ⁻¹) := by
    have hsum_pos : 0 < ∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ) :=
      Finset.sum_pos (fun i hi ↦ mul_pos (hw_pos i hi)
        (Real.rpow_pos_of_pos (hb_pos.trans_le (hb_le_A i hi)) _)) hs
    have hsum_le : ∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ) ≤ b ^ (-γ) := by
      calc ∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ)
          ≤ ∑ i ∈ s, w i * b ^ (-γ) := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hb_pos (hb_le_A i hi) (neg_nonpos.mpr hγ.le))
              (hw_pos i hi).le
        _ = (∑ i ∈ s, w i) * b ^ (-γ) := (Finset.sum_mul s w (b ^ (-γ))).symm
        _ = b ^ (-γ) := by rw [hw_sum, one_mul]
    have hpow := Real.rpow_le_rpow_of_nonpos hsum_pos hsum_le
      (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
    rwa [← Real.rpow_mul hb_pos.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one] at hpow
  exact hy_le_b.trans ((ENNReal.ofReal_le_ofReal hb_le_mean).trans hcomp)

/-- **Sharp finite-family 1D harmonic-mean integral inequality for antitone functions**: for
`γ > 0`, a nonempty finite index set `s`, positive weights `w` on `s`, nonnegative antitone
functions `h i` on `(0, ∞)` with finite positive integrals `I i = ∫⁻ x in Ioi 0, ofReal (h i x)`,
and an arbitrary function `h₃` satisfying `∏ i ∈ s, h i (r i) ^ μ i ≤ h₃ t` whenever `r i > 0`
and `h i (r i) > 0` (where `t = (∑ i ∈ s, w i * (r i) ^ (-γ)) ^ (-γ⁻¹)` and
`μ i = w i * (r i) ^ (-γ) * t ^ γ`), one has
`ENNReal.ofReal ((∑ i ∈ s, w i * (I i).toReal ^ (-γ)) ^ (-γ⁻¹)) ≤ ∫⁻ t in Ioi 0, ofReal (h₃ t)`. -/
theorem negPowerMean_finset_rpow_lintegral_Ioi_le_of_antitone {ι : Type*}
    {γ : ℝ} (hγ : 0 < γ) {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw_pos : ∀ i ∈ s, 0 < w i)
    {h : ι → ℝ → ℝ} {h₃ : ℝ → ℝ}
    (hh_nn : ∀ i ∈ s, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ h i x)
    (hh_anti : ∀ i ∈ s, AntitoneOn (h i) (Ioi 0))
    (hh_pos : ∀ i ∈ s, 0 < ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (h i x))
    (hh_fin : ∀ i ∈ s, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (h i x) < ⊤)
    (hmix : ∀ r : ι → ℝ, (∀ i ∈ s, 0 < r i) → (∀ i ∈ s, 0 < h i (r i)) →
      let t := (∑ i ∈ s, w i * (r i) ^ (-γ)) ^ (-γ⁻¹)
      let μ := fun i ↦ w i * (r i) ^ (-γ) * t ^ γ
      ∏ i ∈ s, (h i (r i)) ^ (μ i) ≤ h₃ t) :
    ENNReal.ofReal ((∑ i ∈ s, w i *
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (h i x)).toReal ^ (-γ)) ^ (-γ⁻¹)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h₃ t) := by
  set I : ι → ℝ := fun i ↦ (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (h i x)).toReal
  have hI_pos : ∀ i ∈ s, 0 < I i :=
    fun i hi ↦ ENNReal.toReal_pos (hh_pos i hi).ne' (hh_fin i hi).ne
  set S : ℝ := ∑ i ∈ s, w i * (I i) ^ (-γ)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw_pos i hi) (Real.rpow_pos_of_pos (hI_pos i hi) _)) hs
  set M : ℝ := S ^ (-γ⁻¹)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hS_pos _
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hy_ne : y ≠ ⊤ := ne_top_of_lt hy
  have hy_lt : y.toReal < M := by
    rw [← ENNReal.ofReal_toReal hy_ne] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp hy
  set θ : ℝ := max (y.toReal / M) (1 / 2)
  have hθ_pos : 0 < θ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  have hθ_lt : θ < 1 := max_lt ((div_lt_one hM_pos).mpr hy_lt) (by norm_num)
  have hy_le_θM : y ≤ ENNReal.ofReal (θ * M) := by
    rw [← ENNReal.ofReal_toReal hy_ne]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hM_pos).mp (le_max_left (y.toReal / M) (1 / 2)))
  have hθI_lt : ∀ i ∈ s,
      ENNReal.ofReal (θ * I i) < ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (h i x) := fun i hi ↦ by
    have hlt : θ * I i < I i := mul_lt_of_lt_one_left (hI_pos i hi) hθ_lt
    rw [← ENNReal.ofReal_toReal (hh_fin i hi).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (hI_pos i hi)).mpr hlt
  have hstep : ∀ i : ι, ∃ data : ℝ × ℝ × (ℝ → ℝ), i ∈ s →
      0 < data.1 ∧ data.1 < data.2.1 ∧ ContinuousOn data.2.2 (Icc data.1 data.2.1) ∧
        (∀ x ∈ Icc data.1 data.2.1, 0 < data.2.2 x ∧ data.2.2 x ≤ h i x) ∧
        ENNReal.ofReal (θ * I i) ≤ ENNReal.ofReal (∫ x in data.1..data.2.1, data.2.2 x) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨a, d, ha, had, f, hf_cont, hf_bnds, hle⟩ :=
        exists_continuous_pos_le_of_antitone (hh_nn i hi) (hh_anti i hi) (hθI_lt i hi)
      exact ⟨(a, d, f), fun _ ↦ ⟨ha, had, hf_cont, hf_bnds, hle⟩⟩
    · exact ⟨(1, 2, fun _ ↦ 1), fun h' ↦ absurd h' hi⟩
  choose data hdata using hstep
  set a : ι → ℝ := fun i ↦ (data i).1
  set d : ι → ℝ := fun i ↦ (data i).2.1
  set f : ι → ℝ → ℝ := fun i ↦ (data i).2.2
  have hcomp := negPowerMean_finset_compact_lintegral_le hγ hs hw_pos
    (fun i hi ↦ (hdata i hi).1) (fun i hi ↦ (hdata i hi).2.1)
    (fun i hi ↦ (hdata i hi).2.2.1) (fun i hi x hx ↦ ((hdata i hi).2.2.2.1 x hx).1)
    fun r hr ↦ by
      intro t μ
      have hr_pos : ∀ i ∈ s, 0 < r i := fun i hi ↦ (hdata i hi).1.trans_le (hr i hi).1
      have hSr_pos : 0 < ∑ i ∈ s, w i * (r i) ^ (-γ) :=
        Finset.sum_pos (fun i hi ↦ mul_pos (hw_pos i hi) (Real.rpow_pos_of_pos (hr_pos i hi) _)) hs
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hSr_pos _
      have hf_pos : ∀ i ∈ s, 0 < f i (r i) := fun i hi ↦ ((hdata i hi).2.2.2.1 (r i) (hr i hi)).1
      have hf_le : ∀ i ∈ s, f i (r i) ≤ h i (r i) :=
        fun i hi ↦ ((hdata i hi).2.2.2.1 (r i) (hr i hi)).2
      have hh_pos' : ∀ i ∈ s, 0 < h i (r i) := fun i hi ↦ (hf_pos i hi).trans_le (hf_le i hi)
      have hprod_le : ∏ i ∈ s, (f i (r i)) ^ (μ i) ≤ ∏ i ∈ s, (h i (r i)) ^ (μ i) := by
        refine Finset.prod_le_prod₀ (fun i hi ↦ Real.rpow_nonneg (hf_pos i hi).le _) fun i hi ↦ ?_
        have hμ_nn : 0 ≤ μ i := by
          have := hw_pos i hi; have := hr_pos i hi; dsimp [μ]; positivity
        exact Real.rpow_le_rpow (hf_pos i hi).le (hf_le i hi) hμ_nn
      exact hprod_le.trans (hmix r hr_pos hh_pos')
  have hθI_le_A : ∀ i ∈ s, θ * I i ≤ ∫ x in a i..d i, f i x := fun i hi ↦ by
    have hA_nn : 0 ≤ ∫ x in a i..d i, f i x :=
      intervalIntegral.integral_nonneg (hdata i hi).2.1.le fun x hx ↦
        ((hdata i hi).2.2.2.1 x hx).1.le
    exact (ENNReal.ofReal_le_ofReal_iff hA_nn).mp (hdata i hi).2.2.2.2
  have hθM_le_mean : θ * M ≤ (∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ)) ^ (-γ⁻¹) := by
    have hsum_pos : 0 < ∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ) :=
      Finset.sum_pos (fun i hi ↦ mul_pos (hw_pos i hi)
        (Real.rpow_pos_of_pos ((mul_pos hθ_pos (hI_pos i hi)).trans_le (hθI_le_A i hi)) _)) hs
    have hsum_le : ∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ) ≤ θ ^ (-γ) * S := by
      calc ∑ i ∈ s, w i * (∫ x in a i..d i, f i x) ^ (-γ)
          ≤ ∑ i ∈ s, w i * (θ * I i) ^ (-γ) := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (mul_pos hθ_pos (hI_pos i hi))
                (hθI_le_A i hi) (neg_nonpos.mpr hγ.le))
              (hw_pos i hi).le
        _ = ∑ i ∈ s, θ ^ (-γ) * (w i * (I i) ^ (-γ)) := Finset.sum_congr rfl fun i hi ↦ by
            rw [Real.mul_rpow hθ_pos.le (hI_pos i hi).le]; ring
        _ = θ ^ (-γ) * S := (Finset.mul_sum s _ _).symm
    have hpow := Real.rpow_le_rpow_of_nonpos hsum_pos hsum_le
      (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
    rwa [Real.mul_rpow (Real.rpow_pos_of_pos hθ_pos _).le hS_pos.le,
      ← Real.rpow_mul hθ_pos.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one] at hpow
  exact hy_le_θM.trans ((ENNReal.ofReal_le_ofReal hθM_le_mean).trans hcomp)

/-- **Finite-family $L_{-1/p}$-mean inequality for Keith Ball ray integrals of antitone profiles**:
for `p > 0`, a nonempty finite index set `s`, positive weights `w` on `s`, vectors `x : ι → E`,
and functions `g : ι → E → ℝ`, `g₃ : E → ℝ` with nonnegative antitone ray profiles
`t ↦ g i (t • x i)` on `(0, ∞)` and finite positive ray integrals `I_p(g i, x i) ∈ (0, ∞)`
satisfying the ray-mixing bound
`∏ i ∈ s, g i (r i • x i) ^ (w i * (M / r i)) ≤ g₃ (M • ∑ i ∈ s, w i • x i)`
where `M = (∑ i ∈ s, w i * (r i)⁻¹)⁻¹`, one has
`ENNReal.ofReal ((∑ i ∈ s, w i * (ballBodyIntegral p (g i) (x i)).toReal ^ (-p⁻¹)) ^ (-p)) ≤
  ballBodyIntegral p g₃ (∑ i ∈ s, w i • x i)`. -/
theorem ballBodyIntegral_negPowerMean_finset_le_of_antitone
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*}
    {p : ℝ} (hp : 0 < p) {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw_pos : ∀ i ∈ s, 0 < w i)
    {g : ι → E → ℝ} {g₃ : E → ℝ} {x : ι → E}
    (hg_nn : ∀ i ∈ s, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g i (t • x i))
    (hg_anti : ∀ i ∈ s, AntitoneOn (fun t : ℝ ↦ g i (t • x i)) (Ioi 0))
    (hx_pos : ∀ i ∈ s, 0 < ballBodyIntegral p (g i) (x i))
    (hx_fin : ∀ i ∈ s, ballBodyIntegral p (g i) (x i) < ⊤)
    (hmix : ∀ r : ι → ℝ, (∀ i ∈ s, 0 < r i) → (∀ i ∈ s, 0 < g i (r i • x i)) →
      let M := (∑ i ∈ s, w i * (r i)⁻¹)⁻¹
      ∏ i ∈ s, g i (r i • x i) ^ (w i * (M / r i)) ≤ g₃ (M • ∑ i ∈ s, w i • x i)) :
    ENNReal.ofReal ((∑ i ∈ s, w i * (ballBodyIntegral p (g i) (x i)).toReal ^ (-p⁻¹)) ^ (-p)) ≤
      ballBodyIntegral p g₃ (∑ i ∈ s, w i • x i) := by
  set I : ι → ℝ := fun i ↦ (ballBodyIntegral p (g i) (x i)).toReal
  have hI_pos : ∀ i ∈ s, 0 < I i :=
    fun i hi ↦ ENNReal.toReal_pos (hx_pos i hi).ne' (hx_fin i hi).ne
  set α : ι → ℝ := fun i ↦ (I i) ^ p⁻¹
  have hα_pos : ∀ i ∈ s, 0 < α i := fun i hi ↦ Real.rpow_pos_of_pos (hI_pos i hi) _
  set den : ℝ := ∑ i ∈ s, w i / α i
  have hden_pos : 0 < den :=
    Finset.sum_pos (fun i hi ↦ div_pos (hw_pos i hi) (hα_pos i hi)) hs
  set τ : ℝ := den⁻¹
  have hτ_pos : 0 < τ := inv_pos.mpr hden_pos
  have hmean_eq : (∑ i ∈ s, w i * (I i) ^ (-p⁻¹)) ^ (-p) = τ ^ p := by
    have hden_eq : ∑ i ∈ s, w i * (I i) ^ (-p⁻¹) = den :=
      Finset.sum_congr rfl fun i hi ↦ by
        dsimp [α]; rw [Real.rpow_neg (hI_pos i hi).le, div_eq_mul_inv]
    rw [hden_eq, Real.rpow_neg hden_pos.le, ← Real.inv_rpow hden_pos.le]
  have hI_unit : ∀ i ∈ s, ballBodyIntegral p (g i) (α i • x i) = 1 := fun i hi ↦ by
    rw [ballBodyIntegral_smul (hα_pos i hi) (g i) (x i),
      ← ENNReal.ofReal_toReal (hx_fin i hi).ne,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hα_pos i hi).le _)]
    have hmul : (α i) ^ (-p) * I i = 1 := by
      rw [Real.rpow_neg (hα_pos i hi).le,
        show (α i) ^ p = I i from Real.rpow_inv_rpow (hI_pos i hi).le hp.ne',
        inv_mul_cancel₀ (hI_pos i hi).ne']
    rw [hmul, ENNReal.ofReal_one]
  set w' : ι → ℝ := fun i ↦ w i * τ / α i
  have hw'_pos : ∀ i ∈ s, 0 < w' i := fun i hi ↦ by
    have := hw_pos i hi; have := hα_pos i hi; dsimp [w']; positivity
  have hw'_sum : ∑ i ∈ s, w' i = 1 := by
    calc ∑ i ∈ s, w' i = (∑ i ∈ s, w i / α i) * τ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by dsimp [w']; ring
      _ = den * den⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hden_pos.ne'
  set z : E := ∑ i ∈ s, w i • x i
  have h1 := negPowerMean_finset_lintegral_Ioi_le_of_antitone (γ := p⁻¹) (inv_pos.mpr hp) hs
    hw'_pos hw'_sum
    (h := fun i r ↦ g i (r ^ p⁻¹ • (α i • x i)))
    (h₃ := fun t ↦ g₃ (t ^ p⁻¹ • (τ • z)))
    (fun i hi r hr ↦ by
      rw [smul_smul]
      exact hg_nn i hi _ (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hr) _) (hα_pos i hi)))
    (fun i hi r₁ hr₁ r₂ hr₂ h12 ↦ by
      dsimp only; rw [smul_smul, smul_smul]
      exact hg_anti i hi
        (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hr₁) _) (hα_pos i hi))
        (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hr₂) _) (hα_pos i hi))
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (mem_Ioi.mp hr₁).le h12 (inv_nonneg.mpr hp.le)) (hα_pos i hi).le))
    (fun r hr hh ↦ by
      intro t μ
      set u : ι → ℝ := fun i ↦ (r i) ^ p⁻¹ * α i
      have hu_pos : ∀ i ∈ s, 0 < u i :=
        fun i hi ↦ mul_pos (Real.rpow_pos_of_pos (hr i hi) _) (hα_pos i hi)
      have hgu_pos : ∀ i ∈ s, 0 < g i (u i • x i) := fun i hi ↦ by
        simpa only [u, smul_smul] using hh i hi
      set M : ℝ := (∑ i ∈ s, w i * (u i)⁻¹)⁻¹
      have hS_pos : 0 < ∑ i ∈ s, w' i * (r i) ^ (-p⁻¹) :=
        Finset.sum_pos (fun i hi ↦ mul_pos (hw'_pos i hi) (Real.rpow_pos_of_pos (hr i hi) _)) hs
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hS_pos _
      have ht_inv : t ^ (-p⁻¹) = ∑ i ∈ s, w' i * (r i) ^ (-p⁻¹) := by
        dsimp [t]
        rw [← Real.rpow_mul hS_pos.le, neg_mul_neg, inv_inv, mul_inv_cancel₀ hp.ne', Real.rpow_one]
      have hscale : t ^ p⁻¹ * τ = M := by
        have hinv_eq : (t ^ p⁻¹ * τ)⁻¹ = M⁻¹ := by
          have hM_inv : M⁻¹ = ∑ i ∈ s, w i * (u i)⁻¹ := inv_inv _
          rw [hM_inv, mul_inv, ← Real.rpow_neg ht_pos.le, ht_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hri := hr i hi; have hαi := hα_pos i hi
          dsimp [w', u]
          rw [mul_inv, ← Real.rpow_neg hri.le]
          field_simp [hτ_pos.ne', hαi.ne']
        exact inv_inj.mp hinv_eq
      have hμ_eq : ∀ i ∈ s, μ i = w i * (M / u i) := fun i hi ↦ by
        have hri := hr i hi; have hαi := hα_pos i hi
        dsimp [μ, w', u]
        rw [Real.rpow_neg hri.le, ← hscale]
        field_simp [hαi.ne', (Real.rpow_pos_of_pos hri p⁻¹).ne']
      have hprod_eq : ∏ i ∈ s, g i ((r i) ^ p⁻¹ • (α i • x i)) ^ (μ i) =
          ∏ i ∈ s, g i (u i • x i) ^ (w i * (M / u i)) :=
        Finset.prod_congr rfl fun i hi ↦ by rw [smul_smul, hμ_eq i hi]
      rw [hprod_eq, smul_smul, hscale]
      exact hmix u hu_pos hgu_pos)
    zero_le_one
    (fun i hi ↦ by
      rw [← ballBodyIntegral_eq_lintegral_rpow_inv hp (g i) (α i • x i), hI_unit i hi,
        ENNReal.ofReal_one])
  rw [ENNReal.ofReal_one, ← ballBodyIntegral_eq_lintegral_rpow_inv hp g₃ (τ • z),
    ballBodyIntegral_smul hτ_pos g₃ z] at h1
  have hcancel : ENNReal.ofReal (τ ^ p) * ENNReal.ofReal (τ ^ (-p)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hτ_pos.le _), ← Real.rpow_add hτ_pos,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hmul := mul_le_mul_left h1 (ENNReal.ofReal (τ ^ p))
  rw [one_mul] at hmul
  calc ENNReal.ofReal ((∑ i ∈ s, w i * (I i) ^ (-p⁻¹)) ^ (-p))
      = ENNReal.ofReal (τ ^ p) := by rw [hmean_eq]
    _ ≤ ENNReal.ofReal (τ ^ (-p)) * ballBodyIntegral p g₃ z * ENNReal.ofReal (τ ^ p) := hmul
    _ = (ENNReal.ofReal (τ ^ p) * ENNReal.ofReal (τ ^ (-p))) * ballBodyIntegral p g₃ z := by ring
    _ = ballBodyIntegral p g₃ z := by rw [hcancel, one_mul]

end AntitoneHarmonicMean

end Convex
