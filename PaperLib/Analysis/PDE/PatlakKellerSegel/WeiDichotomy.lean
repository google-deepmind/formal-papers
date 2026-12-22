/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PatlakKellerSegel.MildSolution
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.PDE.PatlakKellerSegel.HeatFluxContinuity

/-!
# Dongyi Wei's $8\pi$ Dichotomy and Heat-Kernel Monotonicity for 2D Patlak–Keller–Segel

This module provides Dongyi Wei's critical-mass $8\pi$ global well-posedness versus finite-time
blow-up dichotomy (declared as a `megatheorem` pillar) and a complete proof under standard Lean
axioms of mass conservation and Wei's heat-kernel differential monotonicity inequality for
nonnegative mild solutions of the two-dimensional parabolic–elliptic Patlak–Keller–Segel system
on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

No new public definitions; this module operates on
`PatlakKellerSegel.IsNonnegTwoDPKSMildSolutionUpTo` and
`PatlakKellerSegel.IsMaximalTwoDPKSMildSolution` from
`PaperLib.Analysis.PDE.PatlakKellerSegel.MildSolution`.

## Main results

* `PaperLib.PatlakKellerSegel.wei_twod_pks_dichotomy`: `megatheorem` stating Wei's $8\pi$ dichotomy
  `T_star = ∞ ↔ ∫ n₀ ≤ 8 * π` for nonnegative `n₀ ∈ L¹(ℝ²)` without moment or entropy assumptions.
* `PaperLib.PatlakKellerSegel.wei_twod_pks_heat_monotonicity`: proved under standard Lean axioms —
  total `L¹` mass conservation and Wei's differential inequality for
  `τ ↦ (heatKernel (s - τ) ⋆ n τ) z`.
* `PaperLib.PatlakKellerSegel.isNonnegTwoDPKSMildSolutionUpTo_mass_conserved`,
  `PaperLib.PatlakKellerSegel.isNonnegTwoDPKSMildSolutionUpTo_heat_monotonicity`,
  `PaperLib.PatlakKellerSegel.isMaximalTwoDPKSMildSolution_zero`: consequences proved under
  standard Lean axioms.
* `PaperLib.PatlakKellerSegel.maximalTwoDPKSMildSolution_exists_of_nonneg`,
  `PaperLib.PatlakKellerSegel.maximalTwoDPKSMildSolution_global_iff`,
  `PaperLib.PatlakKellerSegel.maximalTwoDPKSMildSolution_lt_top_of_gt_eight_pi`,
  `PaperLib.PatlakKellerSegel.isMaximalTwoDPKSMildSolution_critical_gaussian_global`:
  `@[megatheorem_corollary]` consequences of `wei_twod_pks_dichotomy`.

## References

* Dongyi Wei, *Global well-posedness and blow-up for the 2-D Patlak–Keller–Segel equation*,
  *J. Funct. Anal.* **274** (2018), no. 2, 388–401, DOI: `10.1016/j.jfa.2017.10.019`.
* Olga A. Ladyženskaja, Vsevolod A. Solonnikov, and Nina N. Ural'ceva,
  *Linear and Quasi-linear Equations of Parabolic Type*, Amer. Math. Soc., 1968,
  DOI: `10.1090/mmono/023`.
* Patrick Maheux, *Upper bounds for the blow-up time of the 2-D parabolic-elliptic
  Patlak-Keller-Segel model of chemotaxis*, arXiv:2306.07076 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace PaperLib.PatlakKellerSegel

open Filter _root_.MeasureTheory Module _root_.PatlakKellerSegel Real Set Topology TauCeti
open scoped Convolution ENNReal NNReal

/-- **Dongyi Wei's 2D Patlak–Keller–Segel critical-mass dichotomy**
(D. Wei, *Global well-posedness and blow-up for the 2-D Patlak–Keller–Segel equation*,
*J. Funct. Anal.* **274** (2018), no. 2, 388–401, p. 390):

For every integrable, a.e. nonnegative initial density `n₀ : EuclideanSpace ℝ (Fin 2) → ℝ`,
there exists a unique maximal nonnegative mild solution `(T_star, n)` in the weak-$L^1$ / Kato
class `[0, T_star)` (`0 < T_star ≤ ∞`), conserving the total `L¹` mass for all `0 ≤ t < T_star`,
such that `T_star = ∞` if and only if `∫ x, n₀ x ≤ 8 * π`. -/
megatheorem wei_twod_pks_dichotomy
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) :
    ∃ (T_star : ℝ≥0∞) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMaximalTwoDPKSMildSolution n₀ T_star n ∧
      (T_star = ⊤ ↔ ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ≤ 8 * π) ∧
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_star →
        ∫ x : EuclideanSpace ℝ (Fin 2), n t x = ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev μ2 : Measure (E2 × E2) := volume.prod volume

private lemma ae_nonneg_mul_prod {f : E2 → ℝ} (hf : 0 ≤ᵐ[volume] f) :
    ∀ᵐ p : E2 × E2 ∂μ2, 0 ≤ f p.1 * f p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,
    Measure.quasiMeasurePreserving_snd.ae hf] with _ h1 h2
  exact mul_nonneg h1 h2

private lemma integrable_mul_prod_of_bounded {f : E2 → ℝ} (hf : Integrable f) (φ : E2 × E2 → ℝ)
    (hφ_meas : AEStronglyMeasurable φ μ2) (B : ℝ) (hφ_bd : ∀ p : E2 × E2, |φ p| ≤ B) :
    Integrable (fun p : E2 × E2 ↦ φ p * (f p.1 * f p.2)) μ2 := by
  have hprod : Integrable (fun p : E2 × E2 ↦ f p.1 * f p.2) μ2 := hf.mul_prod hf
  refine (hprod.norm.const_mul B).mono' (hφ_meas.mul hprod.aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hφ_bd p) (norm_nonneg _)

/-! ### Mass Conservation, Semigroup Duhamel Convolution, and Wei's Monotonicity -/

section MassAndMonotonicity

open scoped InnerProductSpace

private lemma Ioo_eq_union_Ico {a t : ℝ} (ha : 0 < a) (hat : a < t) :
    Set.Ioo (0 : ℝ) t = Set.Ioo 0 a ∪ Set.Ico a t := by
  ext τ; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
  constructor
  · intro ⟨h1, h2⟩
    rcases lt_or_ge τ a with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith

private lemma exists_real_gt_ofReal_lt {t : ℝ} {T_star : ℝ≥0∞} (ht0 : 0 ≤ t)
    (htT : ENNReal.ofReal t < T_star) :
    ∃ T : ℝ, 0 < T ∧ t < T ∧ ENNReal.ofReal T < T_star := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between htT
  refine ⟨r.toReal,
    ENNReal.toReal_pos ((bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal t).trans_lt hr_gt).ne' hr_lt.ne_top,
    (ENNReal.ofReal_lt_iff_lt_toReal ht0 hr_lt.ne_top).mp hr_gt, ?_⟩
  rwa [ENNReal.ofReal_toReal hr_lt.ne_top]

private lemma eLpNorm_sq_le_of_kato {τ C₀ : ℝ} {f : E2 → ℝ} (hτ : 0 < τ)
    (hC₀ : τ ^ (1 / 4 : ℝ) * (eLpNorm f ((4 : ℝ≥0∞) / 3) volume).toReal ≤ C₀) :
    (eLpNorm f ((4 : ℝ≥0∞) / 3) volume).toReal ^ 2 ≤ C₀ ^ 2 * τ ^ (-(1 / 2 : ℝ)) := by
  have hLp : (eLpNorm f ((4 : ℝ≥0∞) / 3) volume).toReal ≤ C₀ * τ ^ (-(1 / 4 : ℝ)) := by
    calc (eLpNorm f ((4 : ℝ≥0∞) / 3) volume).toReal
        = τ ^ (-(1 / 4 : ℝ)) * (τ ^ (1 / 4 : ℝ) *
            (eLpNorm f ((4 : ℝ≥0∞) / 3) volume).toReal) := by
          rw [← mul_assoc, ← rpow_add hτ]; norm_num
      _ ≤ τ ^ (-(1 / 4 : ℝ)) * C₀ := mul_le_mul_of_nonneg_left hC₀ (by positivity)
      _ = C₀ * τ ^ (-(1 / 4 : ℝ)) := mul_comm _ _
  calc (eLpNorm f ((4 : ℝ≥0∞) / 3) volume).toReal ^ 2
      ≤ (C₀ * τ ^ (-(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hLp 2
    _ = C₀ ^ 2 * (τ ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ) := by rw [mul_pow, rpow_two]
    _ = C₀ ^ 2 * τ ^ (-(1 / 2 : ℝ)) := by rw [← rpow_mul hτ.le]; norm_num

private lemma integrableOn_rpow_neg_half_Ioo (a : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 a) volume :=
  (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by norm_num)).1.congr_set_ae
    Ioo_ae_eq_Ioc

private lemma integrableOn_sub_rpow_mul_rpow {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)))
      (Set.Ioo 0 t) volume := by
  have hhalf : 0 < t / 2 := half_pos ht
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (t - τ) ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Set.Ioo 0 t)) :=
    (((continuousOn_const.sub continuousOn_id).rpow_const fun _ (hτ : _ ∈ Set.Ioo 0 t) ↦
      Or.inl (sub_pos.mpr hτ.2).ne').mul
      (continuousOn_id.rpow_const fun _ (hτ : _ ∈ Set.Ioo 0 t) ↦ Or.inl hτ.1.ne')
    ).aestronglyMeasurable measurableSet_Ioo
  rw [Ioo_eq_union_Ico hhalf (half_lt_self ht)]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_rpow_neg_half_Ioo (t / 2)).const_mul ((t / 2) ^ (-(1 / 2 : ℝ)))).mono'
      (hmeas.mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right (by linarith)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (by linarith [hτ.2]) _)
      (rpow_nonneg hτ.1.le _))]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos hhalf (by linarith [hτ.2]) (by norm_num)) (rpow_nonneg hτ.1.le _)
  · have hsub_int : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-(1 / 2 : ℝ))) (Set.Ico (t / 2) t)
        volume := by
      have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t / 2)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t).symm.1
      rw [show t - t / 2 = t / 2 by ring, sub_zero] at h1
      exact (h1.congr_set_ae Ioo_ae_eq_Ioc).congr_set_ae Ioo_ae_eq_Ico.symm
    have hsub : Set.Ico (t / 2) t ⊆ Set.Ioo 0 t := fun _ hτ ↦ ⟨hhalf.trans_le hτ.1, hτ.2⟩
    refine (hsub_int.mul_const ((t / 2) ^ (-(1 / 2 : ℝ)))).mono'
      (hmeas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with τ hτ
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (sub_pos.mpr hτ.2).le _)
      (rpow_nonneg (hhalf.le.trans hτ.1) _))]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hhalf hτ.1 (by norm_num))
      (rpow_nonneg (sub_pos.mpr hτ.2).le _)

private lemma heatDivConvolution_integrable_and_zero_integral {σ : ℝ} (hσ : 0 < σ)
    {F : E2 → E2} (hF : Integrable F) :
    Integrable (fun p : E2 × E2 ↦ fderiv ℝ (heatKernel σ) (p.1 - p.2) (F p.2)) μ2 ∧
    Integrable (heatDivConvolution σ F) volume ∧
    ∫ x : E2, ‖heatDivConvolution σ F x‖ ≤ √2 * σ ^ (-(1 / 2 : ℝ)) * ∫ y : E2, ‖F y‖ ∧
    ∫ x : E2, heatDivConvolution σ F x = 0 := by
  obtain ⟨_, hgrad_le⟩ := integral_norm_fderiv_heatKernel_le hσ
  have hmeas : AEStronglyMeasurable
      (fun p : E2 × E2 ↦ fderiv ℝ (heatKernel σ) (p.1 - p.2) (F p.2)) μ2 :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      ((continuous_fderiv_heatKernel_planar hσ).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      hF.aestronglyMeasurable.comp_snd
  have hlint : ∫⁻ p, ‖fderiv ℝ (heatKernel σ) (p.1 - p.2) (F p.2)‖ₑ ∂μ2 ≤
      ENNReal.ofReal (√2 * σ ^ (-(1 / 2 : ℝ))) * ∫⁻ y : E2, ‖F y‖ₑ := by
    have hker_meas : AEMeasurable
        (fun p : E2 × E2 ↦ ‖fderiv ℝ (heatKernel σ) (p.1 - p.2)‖ₑ * ‖F p.2‖ₑ) μ2 :=
      ((continuous_eNorm.comp ((continuous_fderiv_heatKernel_planar hσ).comp
        (continuous_fst.sub continuous_snd))).measurable.aemeasurable).mul
        hF.aestronglyMeasurable.eNorm.comp_snd
    calc _ ≤ ∫⁻ p, ‖fderiv ℝ (heatKernel σ) (p.1 - p.2)‖ₑ * ‖F p.2‖ₑ ∂μ2 :=
          lintegral_mono fun p ↦ by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _)
      _ = ∫⁻ y : E2, ∫⁻ x : E2, ‖fderiv ℝ (heatKernel σ) (x - y)‖ₑ * ‖F y‖ₑ :=
          lintegral_prod_symm (fun p ↦ ‖fderiv ℝ (heatKernel σ) (p.1 - p.2)‖ₑ * ‖F p.2‖ₑ) hker_meas
      _ = ∫⁻ y : E2, (∫⁻ w : E2, ‖fderiv ℝ (heatKernel σ) w‖ₑ) * ‖F y‖ₑ :=
          lintegral_congr fun y ↦ by rw [lintegral_mul_const' _ _ eNorm_ne_top,
            lintegral_sub_right_eq_self (fun w ↦ ‖fderiv ℝ (heatKernel σ) w‖ₑ) y]
      _ = (∫⁻ w : E2, ‖fderiv ℝ (heatKernel σ) w‖ₑ) * ∫⁻ y : E2, ‖F y‖ₑ :=
          lintegral_const_mul'' _ hF.aestronglyMeasurable.eNorm
      _ ≤ _ := by
          gcongr
          rw [← ofReal_integral_norm_eq_lintegral_eNorm
            (memLp_one_iff_integrable.mp (memLp_fderiv_heatKernel hσ le_rfl))]
          exact ENNReal.ofReal_le_ofReal hgrad_le
  have hprod_int : Integrable (fun p : E2 × E2 ↦ fderiv ℝ (heatKernel σ) (p.1 - p.2) (F p.2)) μ2 :=
    ⟨hmeas, hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2)⟩
  have hH_eq : heatDivConvolution σ F =
      fun x ↦ ∫ y : E2, fderiv ℝ (heatKernel σ) (x - y) (F y) := funext (heatDivConvolution_def σ F)
  have hH_int : Integrable (heatDivConvolution σ F) volume := hH_eq ▸ hprod_int.integral_prod_left
  refine ⟨hprod_int, hH_int, ?_, ?_⟩
  · have hreal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2).ne hlint
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hprod_int,
      ← ofReal_integral_norm_eq_lintegral_eNorm hF,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at hreal
    calc ∫ x : E2, ‖heatDivConvolution σ F x‖
        ≤ ∫ x : E2, ∫ y : E2, ‖fderiv ℝ (heatKernel σ) (x - y) (F y)‖ :=
          integral_mono hH_int.norm hprod_int.norm.integral_prod_left fun x ↦ by
            rw [heatDivConvolution_def]; exact norm_integral_le_integral_norm _
      _ = ∫ p, ‖fderiv ℝ (heatKernel σ) (p.1 - p.2) (F p.2)‖ ∂μ2 :=
          (integral_prod _ hprod_int.norm).symm
      _ ≤ √2 * σ ^ (-(1 / 2 : ℝ)) * ∫ y : E2, ‖F y‖ := hreal
  · rw [hH_eq, (integral_prod _ hprod_int).symm.trans (integral_prod_symm _ hprod_int)]
    have hzero (y : E2) : ∫ x : E2, fderiv ℝ (heatKernel σ) (x - y) (F y) = 0 := by
      rw [integral_sub_right_eq_self (fun w ↦ fderiv ℝ (heatKernel σ) w (F y)) y]
      exact integral_fderiv_heatKernel_apply_eq_zero hσ (F y)
    simp [hzero]

private lemma mildSolutionOn_spacetime_integrable_and_mass {n₀ : E2 → ℝ} {T : ℝ} {n : ℝ → E2 → ℝ}
    (hsol : IsNonnegTwoDPKSMildSolutionOn n₀ T n) {t : ℝ} (ht0 : 0 < t) (htT : t < T) :
    Integrable
        (fun p : ℝ × E2 ↦
          heatDivConvolution (t - p.1) (fun y ↦ n p.1 y • chemotacticGrad (n p.1) y) p.2)
        ((volume.restrict (Set.Ioo 0 t)).prod volume) ∧
    ∫ x : E2, n t x = ∫ x : E2, n₀ x := by
  obtain ⟨C_hls, hC_hls_nn, hC_hls⟩ := exists_hls_planarDrift_bound
  have hn₀_int : Integrable n₀ := hsol.integrable_initial
  have hcont_joint := continuousOn_heatDivConvolution_joint hsol
  rcases hsol with ⟨⟨_, _, _, hmem, ⟨C₀, _, hC₀⟩, hflux, hduh⟩, _⟩
  set G : ℝ × E2 → ℝ := fun p ↦
    heatDivConvolution (t - p.1) (fun y ↦ n p.1 y • chemotacticGrad (n p.1) y) p.2
  have hG_meas : AEStronglyMeasurable G ((volume.restrict (Set.Ioo 0 t)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hcont_joint.comp
      ((continuous_fst.prodMk (continuous_const.sub continuous_fst)).prodMk continuous_snd
      ).continuousOn fun _ (hp : _ ∈ Set.Ioo 0 t ×ˢ Set.univ) ↦
        ⟨⟨⟨hp.1.1, hp.1.2.trans htT⟩, sub_pos.mpr hp.1.2⟩, trivial⟩
    ).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hslice (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 t) : Integrable (fun x : E2 ↦ G (τ, x)) volume ∧
      ∫ x : E2, ‖G (τ, x)‖ ≤
        (√2 * C_hls * C₀ ^ 2) * ((t - τ) ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ))) ∧
      ∫ x : E2, G (τ, x) = 0 := by
    have hτT : τ ∈ Set.Ioo 0 T := ⟨hτ.1, hτ.2.trans htT⟩
    obtain ⟨_, hH_int, hH_le, hH_zero⟩ :=
      heatDivConvolution_integrable_and_zero_integral (sub_pos.mpr hτ.2) (hflux τ hτT).2
    refine ⟨hH_int, ?_, hH_zero⟩
    have hflux_le := (hC_hls (n τ) (hmem τ hτT)).2 (hflux τ hτT).2
    have hLp_sq := eLpNorm_sq_le_of_kato hτ.1 (hC₀ τ hτT)
    have hcoef_nn : 0 ≤ √2 * (t - τ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (sqrt_nonneg 2) (rpow_nonneg (sub_pos.mpr hτ.2).le _)
    calc ∫ x : E2, ‖G (τ, x)‖
        ≤ √2 * (t - τ) ^ (-(1 / 2 : ℝ)) * ∫ y : E2, ‖n τ y • chemotacticGrad (n τ) y‖ := hH_le
      _ ≤ √2 * (t - τ) ^ (-(1 / 2 : ℝ)) * (C_hls * (C₀ ^ 2 * τ ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (hflux_le.trans (mul_le_mul_of_nonneg_left hLp_sq hC_hls_nn)) hcoef_nn
      _ = _ := by ring
  have hG_int : Integrable G ((volume.restrict (Set.Ioo 0 t)).prod volume) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ; exact (hslice τ hτ).1
    · refine ((integrableOn_sub_rpow_mul_rpow ht0).const_mul (√2 * C_hls * C₀ ^ 2)).mono'
        hG_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (hslice τ hτ).2.1
  refine ⟨hG_int, ?_⟩
  have hconv_mass : ∫ x : E2, (heatKernel t ⋆ n₀) x = ∫ x : E2, n₀ x := by
    rw [integral_convolution (.lsmul ℝ ℝ) (integrable_heatKernel ht0) hn₀_int]
    simp [integral_heatKernel ht0]
  have hduh_zero : ∫ x : E2, ∫ τ in Set.Ioo 0 t, G (τ, x) = 0 := by
    rw [(integral_prod_symm G hG_int).symm, integral_prod G hG_int]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ (hslice τ hτ).2.2
  rw [integral_congr_ae ((hduh t ⟨ht0, htT⟩).mono fun _ hx ↦ hx.2),
    integral_sub ((integrable_heatKernel ht0).integrable_convolution (.lsmul ℝ ℝ) hn₀_int)
      hG_int.integral_prod_right, hconv_mass, hduh_zero, sub_zero]

private lemma heatKernel_convolution_duhamel {n₀ : E2 → ℝ} {T : ℝ} {n : ℝ → E2 → ℝ}
    (hsol : IsNonnegTwoDPKSMildSolutionOn n₀ T n) {s t : ℝ} (ht0 : 0 < t) (hts : t < s)
    (htT : t < T) (z : E2) :
    (heatKernel (s - t) ⋆ n t) z =
      (heatKernel s ⋆ n₀) z -
        ∫ τ in Set.Ioo 0 t,
          heatDivConvolution (s - τ) (fun y ↦ n τ y • chemotacticGrad (n τ) y) z := by
  have hst : 0 < s - t := sub_pos.mpr hts
  have hn₀_int : Integrable n₀ := hsol.integrable_initial
  obtain ⟨hG_int, _⟩ := mildSolutionOn_spacetime_integrable_and_mass hsol ht0 htT
  have hduh := hsol.1.2.2.2.2.2.2 t ⟨ht0, htT⟩
  have hflux := hsol.1.2.2.2.2.2.1
  set C_hk : ℝ := (4 * π * (s - t)) ^ (-(Module.finrank ℝ E2 : ℝ) / 2)
  set p_st : E2 → ℝ := fun x ↦ heatKernel (s - t) (z - x)
  have hhk_cont : Continuous p_st :=
    (contDiff_heatKernel (k := ⊤) (s - t)).continuous.comp (continuous_const.sub continuous_id)
  have hmul_int {α : Type} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
      {μ : Measure α} {proj : α → E2} (hproj : Continuous proj) {g : α → ℝ} (hg : Integrable g μ) :
      Integrable (fun a ↦ p_st (proj a) * g a) μ :=
    (hg.norm.const_mul C_hk).mono'
      ((hhk_cont.comp hproj).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hst _).le]
        exact mul_le_mul_of_nonneg_right (heatKernel_le hst _) (norm_nonneg _))
  set G : ℝ × E2 → ℝ := fun p ↦
    heatDivConvolution (t - p.1) (fun y ↦ n p.1 y • chemotacticGrad (n p.1) y) p.2
  have hsplit : (heatKernel (s - t) ⋆ n t) z =
      (∫ x : E2, p_st x * (heatKernel t ⋆ n₀) x) -
        ∫ x : E2, p_st x * ∫ τ in Set.Ioo 0 t, G (τ, x) := by
    rw [convolution_lsmul_swap]
    have hae : (fun x : E2 ↦ p_st x • n t x) =ᵐ[volume]
        fun x ↦ p_st x * (heatKernel t ⋆ n₀) x - p_st x * ∫ τ in Set.Ioo 0 t, G (τ, x) :=
      hduh.mono fun _ hx ↦ by simp only [G, smul_eq_mul, hx.2, mul_sub]
    rw [integral_congr_ae hae, integral_sub
      (hmul_int (proj := fun x : E2 ↦ x) continuous_id
        ((integrable_heatKernel ht0).integrable_convolution (.lsmul ℝ ℝ) hn₀_int))
      (hmul_int (proj := fun x : E2 ↦ x) continuous_id hG_int.integral_prod_right)]
  have hterm1 : ∫ x : E2, p_st x * (heatKernel t ⋆ n₀) x = (heatKernel s ⋆ n₀) z := by
    have hmeas : AEStronglyMeasurable
        (fun p : E2 × E2 ↦ p_st p.1 * (heatKernel t (p.1 - p.2) * n₀ p.2)) μ2 :=
      (hhk_cont.comp continuous_fst).aestronglyMeasurable.mul
        (((contDiff_heatKernel (k := ⊤) t).continuous.comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          hn₀_int.aestronglyMeasurable.comp_snd)
    have hlint : ∫⁻ p, ‖p_st p.1 * (heatKernel t (p.1 - p.2) * n₀ p.2)‖ₑ ∂μ2 ≤
        ENNReal.ofReal C_hk * ∫⁻ y : E2, ‖n₀ y‖ₑ := by
      calc _ ≤ ∫⁻ p, ENNReal.ofReal C_hk * (‖heatKernel t (p.1 - p.2)‖ₑ * ‖n₀ p.2‖ₑ) ∂μ2 :=
            lintegral_mono fun _ ↦ by
              rw [eNorm_mul, eNorm_mul]
              exact mul_le_mul_left (by rw [← ofReal_norm, Real.norm_of_nonneg
                (heatKernel_pos hst _).le]; exact ENNReal.ofReal_le_ofReal (heatKernel_le hst _)) _
        _ = ENNReal.ofReal C_hk * ∫⁻ y : E2, ∫⁻ x : E2, ‖heatKernel t (x - y)‖ₑ * ‖n₀ y‖ₑ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_prod_symm (fun p ↦ ‖heatKernel t (p.1 - p.2)‖ₑ * ‖n₀ p.2‖ₑ)
                ((continuous_eNorm.comp ((contDiff_heatKernel (k := ⊤) t).continuous.comp
                  (continuous_fst.sub continuous_snd))).measurable.aemeasurable.mul
                  hn₀_int.aestronglyMeasurable.eNorm.comp_snd)]
        _ = ENNReal.ofReal C_hk * ∫⁻ y : E2, ‖n₀ y‖ₑ := by
            congr 1; refine lintegral_congr fun y ↦ ?_
            rw [lintegral_mul_const' _ _ eNorm_ne_top,
              lintegral_sub_right_eq_self (fun w ↦ ‖heatKernel t w‖ₑ) y,
              ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_heatKernel ht0),
              show ∫ w : E2, ‖heatKernel t w‖ = 1 from by
                simp_rw [Real.norm_of_nonneg (heatKernel_pos ht0 _).le]
                exact integral_heatKernel ht0, ENNReal.ofReal_one, one_mul]
    have hprod_int : Integrable
        (fun p : E2 × E2 ↦ p_st p.1 * (heatKernel t (p.1 - p.2) * n₀ p.2)) μ2 :=
      ⟨hmeas, hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn₀_int.2)⟩
    have hinner (x : E2) : p_st x * (heatKernel t ⋆ n₀) x =
        ∫ y : E2, p_st x * (heatKernel t (x - y) * n₀ y) := by
      rw [convolution_lsmul_swap, ← integral_const_mul]; simp only [smul_eq_mul]
    simp_rw [hinner]
    rw [(integral_prod _ hprod_int).symm.trans (integral_prod_symm _ hprod_int),
      convolution_lsmul_swap]
    congr 1; ext y
    have hsemi : ∫ x : E2, p_st x * heatKernel t (x - y) = heatKernel s (z - y) := by
      rw [show (fun x : E2 ↦ p_st x * heatKernel t (x - y)) =
          fun x ↦ heatKernel (s - t) (z - x) * heatKernel t ((z - y) - (z - x)) from
            funext fun x ↦ by rw [show (z - y) - (z - x) = x - y by abel],
        integral_sub_left_eq_self
          (fun u ↦ heatKernel (s - t) u * heatKernel t ((z - y) - u)) volume z]
      have h1 := congrFun (heatKernel_convolution_heatKernel (E := E2) hst ht0) (z - y)
      rw [convolution_lsmul, sub_add_cancel] at h1; simpa only [smul_eq_mul] using h1
    simp_rw [← mul_assoc, integral_mul_const, hsemi, smul_eq_mul]
  have hterm2 : ∫ x : E2, p_st x * ∫ τ in Set.Ioo 0 t, G (τ, x) =
      ∫ τ in Set.Ioo 0 t,
        heatDivConvolution (s - τ) (fun y ↦ n τ y • chemotacticGrad (n τ) y) z := by
    have hG_hk_int := hmul_int continuous_snd hG_int
    simp_rw [← integral_const_mul]
    rw [(integral_prod_symm _ hG_hk_int).symm, integral_prod _ hG_hk_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    obtain ⟨hxy_int, _, _, _⟩ := heatDivConvolution_integrable_and_zero_integral
      (sub_pos.mpr hτ.2) (hflux τ ⟨hτ.1, hτ.2.trans htT⟩).2
    set Fτ : E2 → E2 := fun y ↦ n τ y • chemotacticGrad (n τ) y
    have hxy_hk_int := hmul_int continuous_fst hxy_int
    have hinner (x : E2) : p_st x * G (τ, x) =
        ∫ y : E2, p_st x * fderiv ℝ (heatKernel (t - τ)) (x - y) (Fτ y) := by
      dsimp only [G, Fτ]; rw [heatDivConvolution_def, integral_const_mul]
    simp_rw [hinner]
    rw [(integral_prod _ hxy_hk_int).symm.trans (integral_prod_symm _ hxy_hk_int),
      heatDivConvolution_def]
    congr 1; ext y
    rw [integral_heatKernel_mul_fderiv_heatKernel hst (sub_pos.mpr hτ.2) z y (Fτ y),
      show (s - t) + (t - τ) = s - τ by ring]
  rw [hsplit, hterm1, hterm2]

private lemma wei_symmHeatDriftKernel_integral_lower_bound {σ M : ℝ} (hσ : 0 < σ) {f : E2 → ℝ}
    (hf_int : Integrable f volume) (hf_nn : 0 ≤ᵐ[volume] f) (hf_mass : ∫ x : E2, f x = M)
    (z : E2) :
    (3 * M / (8 * π * σ)) * (heatKernel σ ⋆ f) z - M ^ 2 / (16 * π ^ 2 * σ ^ 2) ≤
      (8 * π * σ)⁻¹ * ∫ p, symmHeatDriftKernel σ (p.1 - z) (p.2 - z) * (f p.1 * f p.2) ∂μ2 := by
  have hae_ne : ∀ᵐ p : E2 × E2 ∂μ2, p.1 ≠ p.2 := by
    have hmeas_ne : MeasurableSet {p : E2 × E2 | p.1 ≠ p.2} :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
    rw [Measure.ae_prod_iff_ae_ae hmeas_ne]
    exact ae_of_all _ fun _ ↦ by rw [ae_iff]; simp
  have hInt_symm := integrable_mul_prod_of_bounded hf_int
    (fun p : E2 × E2 ↦ symmHeatDriftKernel σ (p.1 - z) (p.2 - z))
    (measurable_symmHeatDriftKernel_sub z).aestronglyMeasurable (2 * π * σ)⁻¹
    (fun p ↦ abs_symmHeatDriftKernel_le hσ _ _)
  have hhk_bd (u : E2) : |heatKernel σ u| ≤ (4 * π * σ)⁻¹ := by
    rw [abs_of_pos (heatKernel_pos hσ _), heatKernel_apply_planar]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hInt_hk1 := integrable_mul_prod_of_bounded hf_int (fun p : E2 × E2 ↦ heatKernel σ (p.1 - z))
    ((contDiff_heatKernel (k := ⊤) σ).continuous.comp
      (continuous_fst.sub continuous_const)).aestronglyMeasurable (4 * π * σ)⁻¹ fun _ ↦ hhk_bd _
  have hInt_hk2 := integrable_mul_prod_of_bounded hf_int (fun p : E2 × E2 ↦ heatKernel σ (p.2 - z))
    ((contDiff_heatKernel (k := ⊤) σ).continuous.comp
      (continuous_snd.sub continuous_const)).aestronglyMeasurable (4 * π * σ)⁻¹ fun _ ↦ hhk_bd _
  set t1 : E2 × E2 → ℝ := fun p ↦ (3 / 2) * (heatKernel σ (p.1 - z) * (f p.1 * f p.2))
  set t2 : E2 × E2 → ℝ := fun p ↦ (3 / 2) * (heatKernel σ (p.2 - z) * (f p.1 * f p.2))
  set t3 : E2 × E2 → ℝ := fun p ↦ (2 * π * σ)⁻¹ * (f p.1 * f p.2)
  have ht1 : Integrable t1 μ2 := hInt_hk1.const_mul _
  have ht2 : Integrable t2 μ2 := hInt_hk2.const_mul _
  have ht3 : Integrable t3 μ2 := (hf_int.mul_prod hf_int).const_mul _
  have ht12 : Integrable (fun p : E2 × E2 ↦ t1 p + t2 p) μ2 := ht1.add ht2
  have hlb_eq : (fun p : E2 × E2 ↦ (3 / 2 * (heatKernel σ (p.1 - z) + heatKernel σ (p.2 - z)) -
        (2 * π * σ)⁻¹) * (f p.1 * f p.2)) = fun p ↦ (t1 p + t2 p) - t3 p :=
    funext fun _ ↦ by dsimp only [t1, t2, t3]; ring
  have hlb_le : ∫ p, ((t1 p + t2 p) - t3 p) ∂μ2 ≤
      ∫ p, symmHeatDriftKernel σ (p.1 - z) (p.2 - z) * (f p.1 * f p.2) ∂μ2 := by
    rw [← hlb_eq]
    refine integral_mono_ae (hlb_eq ▸ ht12.sub ht3) hInt_symm ?_
    filter_upwards [hae_ne, ae_nonneg_mul_prod hf_nn] with p hne hnn_p
    exact mul_le_mul_of_nonneg_right
      (wei_symmHeatDriftKernel_lower_bound hσ (fun h ↦ hne (sub_left_injective h))) hnn_p
  have hval_hk1 : ∫ p, heatKernel σ (p.1 - z) * (f p.1 * f p.2) ∂μ2 = (heatKernel σ ⋆ f) z * M := by
    rw [show (fun p : E2 × E2 ↦ heatKernel σ (p.1 - z) * (f p.1 * f p.2)) =
        fun p ↦ (heatKernel σ (z - p.1) * f p.1) * f p.2 from funext fun p ↦ by
          rw [show p.1 - z = -(z - p.1) by abel, heatKernel_neg]; ring,
      integral_prod_mul (fun y ↦ heatKernel σ (z - y) * f y) f, hf_mass, convolution_lsmul_swap]
    simp only [smul_eq_mul]
  have hval_hk2 : ∫ p, heatKernel σ (p.2 - z) * (f p.1 * f p.2) ∂μ2 = M * (heatKernel σ ⋆ f) z := by
    rw [show (fun p : E2 × E2 ↦ heatKernel σ (p.2 - z) * (f p.1 * f p.2)) =
        fun p ↦ f p.1 * (heatKernel σ (z - p.2) * f p.2) from funext fun p ↦ by
          rw [show p.2 - z = -(z - p.2) by abel, heatKernel_neg]; ring,
      integral_prod_mul f (fun w ↦ heatKernel σ (z - w) * f w), hf_mass, convolution_lsmul_swap]
    simp only [smul_eq_mul]
  have hlb_eval : ∫ p, ((t1 p + t2 p) - t3 p) ∂μ2 =
      3 * M * (heatKernel σ ⋆ f) z - (2 * π * σ)⁻¹ * M ^ 2 := by
    rw [integral_sub ht12 ht3, integral_add ht1 ht2]; dsimp only [t1, t2, t3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      hval_hk1, hval_hk2, integral_prod_mul f f, hf_mass]; ring
  have hfinal : (3 * M / (8 * π * σ)) * (heatKernel σ ⋆ f) z - M ^ 2 / (16 * π ^ 2 * σ ^ 2) =
      (8 * π * σ)⁻¹ * (3 * M * (heatKernel σ ⋆ f) z - (2 * π * σ)⁻¹ * M ^ 2) := by
    have hπ : π ≠ 0 := pi_ne_zero; have hσne : σ ≠ 0 := hσ.ne'; field_simp; ring
  rw [hfinal, ← hlb_eval]; exact mul_le_mul_of_nonneg_left hlb_le (by positivity)

/-- **Dongyi Wei's mass conservation and heat-kernel differential monotonicity inequality**
(D. Wei, *J. Funct. Anal.* **274** (2018), no. 2, 388–401, p. 397):

For any nonnegative mild solution `n` on `[0, T_star)` with initial datum `n₀` (`M := ∫ x, n₀ x`),
the total mass `∫ x, n t x = M` is preserved on `[0, T_star)`, and for all `z : ℝ²` and
`0 < t < min s T_star`, the heat regularization `τ ↦ (heatKernel (s - τ) ⋆ n τ) z` is
differentiable at `t` and satisfies:
$$\frac{3M}{8\pi(s - t)} (p_{s - t} \star n_t)(z) - \frac{M^2}{16\pi^2(s - t)^2}
  \le \frac{d}{dt} (p_{s - t} \star n_t)(z).$$ -/
theorem wei_twod_pks_heat_monotonicity
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) :
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_star →
      ∫ x : EuclideanSpace ℝ (Fin 2), n t x = ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ∧
    (∀ (s t : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      0 < t → t < s → ENNReal.ofReal t < T_star →
        DifferentiableAt ℝ (fun τ ↦ (heatKernel (s - τ) ⋆ n τ) z) t ∧
        (3 * (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (8 * π * (s - t))) *
            (heatKernel (s - t) ⋆ n t) z -
          (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ 2 / (16 * π ^ 2 * (s - t) ^ 2) ≤
          deriv (fun τ ↦ (heatKernel (s - τ) ⋆ n τ) z) t) := by
  have hmass : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_star →
      ∫ x : E2, n t x = ∫ x : E2, n₀ x := by
    intro t ht0 htT
    obtain ⟨T, hT_pos, ht_lt, hT_lt⟩ := exists_real_gt_ofReal_lt ht0 htT
    have hsol := hn.2 T hT_pos hT_lt
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · exact integral_congr_ae hsol.1.2.2.1
    · exact (mildSolutionOn_spacetime_integrable_and_mass hsol ht_pos ht_lt).2
  refine ⟨hmass, fun s t₀ z ht₀ hts htT ↦ ?_⟩
  obtain ⟨T, hT_pos, ht₀_lt_T, hT_lt⟩ := exists_real_gt_ofReal_lt ht₀.le htT
  have hsol : IsNonnegTwoDPKSMildSolutionOn n₀ T n := hn.2 T hT_pos hT_lt
  obtain ⟨C_hls, hC_hls_nn, hC_hls⟩ := exists_hls_planarDrift_bound
  set T' : ℝ := min s T; have ht₀_lt_T' : t₀ < T' := lt_min hts ht₀_lt_T
  set a : ℝ := t₀ / 2; have ha_pos : 0 < a := half_pos ht₀; have ha_lt : a < t₀ := half_lt_self ht₀
  set g : ℝ → ℝ := fun τ ↦
    heatDivConvolution (s - τ) (fun y ↦ n τ y • chemotacticGrad (n τ) y) z
  have hg_cont : ContinuousOn g (Set.Ioo 0 T') :=
    (continuousOn_heatDivConvolution_joint hsol).comp
      ((continuous_id.prodMk (continuous_const.sub continuous_id)).prodMk continuous_const
      ).continuousOn fun _ (hτ : _ ∈ Set.Ioo 0 T') ↦
        ⟨⟨⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩,
          sub_pos.mpr (hτ.2.trans_le (min_le_left _ _))⟩, trivial⟩
  have hg_intOn : ∀ t ∈ Set.Ioo 0 T', IntegrableOn g (Set.Ioo 0 t) volume := by
    intro t ht
    obtain ⟨C₀, _, hC₀⟩ := hsol.1.2.2.2.2.1
    have hst : 0 < s - t := sub_pos.mpr (ht.2.trans_le (min_le_left _ _))
    refine ((integrableOn_rpow_neg_half_Ioo t).const_mul
      ((4 * π * (s - t) ^ (3 / 2 : ℝ))⁻¹ * (C_hls * C₀ ^ 2))).mono'
      ((hg_cont.mono (Set.Ioo_subset_Ioo_right ht.2.le)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτT : τ ∈ Set.Ioo 0 T := ⟨hτ.1, hτ.2.trans (ht.2.trans_le (min_le_right _ _))⟩
    have hsτ : 0 < s - τ := sub_pos.mpr (hτ.2.trans (ht.2.trans_le (min_le_left _ _)))
    have h1 := norm_heatDivConvolution_le hsτ (hsol.1.2.2.2.2.2.1 τ hτT).2 z
    have h2 := (hC_hls (n τ) (hsol.1.2.2.2.1 τ hτT)).2 (hsol.1.2.2.2.2.2.1 τ hτT).2
    have hLp_sq := eLpNorm_sq_le_of_kato hτ.1 (hC₀ τ hτT)
    have hpow : (s - t) ^ (3 / 2 : ℝ) ≤ (s - τ) ^ (3 / 2 : ℝ) :=
      rpow_le_rpow hst.le (by linarith [hτ.2]) (by norm_num)
    have hinv_le : (4 * π * (s - τ) ^ (3 / 2 : ℝ))⁻¹ ≤ (4 * π * (s - t) ^ (3 / 2 : ℝ))⁻¹ := by
      gcongr
    calc ‖g τ‖
        ≤ (4 * π * (s - τ) ^ (3 / 2 : ℝ))⁻¹ * ∫ y : E2, ‖n τ y • chemotacticGrad (n τ) y‖ := h1
      _ ≤ (4 * π * (s - t) ^ (3 / 2 : ℝ))⁻¹ * (C_hls * (C₀ ^ 2 * τ ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul hinv_le (h2.trans (mul_le_mul_of_nonneg_left hLp_sq hC_hls_nn))
            (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hloc : (fun t ↦ (heatKernel (s - t) ⋆ n t) z) =ᶠ[𝓝 t₀]
      fun t ↦ ((heatKernel s ⋆ n₀) z - ∫ τ in Set.Ioo 0 a, g τ) - ∫ τ in a..t, g τ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t₀ ∈ Set.Ioo a T' from ⟨ha_lt, ht₀_lt_T'⟩)]
      with t ht
    have ht0 : 0 < t := ha_pos.trans ht.1
    rw [heatKernel_convolution_duhamel hsol ht0 (ht.2.trans_le (min_le_left _ _))
      (ht.2.trans_le (min_le_right _ _)) z]
    have hInt_t := hg_intOn t ⟨ht0, ht.2⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) a) (Set.Ico a t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    rw [Ioo_eq_union_Ico ha_pos ht.1, setIntegral_union hdisj measurableSet_Ico
        (hInt_t.mono_set (Set.Ioo_subset_Ioo_right ht.1.le))
        ((hInt_t.mono_set (Set.Ioo_subset_Ioo_left ha_pos.le)).congr_set_ae Ioo_ae_eq_Ico.symm),
      integral_Ico_eq_integral_Ioo, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo]; ring
  have hint_at₀ : IntervalIntegrable g volume a t₀ :=
    (hg_cont.mono (fun _ (hτ : _ ∈ Set.Icc a t₀) ↦
      ⟨ha_pos.trans_le hτ.1, hτ.2.trans_lt ht₀_lt_T'⟩)).intervalIntegrable_of_Icc ha_lt.le
  have hderiv_main : HasDerivAt (fun t ↦ (heatKernel (s - t) ⋆ n t) z) (-g t₀) t₀ :=
    ((intervalIntegral.integral_hasDerivAt_right hint_at₀
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo t₀ ⟨ht₀, ht₀_lt_T'⟩)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨ht₀, ht₀_lt_T'⟩))).const_sub _
    ).congr_of_eventuallyEq hloc
  refine ⟨hderiv_main.differentiableAt, ?_⟩
  rw [hderiv_main.deriv]
  have hσ : 0 < s - t₀ := sub_pos.mpr hts
  have hsymm := heatDivConvolution_eq_symmHeatDriftKernel_integral hσ
    (hC_hls (n t₀) (hsol.1.2.2.2.1 t₀ ⟨ht₀, ht₀_lt_T⟩)).1
    (hsol.1.2.2.2.2.2.1 t₀ ⟨ht₀, ht₀_lt_T⟩).1 z
  rw [show -g t₀ = (8 * π * (s - t₀))⁻¹ *
      ∫ p, symmHeatDriftKernel (s - t₀) (p.1 - z) (p.2 - z) * (n t₀ p.1 * n t₀ p.2) ∂μ2 by
    dsimp only [g]; rw [hsymm]; ring]
  exact wei_symmHeatDriftKernel_integral_lower_bound hσ (hsol.1.2.1.1 t₀ ⟨ht₀.le, ht₀_lt_T⟩)
    (hsol.2 t₀ ⟨ht₀.le, ht₀_lt_T⟩) (hmass t₀ ht₀.le htT) z

end MassAndMonotonicity

/-- Existence of a maximal nonnegative mild solution for any integrable a.e. nonnegative
initial datum `n₀` on `ℝ²`. -/
@[megatheorem_corollary]
theorem maximalTwoDPKSMildSolution_exists_of_nonneg
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) :
    ∃ (T_star : ℝ≥0∞) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMaximalTwoDPKSMildSolution n₀ T_star n := by
  obtain ⟨T_star, n, hmax, _⟩ := wei_twod_pks_dichotomy hn₀_int hn₀_nn
  exact ⟨T_star, n, hmax⟩

/-- Characterization of global existence for any maximal nonnegative mild solution:
`T_star = ⊤ ↔ ∫ x, n₀ x ≤ 8 * π`. -/
@[megatheorem_corollary]
theorem maximalTwoDPKSMildSolution_global_iff
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsMaximalTwoDPKSMildSolution n₀ T_star n) :
    T_star = ⊤ ↔ ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ≤ 8 * π := by
  obtain ⟨_, _, hmax', hglob', _⟩ :=
    wei_twod_pks_dichotomy hn.1.integrable_initial hn.1.nonneg_initial
  rwa [hn.unique_time hmax']

/-- Finite-time blow-up (`T_star < ⊤`) for any maximal nonnegative mild solution with
supercritical initial mass `8 * π < ∫ x, n₀ x`. -/
@[megatheorem_corollary]
theorem maximalTwoDPKSMildSolution_lt_top_of_gt_eight_pi
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsMaximalTwoDPKSMildSolution n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    T_star < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hle : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ≤ 8 * π :=
    (maximalTwoDPKSMildSolution_global_iff hn).mp htop
  linarith

/-- Conservation of total `L¹` mass for every nonnegative mild solution on `[0, T_star)`. -/
theorem isNonnegTwoDPKSMildSolutionUpTo_mass_conserved
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < T_star) :
    ∫ x : EuclideanSpace ℝ (Fin 2), n t x = ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x :=
  (wei_twod_pks_heat_monotonicity hn).1 t ht0 ht

/-- Differential monotonicity and differentiability for `t ↦ (heatKernel (s - t) ⋆ n t) z`
on `(0, min s T_star)` for any nonnegative mild solution on `[0, T_star)`. -/
theorem isNonnegTwoDPKSMildSolutionUpTo_heat_monotonicity
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    {s t : ℝ} (ht0 : 0 < t) (hts : t < s) (htT : ENNReal.ofReal t < T_star)
    (z : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun τ ↦ (heatKernel (s - τ) ⋆ n τ) z) t ∧
    (3 * (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) / (8 * π * (s - t))) *
        (heatKernel (s - t) ⋆ n t) z -
      (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ 2 / (16 * π ^ 2 * (s - t) ^ 2) ≤
      deriv (fun τ ↦ (heatKernel (s - τ) ⋆ n τ) z) t :=
  (wei_twod_pks_heat_monotonicity hn).2 s t z ht0 hts htT

/-- The zero trajectory `(⊤, 0)` is the unique maximal nonnegative mild solution for `n₀ = 0`. -/
theorem isMaximalTwoDPKSMildSolution_zero :
    IsMaximalTwoDPKSMildSolution 0 ⊤ 0 := by
  refine ⟨⟨by simp, fun _ hT _ ↦ isNonnegTwoDPKSMildSolutionOn_zero hT⟩, fun T' n' hn' ↦ ?_⟩
  refine ⟨le_top, fun t ht0 htT ↦ ?_⟩
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), n' t x = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using
      isNonnegTwoDPKSMildSolutionUpTo_mass_conserved hn' ht0 htT
  obtain ⟨T, hT_pos, ht_lt, hT_lt⟩ := exists_real_gt_ofReal_lt ht0 htT
  have hsol := hn'.2 T hT_pos hT_lt
  exact (integral_eq_zero_iff_of_nonneg_ae (hsol.2 t ⟨ht0, ht_lt⟩)
    (hsol.1.2.1.1 t ⟨ht0, ht_lt⟩)).mp hmass

/-- Critical-mass global existence witness: for the Gaussian initial datum `(8 * π) • heatKernel 1`
of exact critical mass `8 * π`, a global nonnegative maximal mild solution exists on `[0, ∞)`. -/
@[megatheorem_corollary]
theorem isMaximalTwoDPKSMildSolution_critical_gaussian_global :
    ∃ n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsMaximalTwoDPKSMildSolution ((8 * π) • heatKernel 1) ⊤ n := by
  have hint : Integrable ((8 * π) • heatKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (integrable_heatKernel one_pos).const_mul (8 * π)
  have hnn : 0 ≤ᵐ[volume] ((8 * π) • heatKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    ae_of_all _ fun x ↦ mul_nonneg (by positivity) (heatKernel_pos one_pos x).le
  obtain ⟨T_star, n, hmax, hglob, _⟩ := wei_twod_pks_dichotomy hint hnn
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), ((8 * π) • heatKernel 1) x ≤ 8 * π := by
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_heatKernel one_pos,
      mul_one, le_rfl]
  rw [hglob.mpr hmass] at hmax
  exact ⟨n, hmax⟩

end PaperLib.PatlakKellerSegel

end
