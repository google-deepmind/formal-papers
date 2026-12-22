module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.Concentration.AntiConcentration.PaleyZygmund
public import PaperLib.Probability.RandomMatrix.SymmetricEntryLaw

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# Esseen Small-Ball Smoothing, Exponential Tilts, and Inverse Littlewood–Offord

Fourier-analytic small-ball inequalities, exponentially tilted Esseen bounds, symmetrized
characteristic-function decay, and the Rudelson–Vershynin inverse Littlewood–Offord and
small-ball / large-deviation decorrelation theorems for sub-Gaussian random vectors.

## Main declarations

* `ProbabilityTheory.measureReal_abs_sub_le_of_charFun`,
  `ProbabilityTheory.levyConc_le_integral_charFun`,
  `ProbabilityTheory.measureReal_abs_sub_le_and_ge_tilted_esseen`,
  `ProbabilityTheory.measureReal_abs_sub_le_and_inner_ge_tilted_esseen`.
* `ProbabilityTheory.HasColEntryLaw.hasSubgaussianMGF_inner`,
  `ProbabilityTheory.HasColEntryLaw.integrable_exp_inner`,
  `ProbabilityTheory.HasColEntryLaw.integral_exp_inner_le`,
  `ProbabilityTheory.HasColEntryLaw.isSubgaussianUnitVar_inner`.
* `ProbabilityTheory.abs_cos_pi_le_one_sub_two_torusDist_sq`,
  `ProbabilityTheory.IsSubgaussianUnitVar.prod_integral_abs_cos_two_pi_le_exp_of_forall_torusNorm`,
  `ProbabilityTheory.prod_integral_abs_cos_two_pi_le_exp_of_forall_torusNorm`,
  `ProbabilityTheory.prod_integral_abs_cos_two_pi_le_exp_neg_inf_torusNorm_sq`,
  `ProbabilityTheory.norm_integral_cexp_tilted_inner_le_of_forall_torusNorm`,
  `ProbabilityTheory.exists_const_tilted_charFun_bound`.
* `ProbabilityTheory.exists_rv_inverse_littlewood_offord`,
  `ProbabilityTheory.exists_linear_small_ball_large_dev_neg_corr`,
  `ProbabilityTheory.exists_nontrivial_esseen_small_ball_witness`.
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Classical and exponentially tilted Esseen small-ball inequalities -/

section EsseenSmoothing

private lemma two_div_pi_le_sinc_of_abs_le_pi_div_two {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc u := by
  have haux : ∀ {t : ℝ}, 0 ≤ t → t ≤ Real.pi / 2 → 2 / Real.pi ≤ Real.sinc t := by
    intro t ht0 ht
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.sinc_zero]
      exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    · rw [Real.sinc_of_ne_zero ht_pos.ne', le_div_iff₀ ht_pos]
      exact Real.mul_le_sin ht0 ht
  rcases le_total 0 u with hu0 | hu0
  · exact haux hu0 ((abs_of_nonneg hu0) ▸ hu)
  · rw [← Real.sinc_neg]
    exact haux (neg_nonneg.mpr hu0) (by rwa [abs_of_nonpos hu0] at hu)

private lemma one_le_eight_mul_fejerSincKernel_of_abs_le {y δ : ℝ} (hδ : 0 < δ)
    (hy : |y| ≤ δ) : 1 ≤ 8 * δ * fejerSincKernel (Real.pi / δ) y := by
  set u : ℝ := Real.pi / δ * y / 2
  have hu : |u| ≤ Real.pi / 2 := by
    dsimp [u]
    rw [show Real.pi / δ * y / 2 = Real.pi / (2 * δ) * y by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc Real.pi / (2 * δ) * |y|
        ≤ Real.pi / (2 * δ) * δ := by gcongr
      _ = Real.pi / 2 := by field_simp
  have hsinc : 1 / 2 ≤ Real.sinc u := by
    calc (1 / 2 : ℝ) = 2 / 4 := by norm_num
      _ ≤ 2 / Real.pi := div_le_div_of_nonneg_left zero_le_two Real.pi_pos Real.pi_lt_four.le
      _ ≤ Real.sinc u := two_div_pi_le_sinc_of_abs_le_pi_div_two hu
  have hsq : 1 / 4 ≤ Real.sinc u ^ 2 := by nlinarith
  rw [fejerSincKernel_def]
  change 1 ≤ 8 * δ * ((Real.pi / δ) / (2 * Real.pi) * Real.sinc u ^ 2)
  have hcoef : 8 * δ * ((Real.pi / δ) / (2 * Real.pi)) = 4 := by
    field_simp [Real.pi_pos.ne', hδ.ne']; ring
  nlinarith

private lemma continuous_tiltedCharFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : Ω → ℝ} (hZ : Measurable Z) (hW : Measurable W)
    (hint : Integrable (fun ω ↦ Real.exp (W ω)) P) :
    Continuous fun θ : ℝ ↦
      ∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I + (W ω : ℂ)) ∂P := by
  refine continuous_of_dominated (bound := fun ω ↦ Real.exp (W ω)) (fun θ ↦ ?_) (fun θ ↦ ?_)
    hint (ae_of_all P fun ω ↦ ?_)
  · exact (by fun_prop : Measurable fun ω ↦
      Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I + (W ω : ℂ))).aestronglyMeasurable
  · exact ae_of_all P fun ω ↦ by rw [Complex.norm_exp]; simp
  · fun_prop

private lemma norm_tiltedCharFun_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z W : Ω → ℝ) (θ : ℝ) :
    ‖∫ ω, Complex.exp ((2 * Real.pi * (-θ) * Z ω : ℝ) * Complex.I + (W ω : ℂ)) ∂P‖ =
      ‖∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I + (W ω : ℂ)) ∂P‖ := by
  have hconj : (∫ ω, Complex.exp ((2 * Real.pi * (-θ) * Z ω : ℝ) * Complex.I + (W ω : ℂ)) ∂P) =
      starRingEnd ℂ
        (∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I + (W ω : ℂ)) ∂P) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hconj, RCLike.norm_conj]

/-- **Exponentially tilted Esseen small-ball inequality (two-observable form).** For measurable
real observables `Z W : Ω → ℝ` on a probability space `(Ω, P)` with `Real.exp ∘ W` integrable,
`t s : ℝ`, and `δ > 0`, `P(|Z - t| ≤ δ ∧ s ≤ W)` is bounded by `8 δ exp(-s)` times the integral
over `[-δ⁻¹, δ⁻¹]` of `‖∫ exp(2π i θ Z + W) dP‖`. -/
theorem measureReal_abs_sub_le_and_ge_tilted_esseen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : Ω → ℝ} (hZ : Measurable Z)
    (hW : Measurable W) (t s : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ Real.exp (W ω)) P) :
    P.real {ω | |Z ω - t| ≤ δ ∧ s ≤ W ω} ≤
      8 * δ * Real.exp (-s) * ∫ θ in Set.Icc (-δ⁻¹) δ⁻¹,
        ‖∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I + (W ω : ℂ)) ∂P‖ := by
  set T : ℝ := Real.pi / δ
  have hT : 0 < T := div_pos Real.pi_pos hδ
  let E : Set Ω := {ω | |Z ω - t| ≤ δ ∧ s ≤ W ω}
  have hE : MeasurableSet E :=
    (measurableSet_le (continuous_abs.measurable.comp (hZ.sub_const t)) measurable_const).inter
      (measurableSet_le measurable_const hW)
  have hfk_meas : Measurable fun ω ↦ fejerSincKernel T (Z ω - t) :=
    (continuous_fejerSincKernel T).measurable.comp (hZ.sub_const t)
  have hint_fk : Integrable (fun ω ↦ Real.exp (W ω) * fejerSincKernel T (Z ω - t)) P :=
    (hint.const_mul (T / (2 * Real.pi))).mono' (hW.exp.mul hfk_meas).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (fejerSincKernel_nonneg hT.le _)),
          mul_comm]
        exact mul_le_mul_of_nonneg_right (fejerSincKernel_le_div_two_pi hT.le _)
          (Real.exp_nonneg _))
  have hpt : ∀ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      8 * δ * Real.exp (-s) * (Real.exp (W ω) * fejerSincKernel T (Z ω - t)) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hexp : 1 ≤ Real.exp (-s) * Real.exp (W ω) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [hω.2])
      have hker := one_le_eight_mul_fejerSincKernel_of_abs_le hδ hω.1
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (Real.exp (-s) * Real.exp (W ω)) * (8 * δ * fejerSincKernel T (Z ω - t)) :=
            mul_le_mul hexp hker zero_le_one (by positivity)
        _ = 8 * δ * Real.exp (-s) * (Real.exp (W ω) * fejerSincKernel T (Z ω - t)) := by ring
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (by positivity)
        (mul_nonneg (Real.exp_nonneg _) (fejerSincKernel_nonneg hT.le _))
  have hstep1 : P.real E ≤
      8 * δ * Real.exp (-s) * ∫ ω, Real.exp (W ω) * fejerSincKernel T (Z ω - t) ∂P := by
    rw [← integral_indicator_one hE, ← integral_const_mul]
    exact integral_mono ((integrable_const 1).indicator hE) (hint_fk.const_mul _) hpt
  let Φ : ℝ → ℂ := fun θ ↦
    ∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I + (W ω : ℂ)) ∂P
  let g : ℝ → ℝ := fun θ ↦ ‖Φ θ‖
  have hg_cont : Continuous g := continuous_norm.comp (continuous_tiltedCharFun hZ hW hint)
  let μT : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let kHat : ℝ → ℝ := fun u ↦ max 0 (min 1 (1 - u / T))
  have hkHat_cont : Continuous kHat := by fun_prop
  have hkHat_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 T) : kHat u = 1 - u / T := by
    have h0 : 0 ≤ 1 - u / T := sub_nonneg.mpr ((div_le_one hT).mpr hu.2)
    have h1 : 1 - u / T ≤ 1 := sub_le_self 1 (div_nonneg hu.1 hT.le)
    simp [kHat, min_eq_right h1, max_eq_right h0]
  have hkHat_abs (u : ℝ) : |kHat u| ≤ 1 := by
    have h0 : 0 ≤ kHat u := le_max_left _ _
    have h1 : kHat u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith, h1⟩
  let F : Ω → ℝ → ℝ := fun ω u ↦ Real.exp (W ω) * (kHat u * Real.cos (u * (Z ω - t)))
  have hF_int : Integrable (uncurry F) (P.prod μT) := by
    have hdom : Integrable (fun p : Ω × ℝ ↦ Real.exp (W p.1) * (1 : ℝ)) (P.prod μT) :=
      hint.mul_prod (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hF_meas : Measurable (uncurry F) := by
      change Measurable fun p : Ω × ℝ ↦
        Real.exp (W p.1) * (kHat p.2 * Real.cos (p.2 * (Z p.1 - t)))
      have : Measurable fun p : Ω × ℝ ↦ W p.1 := hW.comp measurable_fst
      have : Measurable fun p : Ω × ℝ ↦ Z p.1 := hZ.comp measurable_fst
      have : Measurable fun p : Ω × ℝ ↦ kHat p.2 := hkHat_cont.measurable.comp measurable_snd
      fun_prop
    refine hdom.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp [uncurry, F]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hkHat_abs p.2) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
        (mul_one 1))
      (Real.exp_nonneg _)
  have hkern_eq (ω : Ω) : Real.exp (W ω) * fejerSincKernel T (Z ω - t) =
      Real.pi⁻¹ * ∫ u, F ω u ∂μT := by
    rw [fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos T (Z ω - t),
      intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    have hcongr : ∫ u in Set.Icc 0 T, (1 - u / T) * Real.cos (u * (Z ω - t)) =
        ∫ u, kHat u * Real.cos (u * (Z ω - t)) ∂μT :=
      setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by rw [hkHat_Icc hu]
    rw [hcongr, ← mul_assoc, mul_comm (Real.exp (W ω)) Real.pi⁻¹, mul_assoc,
      ← integral_const_mul]
  have hfubini : (∫ ω, Real.exp (W ω) * fejerSincKernel T (Z ω - t) ∂P) =
      Real.pi⁻¹ * ∫ u, (∫ ω, F ω u ∂P) ∂μT := by
    simp_rw [hkern_eq, integral_const_mul]
    rw [integral_integral_swap hF_int]
  have hinner_le (u : ℝ) : ∫ ω, F ω u ∂P ≤ g (u / (2 * Real.pi)) := by
    dsimp only [F]
    simp_rw [← mul_assoc, mul_comm (Real.exp _) (kHat u), mul_assoc]
    rw [integral_const_mul]
    let z₁ : ℂ := Complex.exp ((-(u * t) : ℝ) * Complex.I)
    let z₂ : Ω → ℂ := fun ω ↦
      Complex.exp ((2 * Real.pi * (u / (2 * Real.pi)) * Z ω : ℝ) * Complex.I + (W ω : ℂ))
    have hz₂_int : Integrable z₂ P := by
      refine hint.mono' (by dsimp [z₂]; fun_prop) (ae_of_all P fun ω ↦ ?_)
      dsimp [z₂]
      rw [Complex.norm_exp, Complex.add_re, Complex.mul_I_re, Complex.ofReal_im,
        Complex.ofReal_re, neg_zero, zero_add]
    have hre_eq (ω : Ω) : Real.exp (W ω) * Real.cos (u * (Z ω - t)) = (z₁ * z₂ ω).re := by
      dsimp [z₁, z₂]
      rw [← Complex.exp_add]
      have hexp_arg : (-(u * t) : ℝ) * Complex.I +
            ((2 * Real.pi * (u / (2 * Real.pi)) * Z ω : ℝ) * Complex.I + (W ω : ℂ)) =
          (W ω : ℂ) + ((u * (Z ω - t) : ℝ) * Complex.I) := by
        have h2pi : 2 * Real.pi * (u / (2 * Real.pi)) = u :=
          mul_div_cancel₀ u Real.two_pi_pos.ne'
        rw [h2pi]; push_cast; ring
      rw [hexp_arg, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re,
        Complex.exp_ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    simp_rw [hre_eq]
    have hlin : ∫ ω, (z₁ * z₂ ω).re ∂P = (z₁ * Φ (u / (2 * Real.pi))).re := by
      change ∫ ω, Complex.reCLM (z₁ * z₂ ω) ∂P = _
      rw [Complex.reCLM.integral_comp_comm (hz₂_int.const_mul z₁)]
      change (∫ ω, z₁ * z₂ ω ∂P).re = _
      rw [integral_const_mul]
    rw [hlin]
    have hnorm1 : ‖z₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h1 : (z₁ * Φ (u / (2 * Real.pi))).re ≤ g (u / (2 * Real.pi)) :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hnorm1, one_mul])
    by_cases hpos : 0 ≤ (z₁ * Φ (u / (2 * Real.pi))).re
    · exact (mul_le_of_le_one_left hpos (max_le zero_le_one (min_le_left _ _))).trans h1
    · push Not at hpos
      exact (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) hpos.le).trans (norm_nonneg _)
  have hint_F_outer : Integrable (fun u ↦ ∫ ω, F ω u ∂P) μT := hF_int.integral_prod_right
  have hint_g_u : Integrable (fun u ↦ g (u / (2 * Real.pi))) μT :=
    (hg_cont.comp (continuous_id.div_const _)).integrableOn_Icc
  have hstep2 : Real.pi⁻¹ * ∫ u, (∫ ω, F ω u ∂P) ∂μT ≤
      Real.pi⁻¹ * ∫ u, g (u / (2 * Real.pi)) ∂μT :=
    mul_le_mul_of_nonneg_left (integral_mono hint_F_outer hint_g_u hinner_le)
      (inv_nonneg.mpr Real.pi_pos.le)
  have hchg : Real.pi⁻¹ * ∫ u, g (u / (2 * Real.pi)) ∂μT =
      2 * ∫ θ in (0 : ℝ)..(2 * δ)⁻¹, g θ := by
    change Real.pi⁻¹ * ∫ u in Set.Icc 0 T, g (u / (2 * Real.pi)) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T)
      (c := (2 * Real.pi)⁻¹) g (inv_ne_zero Real.two_pi_pos.ne')
    simp only [inv_inv, mul_zero, smul_eq_mul] at hmul
    have hT_eq : (2 * Real.pi)⁻¹ * T = (2 * δ)⁻¹ := by
      dsimp [T]; field_simp [Real.pi_pos.ne', hδ.ne']
    have hfun_eq : (fun x : ℝ ↦ g (x / (2 * Real.pi))) =
        fun x ↦ g ((2 * Real.pi)⁻¹ * x) := by ext x; ring_nf
    rw [hfun_eq, hmul, hT_eq, ← mul_assoc]
    congr 1
    field_simp [Real.pi_pos.ne']
  have hsymm : 2 * ∫ θ in (0 : ℝ)..(2 * δ)⁻¹, g θ ≤
      ∫ θ in Set.Icc (-δ⁻¹) δ⁻¹, g θ := by
    have hmono : ∫ θ in (0 : ℝ)..(2 * δ)⁻¹, g θ ≤ ∫ θ in (0 : ℝ)..δ⁻¹, g θ :=
      intervalIntegral.integral_mono_interval le_rfl (by positivity)
        (by rw [mul_inv]; linarith [inv_pos.mpr hδ])
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hg_cont.intervalIntegrable _ _)
    have heven : ∫ θ in (-δ⁻¹)..(0 : ℝ), g θ = ∫ θ in (0 : ℝ)..δ⁻¹, g θ := by
      have hneg := intervalIntegral.integral_comp_neg (a := -δ⁻¹) (b := 0) g
      simp only [neg_zero, neg_neg] at hneg
      have hge : ∀ θ : ℝ, g (-θ) = g θ := fun θ ↦ norm_tiltedCharFun_neg P Z W θ
      simp_rw [hge] at hneg; exact hneg
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-δ⁻¹) 0)
      (hg_cont.intervalIntegrable (μ := volume) 0 δ⁻¹)
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hδ]), ← hadj, heven]
    linarith
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hfubini]
  exact hstep2.trans (hchg.le.trans hsymm)

/-- **Esseen's small-ball concentration inequality.** For any measurable real random variable `Z`
on a probability space `(Ω, P)`, shift `x : ℝ`, and radius `δ > 0`, `P(|Z - x| ≤ δ)` is bounded by
`8 δ` times the integral over `[-δ⁻¹, δ⁻¹]` of `‖∫ exp(2π i θ Z) dP‖`. -/
theorem measureReal_abs_sub_le_of_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | |Z ω - x| ≤ δ} ≤
      8 * δ * ∫ θ in Set.Icc (-δ⁻¹) δ⁻¹,
        ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z ω : ℂ)) ∂P‖ := by
  have h := measureReal_abs_sub_le_and_ge_tilted_esseen (P := P) hZ
    (measurable_const (a := (0 : ℝ))) x 0 hδ (by simp)
  simp only [le_refl, and_true, neg_zero, Real.exp_zero, mul_one, Complex.ofReal_zero,
    add_zero] at h
  refine h.trans_eq (congrArg (8 * δ * ·) (setIntegral_congr_fun measurableSet_Icc fun θ _ ↦
    congrArg norm (integral_congr_ae (ae_of_all P fun ω ↦ by
      dsimp only; congr 1; push_cast; ring))))

/-- **Esseen bound for the Lévy concentration function.** For any measurable real random variable
`Z` on a probability space `(Ω, P)` and radius `δ > 0`, `levyConc Z P δ` is bounded by `8 δ` times
the integral over `[-δ⁻¹, δ⁻¹]` of `‖∫ exp(2π i θ Z) dP‖`. -/
theorem levyConc_le_integral_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {δ : ℝ} (hδ : 0 < δ) :
    levyConc Z P δ ≤
      8 * δ * ∫ θ in Set.Icc (-δ⁻¹) δ⁻¹,
        ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z ω : ℂ)) ∂P‖ :=
  levyConc_le_of_forall fun x ↦ measureReal_abs_sub_le_of_charFun hZ x hδ

/-- **Exponentially tilted Esseen inequality on `EuclideanSpace ℝ (Fin n)`.** For a measurable
random vector `X : Ω → EuclideanSpace ℝ (Fin n)` on a probability space `(Ω, P)`, measurable
`f : EuclideanSpace ℝ (Fin n) → ℝ`, tilt direction `u : EuclideanSpace ℝ (Fin n)` with
`exp(⟨X, u⟩)` integrable, `t s : ℝ`, and `δ > 0`, `P(|f(X) - t| ≤ δ ∧ s ≤ ⟨X, u⟩)` is at most
`8 δ exp(-s)` times the integral over `[-δ⁻¹, δ⁻¹]` of `‖∫ exp(2π i θ f(X) + ⟨X, u⟩) dP‖`. -/
theorem measureReal_abs_sub_le_and_inner_ge_tilted_esseen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (u : EuclideanSpace ℝ (Fin n))
    (t s : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ Real.exp (inner ℝ (X ω) u)) P) :
    P.real {ω | |f (X ω) - t| ≤ δ ∧ s ≤ inner ℝ (X ω) u} ≤
      8 * δ * Real.exp (-s) * ∫ θ in Set.Icc (-δ⁻¹) δ⁻¹,
        ‖∫ ω, Complex.exp ((2 * Real.pi * θ * f (X ω) : ℝ) * Complex.I +
          (inner ℝ (X ω) u : ℂ)) ∂P‖ :=
  measureReal_abs_sub_le_and_ge_tilted_esseen (hf.comp hX)
    ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp hX) t s hδ
    hint

/-- Sub-Gaussian MGF bound for Euclidean inner products `⟨X, u⟩` when `X ∼ Col_n(μ)` and
`μ ∈ Γ_B`. -/
theorem HasColEntryLaw.hasSubgaussianMGF_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasSubgaussianMGF (fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) u)
      ⟨32 * B ^ 2 * ‖u‖ ^ 2, by positivity⟩ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : u = 0 := Subsingleton.elim u 0
    refine ⟨fun _ ↦ by simp, fun t ↦ ?_⟩
    simp only [mgf, inner_zero_right, mul_zero, Real.exp_zero, integral_const, probReal_univ,
      one_smul]
    exact Real.one_le_exp (div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg t)) zero_le_two)
  · have i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have : IsProbabilityMeasure μ := (hX.hasLaw i₀).isProbabilityMeasure_iff.mp inferInstance
    set K : ℝ≥0 := ⟨32 * B ^ 2, by positivity⟩
    have hcoord : ∀ j : Fin n, HasSubgaussianMGF (fun ω ↦ X ω j) K P := fun j ↦
      (HasSubgaussianMGF.id_map_iff (hX.measurable_apply j).aemeasurable).mp
        ((hX.hasLaw j).map_eq ▸ hμ.hasSubgaussianMGF)
    have hfun : (fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) u) =
        fun ω ↦ ∑ j : Fin n, u j * X ω j := by ext ω; simp [PiLp.inner_apply]
    have hc_eq : (∑ j : Fin n, NNReal.mk (u j ^ 2) (sq_nonneg _) * K) =
        ⟨32 * B ^ 2 * ‖u‖ ^ 2, by positivity⟩ := by
      ext
      simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, ← Finset.sum_mul,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      change (∑ x : Fin n, u x ^ 2) * (32 * B ^ 2) = 32 * B ^ 2 * ∑ x : Fin n, u x ^ 2; ring
    rw [hfun, ← hc_eq]
    exact HasSubgaussianMGF.sum_of_iIndepFun
      (hX.iIndepFun.comp (fun j x ↦ u j * x) fun _ ↦ by fun_prop)
      (fun j _ ↦ (hcoord j).const_mul (u j))

/-- Exponential integrability of `⟨X, u⟩` for `X ∼ Col_n(μ)` with `μ ∈ Γ_B`. -/
theorem HasColEntryLaw.integrable_exp_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (u : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ Real.exp (inner ℝ (WithLp.toLp 2 (X ω)) u)) P := by
  simpa using
    (ProbabilityTheory.HasColEntryLaw.hasSubgaussianMGF_inner hX hμ u).integrable_exp_mul 1

/-- Exponential moment bound `∫ exp(⟨X, u⟩) dP ≤ exp(16 B² ‖u‖²)` for `X ∼ Col_n(μ)` with
`μ ∈ Γ_B`. -/
theorem HasColEntryLaw.integral_exp_inner_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, Real.exp (inner ℝ (WithLp.toLp 2 (X ω)) u) ∂P ≤ Real.exp (16 * B ^ 2 * ‖u‖ ^ 2) := by
  have h1 := (ProbabilityTheory.HasColEntryLaw.hasSubgaussianMGF_inner hX hμ u).mgf_le 1
  rw [mgf] at h1
  change ∫ ω, Real.exp (1 * inner ℝ (WithLp.toLp 2 (X ω)) u) ∂P ≤
    Real.exp ((32 * B ^ 2 * ‖u‖ ^ 2) * 1 ^ 2 / 2) at h1
  simpa only [one_mul] using h1.trans_eq (by congr 1; ring)

end EsseenSmoothing

/-! ### 2. Symmetrized and tilted characteristic-function decay -/

section TiltedCharFun

private lemma abs_cos_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.cos (x + k * Real.pi)| = |Real.cos x| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, abs_neg, ih]
  | pred m ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, Real.cos_sub_pi, abs_neg,
      ih]

/-- Elementary torus-distance cosine decay: `|cos(π y)| ≤ 1 - 2 torusDist(y)²` for all `y : ℝ`. -/
theorem abs_cos_pi_le_one_sub_two_torusDist_sq (y : ℝ) :
    |Real.cos (Real.pi * y)| ≤ 1 - 2 * torusDist y ^ 2 := by
  let k : ℤ := round y
  set z : ℝ := y - k
  have hz_abs : |z| = torusDist y := (torusDist_def y).symm
  have hz_le : |z| ≤ 1 / 2 := hz_abs.trans_le (torusDist_le_half y)
  have hper : |Real.cos (Real.pi * y)| = |Real.cos (Real.pi * z)| := by
    rw [show Real.pi * y = Real.pi * z + k * Real.pi by dsimp [z]; ring, abs_cos_add_int_mul_pi]
  have hpz_Icc : Real.pi * z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨h1, h2⟩ := abs_le.mp hz_le
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_nn : 0 ≤ Real.cos (Real.pi * z) := Real.cos_nonneg_of_mem_Icc hpz_Icc
  have hcos_eq : Real.cos (Real.pi * z) = 1 - 2 * Real.sin (Real.pi * z / 2) ^ 2 := by
    rw [show Real.cos (Real.pi * z) = Real.cos (2 * (Real.pi * z / 2)) by congr 1; ring,
      Real.cos_two_mul, Real.cos_sq']; ring
  have hsin_ge : |z| ≤ |Real.sin (Real.pi * z / 2)| := by
    have hjord := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |z| / 2)
      (by nlinarith [Real.pi_pos] : Real.pi * |z| / 2 ≤ Real.pi / 2)
    rw [show 2 / Real.pi * (Real.pi * |z| / 2) = |z| by field_simp [Real.pi_pos.ne']] at hjord
    have hsin_abs : Real.sin (Real.pi * |z| / 2) = |Real.sin (Real.pi * z / 2)| := by
      rw [← abs_of_nonneg ((abs_nonneg z).trans hjord)]
      rcases le_total 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0]
      · rw [abs_of_nonpos hz0, show Real.pi * -z / 2 = -(Real.pi * z / 2) by ring,
          Real.sin_neg, abs_neg]
    rwa [hsin_abs] at hjord
  have hsq : torusDist y ^ 2 ≤ Real.sin (Real.pi * z / 2) ^ 2 := by
    rw [← hz_abs, ← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_ge 2
  rw [hper, abs_of_nonneg hcos_nn, hcos_eq]; linarith

/-- Symmetrized cosine-product decay for an independent pair `ζ, ζ' ∈ Γ_B` under a pointwise
torus-norm lower bound on `[2, 32 B²]`. -/
theorem IsSubgaussianUnitVar.prod_integral_abs_cos_two_pi_le_exp_of_forall_torusNorm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ ζ' : Ω → ℝ} {B M : ℝ} (hζ : IsSubgaussianUnitVar ζ P B)
    (hζ' : IsSubgaussianUnitVar ζ' P B) (hind : IndepFun ζ ζ' P)
    {n : ℕ} (a : Fin n → ℝ)
    (hM : ∀ r ∈ Set.Icc (2 : ℝ) (32 * B ^ 2), M ≤ torusNorm (r • a) ^ 2) :
    ∏ j : Fin n, ∫ ω, |Real.cos (2 * Real.pi * (ζ ω - ζ' ω) * a j)| ∂P ≤
      Real.exp (-(M / (64 * B ^ 4))) := by
  have hB_pos : 0 < B := hζ.pos_bound
  rcases le_or_gt M 0 with hM0 | hM_pos
  · have hprod_le : ∏ j : Fin n, ∫ ω, |Real.cos (2 * Real.pi * (ζ ω - ζ' ω) * a j)| ∂P ≤ 1 := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        fun j _ ↦ ?_).trans_eq Finset.prod_const_one
      have hξ : AEStronglyMeasurable (fun ω ↦ ζ ω - ζ' ω) P :=
        hζ.integrable.aestronglyMeasurable.sub hζ'.integrable.aestronglyMeasurable
      have hint : Integrable (fun ω ↦ |Real.cos (2 * Real.pi * (ζ ω - ζ' ω) * a j)|) P :=
        (integrable_const 1).mono'
          (((Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul
            continuous_const)).abs).comp_aestronglyMeasurable hξ)
          (ae_of_all P fun _ ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact Real.abs_cos_le_one _)
      exact (integral_mono hint (integrable_const 1) fun _ ↦ Real.abs_cos_le_one _).trans_eq
        (by simp)
    exact hprod_le.trans (Real.one_le_exp (neg_nonneg.mpr
      (div_nonpos_of_nonpos_of_nonneg hM0 (by positivity))))
  · have hξ_aem : AEMeasurable (fun ω ↦ ζ ω - ζ' ω) P :=
      hζ.integrable.aestronglyMeasurable.aemeasurable.sub
        hζ'.integrable.aestronglyMeasurable.aemeasurable
    let ξ₀ : Ω → ℝ := hξ_aem.mk (fun ω ↦ ζ ω - ζ' ω)
    have hξ₀_meas : Measurable ξ₀ := hξ_aem.measurable_mk
    have hξ_ae : (fun ω ↦ ζ ω - ζ' ω) =ᵐ[P] ξ₀ := hξ_aem.ae_eq_mk
    have hint_td (j : Fin n) : Integrable (fun ω ↦ torusDist (2 * ξ₀ ω * a j) ^ 2) P := by
      have hm : Measurable fun ω ↦ torusDist (2 * ξ₀ ω * a j) ^ 2 :=
        (continuous_torusDist.measurable.comp
          ((measurable_const.mul hξ₀_meas).mul measurable_const)).pow_const 2
      refine (integrable_const 1).mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [torusDist_le_half (2 * ξ₀ ω * a j), torusDist_nonneg (2 * ξ₀ ω * a j)]
    have hterm (j : Fin n) :
        ∫ ω, |Real.cos (2 * Real.pi * (ζ ω - ζ' ω) * a j)| ∂P ≤
          Real.exp (-2 * ∫ ω, torusDist (2 * ξ₀ ω * a j) ^ 2 ∂P) := by
      have hae_cos : (fun ω ↦ |Real.cos (2 * Real.pi * (ζ ω - ζ' ω) * a j)|) =ᵐ[P]
          fun ω ↦ |Real.cos (Real.pi * (2 * ξ₀ ω * a j))| :=
        hξ_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; congr 2; ring
      rw [integral_congr_ae hae_cos]
      have hint_cos : Integrable (fun ω ↦ |Real.cos (Real.pi * (2 * ξ₀ ω * a j))|) P :=
        (integrable_const 1).mono' (by fun_prop) (ae_of_all P fun _ ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact Real.abs_cos_le_one _)
      have hle1 : ∫ ω, |Real.cos (Real.pi * (2 * ξ₀ ω * a j))| ∂P ≤
          ∫ ω, (1 - 2 * torusDist (2 * ξ₀ ω * a j) ^ 2) ∂P :=
        integral_mono hint_cos ((integrable_const 1).sub ((hint_td j).const_mul 2)) fun ω ↦
          abs_cos_pi_le_one_sub_two_torusDist_sq (2 * ξ₀ ω * a j)
      rw [integral_sub (integrable_const 1) ((hint_td j).const_mul 2), integral_const,
        probReal_univ, one_smul, integral_const_mul] at hle1
      exact hle1.trans (by
        linarith [Real.add_one_le_exp (-2 * ∫ ω, torusDist (2 * ξ₀ ω * a j) ^ 2 ∂P)])
    have hprod : ∏ j : Fin n, ∫ ω, |Real.cos (2 * Real.pi * (ζ ω - ζ' ω) * a j)| ∂P ≤
        Real.exp (-2 * ∫ ω, torusNorm ((2 * ξ₀ ω) • a) ^ 2 ∂P) := by
      calc ∏ j : Fin n, ∫ ω, |Real.cos (2 * Real.pi * (ζ ω - ζ' ω) * a j)| ∂P
          ≤ ∏ j : Fin n, Real.exp (-2 * ∫ ω, torusDist (2 * ξ₀ ω * a j) ^ 2 ∂P) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
              fun j _ ↦ hterm j
        _ = Real.exp (-2 * ∑ j : Fin n, ∫ ω, torusDist (2 * ξ₀ ω * a j) ^ 2 ∂P) := by
            rw [← Real.exp_sum, Finset.mul_sum]
        _ = Real.exp (-2 * ∫ ω, torusNorm ((2 * ξ₀ ω) • a) ^ 2 ∂P) := by
            rw [← integral_finsetSum _ fun j _ ↦ hint_td j]; congr 2
            exact integral_congr_ae (ae_of_all P fun ω ↦ by simp [torusNorm_sq])
    let W₀ : Set Ω := {ω | 1 ≤ |ξ₀ ω| ∧ |ξ₀ ω| ≤ 16 * B ^ 2}
    have hW₀_meas : MeasurableSet W₀ :=
      (measurableSet_le measurable_const (continuous_abs.measurable.comp hξ₀_meas)).inter
        (measurableSet_le (continuous_abs.measurable.comp hξ₀_meas) measurable_const)
    have hW_eq : ({ω | 1 ≤ |ζ ω - ζ' ω| ∧ |ζ ω - ζ' ω| ≤ 16 * B ^ 2} : Set Ω) =ᶠ[ae P] W₀ :=
      hξ_ae.mono fun ω hω ↦ by simp [W₀, hω]
    have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
      have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hζ.one_div_sqrt_two_le
      nlinarith [Real.sq_sqrt two_pos.le]
    have hB4_ge : (1 / 4 : ℝ) ≤ B ^ 4 := by nlinarith
    have hconst_le : 1 / (128 * B ^ 4) ≤
        4 * (1 - (1 / 2 : ℝ)) ^ 2 / (32 * B ^ 4 + 6) - 2 / (16 * B ^ 2) ^ 2 := by
      have h1 : 1 / (64 * B ^ 4) ≤ 1 / (32 * B ^ 4 + 6) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 1 / (128 * B ^ 4) = 1 / (64 * B ^ 4) - 2 / (16 * B ^ 2) ^ 2 := by
        field_simp [hB_pos.ne']; ring
      have h3 : 4 * (1 - (1 / 2 : ℝ)) ^ 2 / (32 * B ^ 4 + 6) = 1 / (32 * B ^ 4 + 6) := by ring
      linarith
    have hp_ge : 1 / (128 * B ^ 4) ≤ P.real W₀ :=
      (hconst_le.trans (hζ.measureReal_symm_mem_Icc_ge hζ' hind (a := 1) (b := 16 * B ^ 2)
        (θ := 1 / 2) zero_le_one (by norm_num) (by norm_num) (by norm_num)
        (by positivity))).trans_eq
        (by rw [measureReal_def, measureReal_def, measure_congr hW_eq])
    have hint_tn : Integrable (fun ω ↦ torusNorm ((2 * ξ₀ ω) • a) ^ 2) P :=
      (by fun_prop : Integrable (fun ω ↦ ∑ j : Fin n, torusDist (2 * ξ₀ ω * a j) ^ 2) P).congr
        (ae_of_all P fun ω ↦ by simp [torusNorm_sq])
    have hpt_W : ∀ ω, W₀.indicator (fun _ ↦ M) ω ≤ torusNorm ((2 * ξ₀ ω) • a) ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ W₀
      · rw [Set.indicator_of_mem hω]
        have htn_eq : torusNorm ((2 * ξ₀ ω) • a) = torusNorm ((2 * |ξ₀ ω|) • a) := by
          rcases le_total 0 (ξ₀ ω) with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_nonpos h0, mul_neg, neg_smul, torusNorm_neg]
        rw [htn_eq]; exact hM (2 * |ξ₀ ω|) ⟨by linarith [hω.1], by linarith [hω.2]⟩
      · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
    have hint_ge : M / (128 * B ^ 4) ≤ ∫ ω, torusNorm ((2 * ξ₀ ω) • a) ^ 2 ∂P := by
      have h1 := integral_mono ((integrable_const M).indicator hW₀_meas) hint_tn hpt_W
      rw [integral_indicator hW₀_meas, setIntegral_const, smul_eq_mul] at h1
      calc M / (128 * B ^ 4) = 1 / (128 * B ^ 4) * M := by ring
        _ ≤ P.real W₀ * M := mul_le_mul_of_nonneg_right hp_ge hM_pos.le
        _ ≤ ∫ ω, torusNorm ((2 * ξ₀ ω) • a) ^ 2 ∂P := h1
    refine hprod.trans (Real.exp_le_exp.mpr ?_)
    have hscale : 2 * (M / (128 * B ^ 4)) = M / (64 * B ^ 4) := by field_simp [hB_pos.ne']; ring
    linarith

/-- Symmetrized cosine-product decay for independent copies `X, X' ∼ Col_n(μ)` (`μ ∈ Γ_B`) under a
pointwise torus-norm lower bound on `[2, 32 B²]`. -/
theorem prod_integral_abs_cos_two_pi_le_exp_of_forall_torusNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {n : ℕ} {X X' : Ω → Fin n → ℝ} {B M : ℝ}
    (hX : HasColEntryLaw X μ P) (hX' : HasColEntryLaw X' μ P) (hind : IndepFun X X' P)
    (hμ : IsSubgaussianUnitVar id μ B) (a : Fin n → ℝ)
    (hM : ∀ r ∈ Set.Icc (2 : ℝ) (32 * B ^ 2), M ≤ torusNorm (r • a) ^ 2) :
    ∏ j : Fin n, ∫ ω, |Real.cos (2 * Real.pi * (X ω j - X' ω j) * a j)| ∂P ≤
      Real.exp (-(M / (64 * B ^ 4))) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases eq_or_ne n 0 with rfl | hn
  · have hB_pos : 0 < B := hμ.pos_bound
    have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
      have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
      nlinarith [Real.sq_sqrt two_pos.le]
    have hM0 : M ≤ 0 := (hM 2 ⟨le_rfl, by linarith⟩).trans_eq (by simp)
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Real.one_le_exp (neg_nonneg.mpr
      (div_nonpos_of_nonpos_of_nonneg hM0 (by positivity)))
  · have i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have : IsProbabilityMeasure μ := (hX.hasLaw i₀).isProbabilityMeasure_iff.mp inferInstance
    let Q : Measure (ℝ × ℝ) := μ.prod μ
    have hfst : IsSubgaussianUnitVar Prod.fst Q B :=
      (HasLaw.isSubgaussianUnitVar_iff
        (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).hasLaw).mpr hμ
    have hsnd : IsSubgaussianUnitVar Prod.snd Q B :=
      (HasLaw.isSubgaussianUnitVar_iff
        (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ)).hasLaw).mpr hμ
    have hind_prod : IndepFun Prod.fst Prod.snd Q :=
      indepFun_prod₀ aemeasurable_id aemeasurable_id
    have hcongr : ∏ j : Fin n, ∫ ω, |Real.cos (2 * Real.pi * (X ω j - X' ω j) * a j)| ∂P =
        ∏ j : Fin n, ∫ p : ℝ × ℝ, |Real.cos (2 * Real.pi * (p.1 - p.2) * a j)| ∂Q := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hind_j : IndepFun (fun ω ↦ X ω j) (fun ω ↦ X' ω j) P :=
        hind.comp (measurable_pi_apply j) (measurable_pi_apply j)
      have hmap : P.map (fun ω ↦ (X ω j, X' ω j)) = Q := by
        rw [hind_j.map_prod_eq_prod_map_map (hX.measurable_apply j).aemeasurable
          (hX'.measurable_apply j).aemeasurable, (hX.hasLaw j).map_eq, (hX'.hasLaw j).map_eq]
      have hcont : Continuous fun p : ℝ × ℝ ↦ |Real.cos (2 * Real.pi * (p.1 - p.2) * a j)| := by
        fun_prop
      rw [← hmap,
        integral_map ((hX.measurable_apply j).prodMk (hX'.measurable_apply j)).aemeasurable
          (hmap ▸ hcont.aestronglyMeasurable)]
    rw [hcongr]
    exact IsSubgaussianUnitVar.prod_integral_abs_cos_two_pi_le_exp_of_forall_torusNorm
      hfst hsnd hind_prod a hM

/-- Infimum form of the symmetrized cosine-product bound over `Set.Icc 1 (32 * B ^ 2)` for
independent copies `X, X' ∼ Col_n(μ)` with `μ ∈ Γ_B`. -/
theorem prod_integral_abs_cos_two_pi_le_exp_neg_inf_torusNorm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {n : ℕ} {X X' : Ω → Fin n → ℝ} {B : ℝ}
    (hX : HasColEntryLaw X μ P) (hX' : HasColEntryLaw X' μ P) (hind : IndepFun X X' P)
    (hμ : IsSubgaussianUnitVar id μ B) (a : Fin n → ℝ) :
    ∏ j : Fin n, ∫ ω, |Real.cos (2 * Real.pi * (X ω j - X' ω j) * a j)| ∂P ≤
      Real.exp (-(1 / (64 * B ^ 4)) *
        sInf ((fun r : ℝ ↦ torusNorm (r • a) ^ 2) '' Set.Icc 1 (32 * B ^ 2))) := by
  set S := (fun r : ℝ ↦ torusNorm (r • a) ^ 2) '' Set.Icc 1 (32 * B ^ 2)
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨r, _, rfl⟩; exact sq_nonneg _⟩
  refine (prod_integral_abs_cos_two_pi_le_exp_of_forall_torusNorm hX hX' hind hμ a
    fun r hr ↦ csInf_le hbdd ⟨r, ⟨by linarith [hr.1], hr.2⟩, rfl⟩).trans_eq ?_
  congr 1
  ring

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) ν) (hg2 : Integrable (fun x ↦ g x ^ 2) ν)
    (hfg : Integrable (fun x ↦ |f x * g x|) ν) :
    (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * (∫ x, g x ^ 2 ∂ν) := by
  set A : ℝ := ∫ x, f x ^ 2 ∂ν; set D : ℝ := ∫ x, g x ^ 2 ∂ν
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ sq_nonneg _
  have habs_le : |∫ x, f x * g x ∂ν| ≤ ∫ x, |f x * g x| ∂ν := abs_integral_le_integral_abs
  have hamgm : ∀ s : ℝ, 0 < s → 2 * ∫ x, |f x * g x| ∂ν ≤ s * A + s⁻¹ * D := fun s hs ↦ by
    have hpt : ∀ x, 2 * |f x * g x| ≤ s * f x ^ 2 + s⁻¹ * g x ^ 2 := fun x ↦ by
      have hsq : 0 ≤ (Real.sqrt s * |f x| - (Real.sqrt s)⁻¹ * |g x|) ^ 2 := sq_nonneg _
      have h1 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
      have h2 : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, h1]
      have h3 : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne'
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs, h1, h2,
        show 2 * (Real.sqrt s * |f x|) * ((Real.sqrt s)⁻¹ * |g x|) =
          2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * (|f x| * |g x|) by ring,
        h3, mul_one, ← abs_mul] at hsq
      linarith
    have hs_f2 : Integrable (fun x ↦ s * f x ^ 2) ν := hf2.const_mul s
    have hs_g2 : Integrable (fun x ↦ s⁻¹ * g x ^ 2) ν := hg2.const_mul s⁻¹
    have hint := integral_mono (hfg.const_mul 2) (hs_f2.add hs_g2) hpt
    rwa [integral_const_mul, integral_add' hs_f2 hs_g2,
      integral_const_mul, integral_const_mul] at hint
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hI0 : ∫ x, |f x * g x| ∂ν = 0 := le_antisymm (by
      by_contra hpos; push Not at hpos
      have hbig := hamgm ((D + 1) / (∫ x, |f x * g x| ∂ν)) (by positivity)
      rw [← hA0, mul_zero, zero_add, show ((D + 1) / ∫ x, |f x * g x| ∂ν)⁻¹ * D =
          (∫ x, |f x * g x| ∂ν) * (D / (D + 1)) by field_simp [(by positivity : 0 < D + 1).ne']]
        at hbig
      nlinarith [(div_lt_one (by positivity : 0 < D + 1)).mpr (by linarith : D < D + 1)])
      (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [abs_nonpos_iff.mp (habs_le.trans_eq hI0), ← hA0]; simp
  · rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · have hI0 : ∫ x, |f x * g x| ∂ν = 0 := le_antisymm (by
        by_contra hpos; push Not at hpos
        have hsmall := hamgm ((∫ x, |f x * g x| ∂ν) / A) (by positivity)
        rw [← hD0, mul_zero, add_zero, div_mul_cancel₀ _ hA_pos.ne'] at hsmall; linarith)
        (integral_nonneg fun _ ↦ abs_nonneg _)
      rw [abs_nonpos_iff.mp (habs_le.trans_eq hI0), ← hD0]; simp
    · let s : ℝ := Real.sqrt (D / A)
      have hbound := (mul_le_mul_of_nonneg_left habs_le zero_le_two).trans
        (hamgm s (Real.sqrt_pos.mpr (div_pos hD_pos hA_pos)))
      have h_eq : s * A + s⁻¹ * D = 2 * Real.sqrt (A * D) := by
        dsimp [s]; rw [Real.sqrt_div hD_pos.le, Real.sqrt_mul hA_pos.le]
        field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hD_pos).ne']
        nlinarith [Real.mul_self_sqrt hA_pos.le, Real.mul_self_sqrt hD_pos.le]
      rw [h_eq] at hbound
      have hsq := pow_le_pow_left₀ (abs_nonneg _)
        (by linarith : |∫ x, f x * g x ∂ν| ≤ Real.sqrt (A * D)) 2
      rwa [sq_abs, Real.sq_sqrt (mul_nonneg hA_pos.le hD_pos.le)] at hsq

/-- **Exponentially tilted characteristic-function decay (pointwise window form).** For
`X ∼ Col_n(μ)` with `μ ∈ Γ_B`, any `u v : EuclideanSpace ℝ (Fin n)`, and any lower bound `M` on
`torusNorm (r • v)²` across `r ∈ [1, 256 B⁴]`,
`‖∫ exp(2π i ⟨X, v⟩ + ⟨X, u⟩) dP‖ ≤ exp(-M / (256 B⁴) + 32 B² ‖u‖²)`. -/
theorem norm_integral_cexp_tilted_inner_le_of_forall_torusNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {n : ℕ} {X : Ω → Fin n → ℝ} {B M : ℝ}
    (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (u v : EuclideanSpace ℝ (Fin n))
    (hM : ∀ r ∈ Set.Icc (1 : ℝ) (256 * B ^ 4), M ≤ torusNorm (r • v) ^ 2) :
    ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (WithLp.toLp 2 (X ω)) v : ℂ) +
        (inner ℝ (WithLp.toLp 2 (X ω)) u : ℂ)) ∂P‖ ≤
      Real.exp (-(M / (256 * B ^ 4)) + 32 * B ^ 2 * ‖u‖ ^ 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  have hB4_ge : (1 / 4 : ℝ) ≤ B ^ 4 := by nlinarith
  rcases eq_or_ne n 0 with rfl | hn
  · have hu0 : u = 0 := Subsingleton.elim u 0
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hu0 hv0
    have hM0 : M ≤ 0 := (hM 1 ⟨le_rfl, by linarith⟩).trans_eq (by simp)
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero,
      integral_const, probReal_univ, one_smul, norm_one, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Real.one_le_exp (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hM0 (by positivity)))
  · have i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have : IsProbabilityMeasure μ := (hX.hasLaw i₀).isProbabilityMeasure_iff.mp inferInstance
    let ψ : Fin n → ℝ → ℂ := fun j x ↦
      Complex.exp (2 * Real.pi * Complex.I * (v j : ℂ) * (x : ℂ) + (u j : ℂ) * (x : ℂ))
    have hprod_eq : (∫ ω, Complex.exp
          (2 * Real.pi * Complex.I * (inner ℝ (WithLp.toLp 2 (X ω)) v : ℂ) +
            (inner ℝ (WithLp.toLp 2 (X ω)) u : ℂ)) ∂P) =
        ∏ j : Fin n, ∫ x : ℝ, ψ j x ∂μ := by
      have hexp_sum (ω : Ω) :
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (WithLp.toLp 2 (X ω)) v : ℂ) +
              (inner ℝ (WithLp.toLp 2 (X ω)) u : ℂ)) =
            ∏ j : Fin n, ψ j (X ω j) := by
        rw [← Complex.exp_sum]; congr 1
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp_sum]
      rw [hX.iIndepFun.integral_fun_prod_comp (fun j ↦ (hX.measurable_apply j).aemeasurable)
        (fun j ↦ (by dsimp [ψ]; fun_prop : Continuous (ψ j)).aestronglyMeasurable)]
      exact Finset.prod_congr rfl fun j _ ↦
        (hX.hasLaw j).integral_comp (by dsimp [ψ]; fun_prop : Continuous (ψ j)).aestronglyMeasurable
    let Q : Measure (ℝ × ℝ) := μ.prod μ
    have hcoord_bound (j : Fin n) :
        (‖∫ x : ℝ, ψ j x ∂μ‖ ^ 2) ^ 2 ≤
          Real.exp (128 * B ^ 2 * u j ^ 2) *
            ∫ p : ℝ × ℝ, |Real.cos (2 * Real.pi * (p.1 - p.2) * v j)| ∂Q := by
      have hψ_int : Integrable (ψ j) μ := by
        refine (hμ.hasSubgaussianMGF.integrable_exp_mul (u j)).mono'
          (by dsimp [ψ]; fun_prop) (ae_of_all μ fun x ↦ ?_)
        have hre : (2 * Real.pi * Complex.I * (v j : ℂ) * (x : ℂ) + (u j : ℂ) * (x : ℂ)).re =
            u j * x := by simp
        dsimp [ψ]; rw [Complex.norm_exp, hre]
      have hψ_conj_int : Integrable (fun y : ℝ ↦ starRingEnd ℂ (ψ j y)) μ :=
        hψ_int.norm.mono'
          (RCLike.continuous_conj.comp_aestronglyMeasurable hψ_int.aestronglyMeasurable)
          (ae_of_all μ fun _ ↦ by rw [RCLike.norm_conj])
      have hsq_norm : ‖∫ x : ℝ, ψ j x ∂μ‖ ^ 2 =
          ∫ p : ℝ × ℝ, Real.exp ((p.1 + p.2) * u j) *
            Real.cos (2 * Real.pi * (p.1 - p.2) * v j) ∂Q := by
        have h1 : ‖∫ x : ℝ, ψ j x ∂μ‖ ^ 2 =
            ((∫ x : ℝ, ψ j x ∂μ) * starRingEnd ℂ (∫ y : ℝ, ψ j y ∂μ)).re := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have h2 : starRingEnd ℂ (∫ y : ℝ, ψ j y ∂μ) = ∫ y : ℝ, starRingEnd ℂ (ψ j y) ∂μ :=
          integral_conj.symm
        rw [h1, h2, ← integral_prod_mul (μ := μ) (ν := μ) (ψ j) (fun y ↦ starRingEnd ℂ (ψ j y))]
        have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ψ j p.1 * starRingEnd ℂ (ψ j p.2)) Q :=
          hψ_int.mul_prod hψ_conj_int
        change (Complex.reCLM (∫ p : ℝ × ℝ, ψ j p.1 * starRingEnd ℂ (ψ j p.2) ∂Q)) = _
        rw [← Complex.reCLM.integral_comp_comm hprod_int]
        refine integral_congr_ae (ae_of_all Q fun p ↦ ?_)
        change (ψ j p.1 * starRingEnd ℂ (ψ j p.2)).re = _
        dsimp [ψ]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        have harg : 2 * Real.pi * Complex.I * (v j : ℂ) * (p.1 : ℂ) + (u j : ℂ) * (p.1 : ℂ) +
              starRingEnd ℂ
                (2 * Real.pi * Complex.I * (v j : ℂ) * (p.2 : ℂ) + (u j : ℂ) * (p.2 : ℂ)) =
            (((p.1 + p.2) * u j : ℝ) : ℂ) +
              ((2 * Real.pi * (p.1 - p.2) * v j : ℝ) * Complex.I) := by
          simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          push_cast
          ring
        rw [harg, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re,
          Complex.exp_ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      rw [hsq_norm]
      let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp ((p.1 + p.2) * u j)
      let g : ℝ × ℝ → ℝ := fun p ↦ Real.cos (2 * Real.pi * (p.1 - p.2) * v j)
      have hexp1 : Integrable (fun x : ℝ ↦ Real.exp (u j * x)) μ :=
        hμ.hasSubgaussianMGF.integrable_exp_mul (u j)
      have hexp2 : Integrable (fun x : ℝ ↦ Real.exp ((2 * u j) * x)) μ :=
        hμ.hasSubgaussianMGF.integrable_exp_mul (2 * u j)
      have hf_int : Integrable f Q :=
        (hexp1.mul_prod hexp1).congr (ae_of_all Q fun p ↦ by
          dsimp [f]; rw [← Real.exp_add]; congr 1; ring)
      have hf2_int : Integrable (fun p ↦ f p ^ 2) Q :=
        (hexp2.mul_prod hexp2).congr (ae_of_all Q fun p ↦ by
          dsimp [f]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)
      have hg2_int : Integrable (fun p ↦ g p ^ 2) Q :=
        (integrable_const 1).mono' (by dsimp [g]; fun_prop) (ae_of_all Q fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          simpa [sq_le_one_iff_abs_le_one] using Real.abs_cos_le_one _)
      have hfg_int : Integrable (fun p ↦ |f p * g p|) Q :=
        hf_int.mono' (by dsimp [f, g]; fun_prop) (ae_of_all Q fun p ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _))
      have hcs := sq_integral_mul_le hf2_int hg2_int hfg_int
      have hf2_le : ∫ p, f p ^ 2 ∂Q ≤ Real.exp (128 * B ^ 2 * u j ^ 2) := by
        have heq : ∫ p, f p ^ 2 ∂Q = (∫ x : ℝ, Real.exp ((2 * u j) * x) ∂μ) ^ 2 := by
          rw [sq, ← integral_prod_mul (μ := μ) (ν := μ)]
          exact integral_congr_ae (ae_of_all Q fun p ↦ by
            dsimp [f]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)
        have hmgf := hμ.hasSubgaussianMGF.mgf_le (2 * u j)
        rw [mgf] at hmgf
        change ∫ x : ℝ, Real.exp (2 * u j * x) ∂μ ≤
          Real.exp ((32 * B ^ 2) * (2 * u j) ^ 2 / 2) at hmgf
        rw [heq]
        exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ Real.exp_nonneg _) hmgf 2).trans_eq
          (by rw [sq, ← Real.exp_add]; congr 1; ring)
      have hg2_le : ∫ p, g p ^ 2 ∂Q ≤ ∫ p, |g p| ∂Q := by
        have hg_abs_int : Integrable (fun p ↦ |g p|) Q :=
          (integrable_const 1).mono' (by dsimp [g]; fun_prop) (ae_of_all Q fun _ ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact Real.abs_cos_le_one _)
        exact integral_mono hg2_int hg_abs_int fun p ↦ by
          rw [← sq_abs (g p)]
          exact sq_le (abs_nonneg _) (Real.abs_cos_le_one _)
      exact hcs.trans (mul_le_mul hf2_le hg2_le (integral_nonneg fun _ ↦ sq_nonneg _)
        (Real.exp_nonneg _))
    have hfst : IsSubgaussianUnitVar Prod.fst Q B :=
      (HasLaw.isSubgaussianUnitVar_iff
        (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).hasLaw).mpr hμ
    have hsnd : IsSubgaussianUnitVar Prod.snd Q B :=
      (HasLaw.isSubgaussianUnitVar_iff
        (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ)).hasLaw).mpr hμ
    have hcos_prod : ∏ j : Fin n, ∫ p : ℝ × ℝ, |Real.cos (2 * Real.pi * (p.1 - p.2) * v j)| ∂Q ≤
        Real.exp (-(M / (64 * B ^ 4))) := by
      refine IsSubgaussianUnitVar.prod_integral_abs_cos_two_pi_le_exp_of_forall_torusNorm
        hfst hsnd (indepFun_prod₀ aemeasurable_id aemeasurable_id) (fun j ↦ v j) fun r hr ↦ ?_
      have hr' : r ∈ Set.Icc (1 : ℝ) (256 * B ^ 4) :=
        ⟨by linarith [hr.1], hr.2.trans (by nlinarith)⟩
      exact (hM r hr').trans_eq (by rfl)
    have hpow4 : ‖∏ j : Fin n, ∫ x : ℝ, ψ j x ∂μ‖ ^ 4 ≤
        (Real.exp (-(M / (256 * B ^ 4)) + 32 * B ^ 2 * ‖u‖ ^ 2)) ^ 4 := by
      have hnorm_prod : ‖∏ j : Fin n, ∫ x : ℝ, ψ j x ∂μ‖ ^ 4 =
          ∏ j : Fin n, (‖∫ x : ℝ, ψ j x ∂μ‖ ^ 2) ^ 2 := by
        rw [norm_prod, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring
      rw [hnorm_prod]
      calc ∏ j : Fin n, (‖∫ x : ℝ, ψ j x ∂μ‖ ^ 2) ^ 2
          ≤ ∏ j : Fin n, (Real.exp (128 * B ^ 2 * u j ^ 2) *
              ∫ p : ℝ × ℝ, |Real.cos (2 * Real.pi * (p.1 - p.2) * v j)| ∂Q) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ hcoord_bound j
        _ = (∏ j : Fin n, Real.exp (128 * B ^ 2 * u j ^ 2)) *
              ∏ j : Fin n, ∫ p : ℝ × ℝ, |Real.cos (2 * Real.pi * (p.1 - p.2) * v j)| ∂Q :=
            Finset.prod_mul_distrib
        _ ≤ (∏ j : Fin n, Real.exp (128 * B ^ 2 * u j ^ 2)) * Real.exp (-(M / (64 * B ^ 4))) :=
            mul_le_mul_of_nonneg_left hcos_prod
              (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
        _ = (Real.exp (-(M / (256 * B ^ 4)) + 32 * B ^ 2 * ‖u‖ ^ 2)) ^ 4 := by
            rw [← Real.exp_sum, ← Real.exp_add, ← exp_natCast_mul]
            congr 1
            have hu_sum : ∑ j : Fin n, 128 * B ^ 2 * u j ^ 2 = 128 * B ^ 2 * ‖u‖ ^ 2 := by
              rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
              simp [Real.norm_eq_abs]
            rw [hu_sum]
            push_cast
            field_simp [hB_pos.ne']
            ring
    rw [hprod_eq]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_nonneg _) (by decide : 4 ≠ 0)).mp hpow4

/-- **Exponentially tilted characteristic-function decay ( (ii)).**
For every `B > 0`, there exists `c ∈ (0, 1)` depending only on `B` such that for any `X ∼ Col_n(μ)`
with `μ ∈ Γ_B` and all `u v: EuclideanSpace ℝ (Fin n)`,
`‖∫ exp(2π i ⟨X, v⟩ + ⟨X, u⟩) dP‖ ≤ exp(-c inf_{r ∈ [1, c⁻¹]} torusNorm(r • v)² + c⁻¹ ‖u‖²)`. -/
theorem exists_const_tilted_charFun_bound {B : ℝ} (hB : 0 < B) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Ω → Fin n → ℝ}
        {μ : Measure ℝ} {P : Measure Ω},
        HasColEntryLaw X μ P → IsSubgaussianUnitVar id μ B →
        ∀ u v : EuclideanSpace ℝ (Fin n),
          ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (WithLp.toLp 2 (X ω)) v : ℂ) +
              (inner ℝ (WithLp.toLp 2 (X ω)) u : ℂ)) ∂P‖ ≤
            Real.exp (-c * sInf ((fun r : ℝ ↦ torusNorm (r • v) ^ 2) '' Set.Icc 1 c⁻¹) +
              c⁻¹ * ‖u‖ ^ 2) := by
  let c : ℝ := 1 / (256 * (B ^ 4 + 1))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt1 : c < 1 := by
    dsimp [c]
    exact (div_lt_one (by positivity)).mpr (by nlinarith [pow_pos hB 4])
  refine ⟨c, ⟨hc_pos, hc_lt1⟩, ?_⟩
  intro Ω _ n X μ P hX hμ u v
  set S := (fun r : ℝ ↦ torusNorm (r • v) ^ 2) '' Set.Icc 1 c⁻¹
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨r, _, rfl⟩; exact sq_nonneg _⟩
  have hcinv_eq : c⁻¹ = 256 * (B ^ 4 + 1) := by dsimp [c]; field_simp
  have hsub : ∀ r ∈ Set.Icc (1 : ℝ) (256 * B ^ 4), sInf S ≤ torusNorm (r • v) ^ 2 := fun r hr ↦
    csInf_le hbdd ⟨r, ⟨hr.1, hr.2.trans (by rw [hcinv_eq]; linarith)⟩, rfl⟩
  have hbase := norm_integral_cexp_tilted_inner_le_of_forall_torusNorm hX hμ u v hsub
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  have hsInf_nn : 0 ≤ sInf S := Real.sInf_nonneg (by rintro _ ⟨r, _, rfl⟩; exact sq_nonneg _)
  have hc_le : c ≤ 1 / (256 * B ^ 4) := by
    dsimp [c]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1 : c * sInf S ≤ sInf S / (256 * B ^ 4) := by
    simpa [div_eq_inv_mul, one_div] using mul_le_mul_of_nonneg_right hc_le hsInf_nn
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  have h32_le : 32 * B ^ 2 ≤ c⁻¹ := by rw [hcinv_eq]; nlinarith
  have h2 : 32 * B ^ 2 * ‖u‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h32_le (sq_nonneg _)
  linarith

end TiltedCharFun

/-! ### 3. Rudelson–Vershynin inverse Littlewood–Offord and negative correlation -/

section InverseLittlewoodOfford

private lemma HasColEntryLaw.measurable_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hX : HasColEntryLaw X μ P) (v : EuclideanSpace ℝ (Fin n)) :
    Measurable fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) v := by
  have heq : (fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) v) = fun ω ↦ ∑ j : Fin n, v j * X ω j := by
    ext ω; simp [PiLp.inner_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hX.measurable_apply j)

/-- Unit-vector Euclidean projections `⟨X, v⟩` (`‖v‖ = 1`) of `X ∼ Col_n(μ)` (`μ ∈ Γ_B`) belong to
`Γ_{12 B}`. -/
theorem HasColEntryLaw.isSubgaussianUnitVar_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    IsSubgaussianUnitVar (fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) v) P (12 * B) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hn : n ≠ 0 := fun hn0 ↦ by
    subst hn0; simp [Subsingleton.elim v 0] at hv
  have i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have : IsProbabilityMeasure μ := (hX.hasLaw i₀).isProbabilityMeasure_iff.mp inferInstance
  have hcoord : ∀ j : Fin n, IsSubgaussianUnitVar (fun ω ↦ X ω j) P B := fun j ↦
    (HasLaw.isSubgaussianUnitVar_iff (hX.hasLaw j)).mpr hμ
  have hmom : IsSubgaussianMomentBounded (fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) v) P (12 * B) := by
    refine (HasSubgaussianMGF.isSubgaussianMomentBounded
      (ProbabilityTheory.HasColEntryLaw.hasSubgaussianMGF_inner hX hμ v)).mono ?_
    change 2 * Real.sqrt (32 * B ^ 2 * ‖v‖ ^ 2) ≤ 12 * B
    have hle_sq : (2 * Real.sqrt (32 * B ^ 2 * ‖v‖ ^ 2)) ^ 2 ≤ (12 * B) ^ 2 := by
      rw [hv, one_pow, mul_one, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hle_sq
  have hfun (ω : Ω) : inner ℝ (WithLp.toLp 2 (X ω)) v = ∑ j : Fin n, v j * X ω j := by
    simp [PiLp.inner_apply]
  have hmean : ∫ ω, inner ℝ (WithLp.toLp 2 (X ω)) v ∂P = 0 := by
    simp_rw [hfun]
    rw [integral_finsetSum _ fun j _ ↦ (hcoord j).integrable.const_mul (v j)]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (hcoord j).integral_eq_zero,
      mul_zero]
  have hsq : ∫ ω, (inner ℝ (WithLp.toLp 2 (X ω)) v) ^ 2 ∂P = 1 := by
    have hexp (ω : Ω) : (inner ℝ (WithLp.toLp 2 (X ω)) v) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (X ω i * X ω j) := by
      rw [hfun, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij (i j : Fin n) : Integrable (fun ω ↦ (v i * v j) * (X ω i * X ω j)) P :=
      ((hcoord i).memLp_two.integrable_mul (hcoord j).memLp_two).const_mul (v i * v j)
    have hint_row (i : Fin n) :
        Integrable (fun ω ↦ ∑ j : Fin n, (v i * v j) * (X ω i * X ω j)) P := by fun_prop
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ hint_row i]
    have hdiag (i : Fin n) :
        ∫ ω, ∑ j : Fin n, (v i * v j) * (X ω i * X ω j) ∂P = v i ^ 2 := by
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j, Finset.sum_eq_single i]
      · rw [integral_const_mul, show (fun ω ↦ X ω i * X ω i) = fun ω ↦ X ω i ^ 2 by ext ω; ring,
          (hcoord i).integral_sq_eq_one, mul_one, sq]
      · intro j _ hji
        rw [integral_const_mul,
          (hX.iIndepFun.indepFun hji.symm).integral_fun_mul_eq_mul_integral
            (hX.measurable_apply i).aestronglyMeasurable
            (hX.measurable_apply j).aestronglyMeasurable,
          (hcoord i).integral_eq_zero, zero_mul, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]
    have hv2 : ‖v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [← hv2, hv, one_pow]
  rw [isSubgaussianUnitVar_iff]
  exact ⟨hmom, hmean, hsq⟩

private lemma levyConc_quarter_le_of_isSubgaussianUnitVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {B : ℝ}
    (hZ : Measurable Z) (hsub : IsSubgaussianUnitVar Z P B) :
    levyConc Z P (1 / 4) ≤ Real.exp (-(1 / (256 * B ^ 4))) := by
  have hB_pos : 0 < B := hsub.pos_bound
  refine levyConc_le_of_forall fun x ↦ ?_
  let μZ : Measure ℝ := P.map Z
  have hLaw : HasLaw Z μZ P := ⟨hZ.aemeasurable, rfl⟩
  have : IsProbabilityMeasure μZ := hLaw.isProbabilityMeasure_iff.mp inferInstance
  have hμZ : IsSubgaussianUnitVar id μZ B := (HasLaw.isSubgaussianUnitVar_iff hLaw).mp hsub
  let A : Set ℝ := {y | |y - x| ≤ 1 / 4}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub_const x)) measurable_const
  have hp_eq : P.real {ω | |Z ω - x| ≤ 1 / 4} = μZ.real A := by
    simp only [measureReal_def, μZ, Measure.map_apply hZ hA_meas]; rfl
  let Q : Measure (ℝ × ℝ) := μZ.prod μZ
  have hfst : IsSubgaussianUnitVar Prod.fst Q B :=
    (HasLaw.isSubgaussianUnitVar_iff
      (MeasureTheory.measurePreserving_fst (μ := μZ) (ν := μZ)).hasLaw).mpr hμZ
  have hsnd : IsSubgaussianUnitVar Prod.snd Q B :=
    (HasLaw.isSubgaussianUnitVar_iff
      (MeasureTheory.measurePreserving_snd (μ := μZ) (ν := μZ)).hasLaw).mpr hμZ
  let W : Set (ℝ × ℝ) := {p | 1 ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ 16 * B ^ 2}
  have hW_meas : MeasurableSet W :=
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
        measurable_const)
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hsub.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  have hB4_ge : (1 / 4 : ℝ) ≤ B ^ 4 := by nlinarith
  have hconst_le : 1 / (128 * B ^ 4) ≤
      4 * (1 - (1 / 2 : ℝ)) ^ 2 / (32 * B ^ 4 + 6) - 2 / (16 * B ^ 2) ^ 2 := by
    have h1 : 1 / (64 * B ^ 4) ≤ 1 / (32 * B ^ 4 + 6) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (128 * B ^ 4) = 1 / (64 * B ^ 4) - 2 / (16 * B ^ 2) ^ 2 := by
      field_simp [hB_pos.ne']; ring
    have h3 : 4 * (1 - (1 / 2 : ℝ)) ^ 2 / (32 * B ^ 4 + 6) = 1 / (32 * B ^ 4 + 6) := by ring
    linarith
  have hW_ge : 1 / (128 * B ^ 4) ≤ Q.real W :=
    hconst_le.trans (hfst.measureReal_symm_mem_Icc_ge hsnd
      (indepFun_prod₀ aemeasurable_id aemeasurable_id) (a := 1) (b := 16 * B ^ 2) (θ := 1 / 2)
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by positivity))
  have hdisj : Disjoint (A ×ˢ A) W := Set.disjoint_left.mpr fun p hpA hpW ↦ by
    have htri : |p.1 - p.2| ≤ |p.1 - x| + |p.2 - x| := by
      rw [show p.1 - p.2 = (p.1 - x) - (p.2 - x) by ring]; exact abs_sub _ _
    have h1 : |p.1 - x| ≤ 1 / 4 := hpA.1
    have h2 : |p.2 - x| ≤ 1 / 4 := hpA.2
    have h3 : 1 ≤ |p.1 - p.2| := hpW.1
    linarith
  have hunion : Q.real (A ×ˢ A) + Q.real W ≤ 1 := by
    rw [← measureReal_union hdisj hW_meas]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hprod_eq : Q.real (A ×ˢ A) = (μZ.real A) ^ 2 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, sq, measureReal_def]
  have hsq_le : (μZ.real A) ^ 2 ≤ (Real.exp (-(1 / (256 * B ^ 4)))) ^ 2 := by
    have h1 : (μZ.real A) ^ 2 ≤ 1 - 1 / (128 * B ^ 4) := by linarith
    have h2 : 1 - 1 / (128 * B ^ 4) ≤ Real.exp (-(1 / (128 * B ^ 4))) := by
      linarith [Real.add_one_le_exp (-(1 / (128 * B ^ 4)))]
    exact h1.trans (h2.trans_eq (by
      rw [sq, ← Real.exp_add]; congr 1; field_simp [hB_pos.ne']; ring))
  rw [hp_eq]
  exact (pow_le_pow_iff_left₀ measureReal_nonneg (Real.exp_nonneg _) two_ne_zero).mp hsq_le

private lemma integral_Icc_exp_neg_mul_sq_le {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M) :
    ∫ θ in Set.Icc (-M) M, Real.exp (-σ ^ 2 * θ ^ 2) ≤ 4 / σ := by
  let g : ℝ → ℝ := fun θ ↦ Real.exp (-σ ^ 2 * θ ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have heven : ∫ θ in (-M)..(0 : ℝ), g θ = ∫ θ in (0 : ℝ)..M, g θ := by
    have hneg := intervalIntegral.integral_comp_neg (a := -M) (b := 0) g
    simp only [neg_zero, neg_neg] at hneg
    have hge : ∀ θ : ℝ, g (-θ) = g θ := fun θ ↦ by dsimp [g]; ring_nf
    simp_rw [hge] at hneg; exact hneg
  have hsplit : ∫ θ in Set.Icc (-M) M, g θ = 2 * ∫ θ in (0 : ℝ)..M, g θ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-M) 0)
      (hg_cont.intervalIntegrable (μ := volume) 0 M)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc (μ := volume),
      ← intervalIntegral.integral_of_le (by linarith), ← hadj, heven]; ring
  have hexp_quarter : Real.exp (1 / 4) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hprod : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; norm_num
    exact (Real.exp_le_exp.mpr (by norm_num)).trans
      (by nlinarith [Real.exp_pos (1 / 2 : ℝ)] : Real.exp (1 / 2) ≤ 2)
  have hhalf : ∫ θ in (0 : ℝ)..M, g θ ≤ 2 / σ := by
    let h : ℝ → ℝ := fun θ ↦ 2 * Real.exp (-σ * θ)
    have hh_cont : Continuous h := by dsimp [h]; fun_prop
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) M, g θ ≤ h θ := fun θ _ ↦ by
      dsimp [g, h]
      calc Real.exp (-σ ^ 2 * θ ^ 2)
          ≤ Real.exp (1 / 4 + (-σ * θ)) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (σ * θ - 1 / 2)])
        _ = Real.exp (1 / 4) * Real.exp (-σ * θ) := Real.exp_add _ _
        _ ≤ 2 * Real.exp (-σ * θ) := mul_le_mul_of_nonneg_right hexp_quarter (Real.exp_nonneg _)
    have hmono := intervalIntegral.integral_mono_on hM.le
      (hg_cont.intervalIntegrable (μ := volume) 0 M)
      (hh_cont.intervalIntegrable (μ := volume) 0 M) hpt
    let F : ℝ → ℝ := fun θ ↦ -(2 / σ) * Real.exp (-σ * θ)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) M, HasDerivAt F (h θ) θ := fun θ _ ↦ by
      refine ((((hasDerivAt_id θ).const_mul (-σ)).exp).const_mul (-(2 / σ))).congr_deriv ?_
      dsimp [h]; field_simp [hσ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hh_cont.intervalIntegrable (μ := volume) 0 M)] at hmono
    dsimp [F] at hmono
    simp only [mul_zero, Real.exp_zero, mul_one] at hmono
    linarith [(by positivity : 0 ≤ 2 / σ * Real.exp (-σ * M))]
  change ∫ θ in Set.Icc (-M) M, g θ ≤ 4 / σ
  rw [hsplit]
  exact (mul_le_mul_of_nonneg_left hhalf zero_le_two).trans_eq (by ring)

private lemma eight_mul_integral_tilted_charFun_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {n : ℕ} {X : Ω → Fin n → ℝ} {B α γ ε : ℝ}
    (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (hα0 : 0 < α) (hγ0 : 0 < γ) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (w : EuclideanSpace ℝ (Fin n)) (hε : 0 < ε)
    (hlcd : 256 * (B ^ 4 + 1) / ε < leastCommonDenom α γ v) :
    8 * ε * (∫ θ in Set.Icc (-ε⁻¹) ε⁻¹,
        ‖∫ ω, Complex.exp
          ((2 * Real.pi * θ * inner ℝ (WithLp.toLp 2 (X ω)) v : ℝ) * Complex.I +
            (inner ℝ (WithLp.toLp 2 (X ω)) w : ℂ)) ∂P‖) ≤
      Real.exp (256 * (B ^ 4 + 1) * ‖w‖ ^ 2) *
        (32 / (Real.sqrt (1 / (256 * (B ^ 4 + 1))) * γ) * ε +
          16 * Real.exp (-(1 / (256 * (B ^ 4 + 1))) * α * n)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  let c₁ : ℝ := 1 / (256 * (B ^ 4 + 1))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let Z : Ω → ℝ := fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) v
  let W : Ω → ℝ := fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) w
  let g : ℝ → ℝ := fun θ ↦
    ‖∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I + (W ω : ℂ)) ∂P‖
  have hg_cont : Continuous g := continuous_norm.comp
    (continuous_tiltedCharFun (ProbabilityTheory.HasColEntryLaw.measurable_inner hX v)
      (ProbabilityTheory.HasColEntryLaw.measurable_inner hX w)
      (ProbabilityTheory.HasColEntryLaw.integrable_exp_inner hX hμ w))
  let σ : ℝ := Real.sqrt c₁ * γ
  have hσ_pos : 0 < σ := mul_pos (Real.sqrt_pos.mpr hc₁_pos) hγ0
  let maj : ℝ → ℝ := fun θ ↦
    Real.exp (256 * (B ^ 4 + 1) * ‖w‖ ^ 2) *
      (Real.exp (-σ ^ 2 * θ ^ 2) + Real.exp (-c₁ * α * n))
  have hmaj_cont : Continuous maj := by dsimp [maj]; fun_prop
  have hpt : ∀ θ ∈ Set.Icc (-ε⁻¹) ε⁻¹, g θ ≤ maj θ := by
    intro θ hθ
    have hθ_abs : |θ| ≤ ε⁻¹ := abs_le.mpr hθ
    have harg_eq : g θ =
        ‖∫ ω, Complex.exp
          (2 * Real.pi * Complex.I * (inner ℝ (WithLp.toLp 2 (X ω)) (θ • v) : ℂ) +
            (inner ℝ (WithLp.toLp 2 (X ω)) w : ℂ)) ∂P‖ := by
      dsimp [g, Z, W]; congr 1
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      dsimp only; rw [inner_smul_right]; congr 1; push_cast; ring
    have hwin : ∀ r ∈ Set.Icc (1 : ℝ) (256 * B ^ 4),
        min (γ ^ 2 * θ ^ 2) (α * n) ≤ torusNorm (r • (θ • v)) ^ 2 := by
      intro r hr
      rcases eq_or_ne θ 0 with rfl | hθ_ne
      · have h0 : min (γ ^ 2 * (0 : ℝ) ^ 2) (α * (n : ℝ)) = 0 := by
          rw [zero_pow two_ne_zero, mul_zero]; exact min_eq_left (by positivity)
        rw [h0]; exact sq_nonneg _
      · have hθ_pos : 0 < |θ| := abs_pos.mpr hθ_ne
        set s : ℝ := r * |θ|
        have hs_pos : 0 < s := mul_pos (by linarith [hr.1]) hθ_pos
        have hs_lt : s < leastCommonDenom α γ v :=
          ((mul_le_mul (by linarith [hr.2]) hθ_abs (abs_nonneg θ) (by positivity)).trans_eq
            (div_eq_mul_inv _ _).symm).trans_lt hlcd
        have htn_eq : torusNorm (r • (θ • (v : Fin n → ℝ))) = torusNorm (s • (v : Fin n → ℝ)) := by
          dsimp [s]; rw [smul_smul]
          rcases le_total 0 θ with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_nonpos h0, mul_neg, neg_smul, torusNorm_neg]
        have hlcd_le := le_torusNorm_of_lt_leastCommonDenom hs_pos hs_lt
        have hnorm_sv : ‖WithLp.toLp 2 (s • (v : Fin n → ℝ))‖ = s := by
          change ‖s • v‖ = s; rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hv, mul_one]
        rw [hnorm_sv] at hlcd_le
        have hγθ_le : min (γ * |θ|) (Real.sqrt (α * n)) ≤ torusNorm (s • (v : Fin n → ℝ)) :=
          (min_le_min_right _ (mul_le_mul_of_nonneg_left
            (by dsimp [s]; nlinarith [hr.1, hθ_pos]) hγ0.le)).trans hlcd_le
        have hsq := pow_le_pow_left₀ (le_min (by positivity) (Real.sqrt_nonneg _)) hγθ_le 2
        have hmin_sq : (min (γ * |θ|) (Real.sqrt (α * n))) ^ 2 = min (γ ^ 2 * θ ^ 2) (α * n) := by
          rcases le_total (γ * |θ|) (Real.sqrt (α * n)) with hle | hle
          · have hsq_le := pow_le_pow_left₀ (by positivity) hle 2
            rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)] at hsq_le
            rw [min_eq_left hle, min_eq_left hsq_le, mul_pow, sq_abs]
          · have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
            rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)] at hsq_le
            rw [min_eq_right hle, min_eq_right hsq_le, Real.sq_sqrt (by positivity)]
        rwa [hmin_sq, ← htn_eq] at hsq
    have hbase := norm_integral_cexp_tilted_inner_le_of_forall_torusNorm hX hμ w (θ • v) hwin
    rw [harg_eq]; refine hbase.trans ?_
    let M : ℝ := min (γ ^ 2 * θ ^ 2) (α * n)
    have hM_nn : 0 ≤ M := le_min (by positivity) (by positivity)
    have hc₁_le : c₁ ≤ 1 / (256 * B ^ 4) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hM_div : c₁ * M ≤ M / (256 * B ^ 4) := by
      simpa [div_eq_inv_mul, one_div] using mul_le_mul_of_nonneg_right hc₁_le hM_nn
    have hw_le : 32 * B ^ 2 * ‖w‖ ^ 2 ≤ 256 * (B ^ 4 + 1) * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hexp1 : Real.exp (-(M / (256 * B ^ 4)) + 32 * B ^ 2 * ‖w‖ ^ 2) ≤
        Real.exp (256 * (B ^ 4 + 1) * ‖w‖ ^ 2) * Real.exp (-c₁ * M) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hexp_min : Real.exp (-c₁ * M) ≤ Real.exp (-σ ^ 2 * θ ^ 2) + Real.exp (-c₁ * α * n) := by
      have hσ_eq : -c₁ * (γ ^ 2 * θ ^ 2) = -σ ^ 2 * θ ^ 2 := by
        dsimp [σ]; rw [mul_pow, Real.sq_sqrt hc₁_pos.le]; ring
      dsimp [M]
      rcases min_cases (γ ^ 2 * θ ^ 2) (α * n) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin, hσ_eq]; linarith [Real.exp_pos (-c₁ * α * n)]
      · rw [hmin, ← mul_assoc]; linarith [Real.exp_pos (-σ ^ 2 * θ ^ 2)]
    exact hexp1.trans (mul_le_mul_of_nonneg_left hexp_min (Real.exp_nonneg _))
  have hint_le : ∫ θ in Set.Icc (-ε⁻¹) ε⁻¹, g θ ≤ ∫ θ in Set.Icc (-ε⁻¹) ε⁻¹, maj θ :=
    setIntegral_mono_on hg_cont.integrableOn_Icc hmaj_cont.integrableOn_Icc measurableSet_Icc hpt
  have hmaj_int : ∫ θ in Set.Icc (-ε⁻¹) ε⁻¹, maj θ ≤
      Real.exp (256 * (B ^ 4 + 1) * ‖w‖ ^ 2) *
        (4 / σ + 2 * ε⁻¹ * Real.exp (-c₁ * α * n)) := by
    have hf1 : IntegrableOn (fun θ ↦ Real.exp (-σ ^ 2 * θ ^ 2)) (Set.Icc (-ε⁻¹) ε⁻¹) :=
      (by fun_prop : Continuous fun θ ↦ Real.exp (-σ ^ 2 * θ ^ 2)).integrableOn_Icc
    have hf2 : IntegrableOn (fun _ : ℝ ↦ Real.exp (-c₁ * α * n)) (Set.Icc (-ε⁻¹) ε⁻¹) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have heq : ∫ θ in Set.Icc (-ε⁻¹) ε⁻¹, maj θ =
        Real.exp (256 * (B ^ 4 + 1) * ‖w‖ ^ 2) *
          ((∫ θ in Set.Icc (-ε⁻¹) ε⁻¹, Real.exp (-σ ^ 2 * θ ^ 2)) +
            ∫ _ in Set.Icc (-ε⁻¹) ε⁻¹, Real.exp (-c₁ * α * n)) := by
      dsimp [maj]; rw [integral_const_mul, integral_add hf1 hf2]
    have hconst_int : ∫ _ in Set.Icc (-ε⁻¹) ε⁻¹, Real.exp (-c₁ * α * n) =
        2 * ε⁻¹ * Real.exp (-c₁ * α * n) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [inv_pos.mpr hε]), smul_eq_mul]
      ring
    rw [heq, hconst_int]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (integral_Icc_exp_neg_mul_sq_le hσ_pos (inv_pos.mpr hε)) _)
      (Real.exp_nonneg _)
  refine (mul_le_mul_of_nonneg_left (hint_le.trans hmaj_int) (by positivity : 0 ≤ 8 * ε)).trans_eq
    ?_
  dsimp [σ, c₁]; field_simp [hε.ne', (Real.sqrt_pos.mpr hc₁_pos).ne', hγ0.ne']; ring

private lemma sixteen_le_exp_half_of_eight_le {x : ℝ} (hx : 8 ≤ x) :
    (16 : ℝ) ≤ Real.exp (x / 2) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (16 : ℝ) = 2 ^ 4 := by norm_num
    _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two he1 4
    _ = Real.exp 4 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)

/-- **Rudelson–Vershynin inverse Littlewood–Offord theorem**
( (i)). For every `B > 0` and `γ ∈ (0, 1)`, there exist
constants `C > 0` and `c > 0` depending only on `(B, γ)` such that for every `n: ℕ`, `α ∈ (0, 1)`,
`X ∼ Col_n(μ)` (`μ ∈ Γ_B`), unit vector `v`, and `ε > 0` with `C / ε < leastCommonDenom α γ v`
(where `leastCommonDenom α γ v` carries threshold `Real.sqrt (α * n)`),
`levyConc (fun ω ↦ ⟨X ω, v⟩) P ε ≤ C * ε + exp(-c * α * n)`. -/
theorem exists_rv_inverse_littlewood_offord {B γ : ℝ} (hB : 0 < B) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ c > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ {X : Ω → Fin n → ℝ} {μ : Measure ℝ} {P : Measure Ω},
          HasColEntryLaw X μ P → IsSubgaussianUnitVar id μ B →
        ∀ {v : EuclideanSpace ℝ (Fin n)}, ‖v‖ = 1 →
        ∀ {ε : ℝ}, 0 < ε → C / ε < leastCommonDenom α γ v →
          levyConc (fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) v) P ε ≤
            C * ε + Real.exp (-c * α * n) := by
  let c₁ : ℝ := 1 / (256 * (B ^ 4 + 1))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let c₀ : ℝ := 1 / (256 * (12 * B + 1) ^ 4)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀_le1 : c₀ ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [one_le_pow₀ (n := 4) (by linarith : (1 : ℝ) ≤ 12 * B + 1)])
  let C₀ : ℝ := max (256 * (B ^ 4 + 1)) (32 / (Real.sqrt c₁ * γ))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let c : ℝ := (c₀ / 16) * c₁
  refine ⟨C₀, hC₀_pos, c, by dsimp [c]; positivity, ?_⟩
  intro Ω _ n α hα X μ P hX hμ v hv ε hε hlcd
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) v
  have hC_ge4 : 4 ≤ C₀ := le_trans (by nlinarith [pow_pos hB 4]) (le_max_left _ _)
  by_cases hε_big : 1 / 4 ≤ ε
  · exact (levyConc_le_one Z P ε).trans
      ((by nlinarith : (1 : ℝ) ≤ C₀ * ε).trans (le_add_of_nonneg_right (Real.exp_nonneg _)))
  · push Not at hε_big
    by_cases hαn_big : 8 ≤ c₁ * α * n
    · have hlcd' : 256 * (B ^ 4 + 1) / ε < leastCommonDenom α γ v :=
        (div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans_lt hlcd
      have hesseen := levyConc_le_integral_charFun (P := P)
        (ProbabilityTheory.HasColEntryLaw.measurable_inner hX v) hε
      have hfour := eight_mul_integral_tilted_charFun_le hX hμ hα.1 hγ.1 hv 0 hε hlcd'
      simp only [inner_zero_right, Complex.ofReal_zero, add_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
        one_mul] at hfour
      have hcongr : (∫ θ in Set.Icc (-ε⁻¹) ε⁻¹,
            ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z ω : ℂ)) ∂P‖) =
          ∫ θ in Set.Icc (-ε⁻¹) ε⁻¹,
            ‖∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I) ∂P‖ :=
        setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ congrArg norm
          (integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only [Z]; congr 1; push_cast; ring))
      rw [hcongr] at hesseen
      have h16 := sixteen_le_exp_half_of_eight_le hαn_big
      have hc_le : c ≤ c₁ / 2 := by dsimp [c]; nlinarith
      have hterm2 : 16 * Real.exp (-c₁ * α * n) ≤ Real.exp (-c * α * n) := by
        calc 16 * Real.exp (-c₁ * α * n)
            ≤ Real.exp (c₁ * α * n / 2) * Real.exp (-c₁ * α * n) :=
              mul_le_mul_of_nonneg_right h16 (Real.exp_nonneg _)
          _ = Real.exp (-(c₁ / 2) * α * n) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-c * α * n) := Real.exp_le_exp.mpr
              (by nlinarith [mul_nonneg hα.1.le (Nat.cast_nonneg (α := ℝ) n)])
      exact (hesseen.trans hfour).trans
        (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le) hterm2)
    · push Not at hαn_big
      have hq := levyConc_quarter_le_of_isSubgaussianUnitVar
        (ProbabilityTheory.HasColEntryLaw.measurable_inner hX v)
        (ProbabilityTheory.HasColEntryLaw.isSubgaussianUnitVar_inner hX hμ hv)
      have hc₀_le : c₀ ≤ 1 / (256 * (12 * B) ^ 4) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4)
          (by positivity))
      have hcan_le : c * α * n ≤ c₀ := by dsimp [c]; nlinarith [hc₀_pos]
      exact ((levyConc_mono Z P hε_big.le).trans hq).trans
        ((Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (by positivity)))

/-- **Small-ball and large-deviation negative correlation**
( (ii)). For every `B > 0` and `γ ∈ (0, 1)`, there exist
constants `C > 0` and `c > 0` depending only on `(B, γ)` such that for every `n: ℕ`, `α ∈ (0, 1)`,
`X ∼ Col_n(μ)` (`μ ∈ Γ_B`), unit vectors `v, u`, `ε > 0` with `C / ε < leastCommonDenom α γ v`, and
`t ≥ 0`, `P(|⟨X, v⟩| ≤ ε ∧ t ≤ ⟨X, u⟩) ≤ C * ε * exp(-c * t²) + exp(-c * (α * n + t²))`. -/
theorem exists_linear_small_ball_large_dev_neg_corr {B γ : ℝ} (hB : 0 < B)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ c > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ {X : Ω → Fin n → ℝ} {μ : Measure ℝ} {P : Measure Ω},
          HasColEntryLaw X μ P → IsSubgaussianUnitVar id μ B →
        ∀ {v u : EuclideanSpace ℝ (Fin n)}, ‖v‖ = 1 → ‖u‖ = 1 →
        ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t → C / ε < leastCommonDenom α γ v →
          P.real {ω | |inner ℝ (WithLp.toLp 2 (X ω)) v| ≤ ε ∧
              t ≤ inner ℝ (WithLp.toLp 2 (X ω)) u} ≤
            C * ε * Real.exp (-c * t ^ 2) + Real.exp (-c * (α * n + t ^ 2)) := by
  let c₁ : ℝ := 1 / (256 * (B ^ 4 + 1))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let c₂ : ℝ := 1 / (64 * (B ^ 2 + 1))
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  let c₀ : ℝ := 1 / (256 * (12 * B + 1) ^ 4)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀_le1 : c₀ ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [one_le_pow₀ (n := 4) (by linarith : (1 : ℝ) ≤ 12 * B + 1)])
  let C₀ : ℝ := max (256 * (B ^ 4 + 1)) (32 / (Real.sqrt c₁ * γ))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let c : ℝ := (c₀ / 16) * min c₁ c₂
  refine ⟨C₀, hC₀_pos, c, by dsimp [c]; positivity, ?_⟩
  intro Ω _ n α hα X μ P hX hμ v u hv hu ε t hε ht hlcd
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) v
  let U : Ω → ℝ := fun ω ↦ inner ℝ (WithLp.toLp 2 (X ω)) u
  have htail : P.real {ω | t ≤ U ω} ≤ Real.exp (-c₂ * t ^ 2) := by
    refine ((ProbabilityTheory.HasColEntryLaw.hasSubgaussianMGF_inner hX hμ u).measure_ge_le
      ht).trans (Real.exp_le_exp.mpr ?_)
    change -t ^ 2 / (2 * (32 * B ^ 2 * ‖u‖ ^ 2)) ≤ -c₂ * t ^ 2
    rw [hu, one_pow, mul_one]
    have hdiv : c₂ ≤ 1 / (64 * B ^ 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg t)
    have heq : -(1 / (64 * B ^ 2) * t ^ 2) = -t ^ 2 / (2 * (32 * B ^ 2)) := by
      field_simp [hB.ne']; ring
    linarith
  have hc_le_c₁ : c ≤ c₁ / 16 := by dsimp [c]; nlinarith [min_le_left c₁ c₂]
  have hc_le_c₂ : c ≤ c₂ / 16 := by dsimp [c]; nlinarith [min_le_right c₁ c₂]
  have hC_ge4 : 4 ≤ C₀ := le_trans (by nlinarith [pow_pos hB 4]) (le_max_left _ _)
  have hsub_U : {ω | |Z ω| ≤ ε ∧ t ≤ U ω} ⊆ {ω | t ≤ U ω} := fun _ hω ↦ hω.2
  by_cases hε_big : 1 / 4 ≤ ε
  · exact ((measureReal_mono hsub_U).trans htail).trans <|
      ((Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])).trans_eq (one_mul _).symm).trans <|
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_nonneg _)).trans
          (le_add_of_nonneg_right (Real.exp_nonneg _))
  · push Not at hε_big
    by_cases hαn_big : 8 ≤ c₁ * α * n
    · let lam : ℝ := c₁ / 2 * t
      have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
      let w : EuclideanSpace ℝ (Fin n) := lam • u
      let s : ℝ := lam * t
      have hsub_ev : {ω | |Z ω| ≤ ε ∧ t ≤ U ω} ⊆
          {ω | |Z ω - 0| ≤ ε ∧ s ≤ inner ℝ (WithLp.toLp 2 (X ω)) w} := fun ω ⟨h1, h2⟩ ↦
        ⟨by simpa using h1, by rw [inner_smul_right]; exact mul_le_mul_of_nonneg_left h2 hlam_nn⟩
      have hesseen := (measureReal_mono hsub_ev).trans
        (measureReal_abs_sub_le_and_ge_tilted_esseen
          (ProbabilityTheory.HasColEntryLaw.measurable_inner hX v)
          (ProbabilityTheory.HasColEntryLaw.measurable_inner hX w) 0 s hε
          (ProbabilityTheory.HasColEntryLaw.integrable_exp_inner hX hμ w))
      have hlcd' : 256 * (B ^ 4 + 1) / ε < leastCommonDenom α γ v :=
        (div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans_lt hlcd
      have hfour := eight_mul_integral_tilted_charFun_le hX hμ hα.1 hγ.1 hv w hε hlcd'
      have heq_rhs : 8 * ε * Real.exp (-s) *
            (∫ θ in Set.Icc (-ε⁻¹) ε⁻¹,
              ‖∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I +
                (inner ℝ (WithLp.toLp 2 (X ω)) w : ℂ)) ∂P‖) =
          Real.exp (-s) * (8 * ε * ∫ θ in Set.Icc (-ε⁻¹) ε⁻¹,
            ‖∫ ω, Complex.exp ((2 * Real.pi * θ * Z ω : ℝ) * Complex.I +
              (inner ℝ (WithLp.toLp 2 (X ω)) w : ℂ)) ∂P‖) := by ring
      have hcomb := hesseen.trans (heq_rhs.trans_le
        (mul_le_mul_of_nonneg_left hfour (Real.exp_nonneg _)))
      have hexp_tilt : Real.exp (-s) * Real.exp (256 * (B ^ 4 + 1) * ‖w‖ ^ 2) =
          Real.exp (-(c₁ / 4) * t ^ 2) := by
        rw [← Real.exp_add, show ‖w‖ ^ 2 = lam ^ 2 by
          dsimp [w]; rw [norm_smul, Real.norm_of_nonneg hlam_nn, hu, mul_one]]
        congr 1; dsimp [s, lam, c₁]; field_simp; ring
      rw [← mul_assoc, hexp_tilt, mul_add] at hcomb
      have hterm1 : Real.exp (-(c₁ / 4) * t ^ 2) * (32 / (Real.sqrt c₁ * γ) * ε) ≤
          C₀ * ε * Real.exp (-c * t ^ 2) := by
        rw [mul_comm (Real.exp _) _]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])) (Real.exp_nonneg _) (by positivity)
      have h16 := sixteen_le_exp_half_of_eight_le hαn_big
      have hterm2 : Real.exp (-(c₁ / 4) * t ^ 2) * (16 * Real.exp (-c₁ * α * n)) ≤
          Real.exp (-c * (α * n + t ^ 2)) := by
        calc Real.exp (-(c₁ / 4) * t ^ 2) * (16 * Real.exp (-c₁ * α * n))
            ≤ Real.exp (-(c₁ / 4) * t ^ 2) *
                (Real.exp (c₁ * α * n / 2) * Real.exp (-c₁ * α * n)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h16 (Real.exp_nonneg _)) (Real.exp_nonneg _)
          _ = Real.exp (-(c₁ / 2) * α * n - (c₁ / 4) * t ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-c * (α * n + t ^ 2)) := Real.exp_le_exp.mpr
              (by nlinarith [mul_nonneg hα.1.le (Nat.cast_nonneg (α := ℝ) n), sq_nonneg t])
      exact hcomb.trans (add_le_add hterm1 hterm2)
    · push Not at hαn_big
      by_cases ht_big : 8 ≤ c₂ * t ^ 2
      · have hαn_nn : 0 ≤ α * (n : ℝ) := mul_nonneg hα.1.le (Nat.cast_nonneg n)
        have h1 := mul_le_mul_of_nonneg_right hc_le_c₁ hαn_nn
        exact ((measureReal_mono hsub_U).trans htail).trans
          ((Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])).trans
            (le_add_of_nonneg_left (by positivity)))
      · push Not at ht_big
        have hsub_ev : {ω | |Z ω| ≤ ε ∧ t ≤ U ω} ⊆ {ω | |Z ω - 0| ≤ 1 / 4} :=
          fun _ hω ↦ by simp only [Set.mem_ofPred_eq, sub_zero]; linarith [hω.1]
        have hq := (measureReal_mono hsub_ev).trans
          ((measureReal_abs_sub_le_levyConc Z P (1 / 4) 0).trans
            (levyConc_quarter_le_of_isSubgaussianUnitVar
              (ProbabilityTheory.HasColEntryLaw.measurable_inner hX v)
              (ProbabilityTheory.HasColEntryLaw.isSubgaussianUnitVar_inner hX hμ hv)))
        have hc₀_le : c₀ ≤ 1 / (256 * (12 * B) ^ 4) := one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4)
            (by positivity))
        have hsum_le : c * (α * n + t ^ 2) ≤ c₀ := by
          have hαn_nn : 0 ≤ α * (n : ℝ) := mul_nonneg hα.1.le (Nat.cast_nonneg n)
          have h1 : min c₁ c₂ * (α * n) ≤ 8 :=
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hαn_nn).trans
              (by linarith [hαn_big])
          have h2 : min c₁ c₂ * t ^ 2 ≤ 8 :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg t)).trans ht_big.le
          dsimp [c]; nlinarith [hc₀_pos]
        exact hq.trans ((Real.exp_le_exp.mpr (by linarith)).trans
          (le_add_of_nonneg_left (by positivity)))

end InverseLittlewoodOfford

/-! ### 4. `[Nontrivial]` non-vacuity witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 2` with Rademacher entries confirming that all
hypotheses and conclusions of the inverse Littlewood–Offord and negative-correlation theorems are
simultaneously satisfiable. -/
theorem exists_nontrivial_esseen_small_ball_witness :
    ∃ (μ : Measure ℝ) (P : Measure (Fin 2 → ℝ)) (v u : EuclideanSpace ℝ (Fin 2)) (C c ε : ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      HasColEntryLaw id μ P ∧
      IsSubgaussianUnitVar id μ 1 ∧
      ‖v‖ = 1 ∧ ‖u‖ = 1 ∧
      0 < C ∧ 0 < c ∧ 0 < ε ∧
      C / ε < leastCommonDenom (1 / 200) (1 / 10) v ∧
      P.real {ω | |inner ℝ (WithLp.toLp 2 ω) v| ≤ ε ∧ 1 ≤ inner ℝ (WithLp.toLp 2 ω) u} ≤
        C * ε * Real.exp (-c * 1 ^ 2) + Real.exp (-c * ((1 / 200 : ℝ) * 2 + 1 ^ 2)) := by
  let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  have hX : HasColEntryLaw id μ P := hasColEntryLaw_id_pi μ
  have hμ : IsSubgaussianUnitVar id μ 1 := isSubgaussianUnitVar_rademacherMeasure
  obtain ⟨v₀, hv₀_norm, hv₀_ge, _⟩ := leastCommonDenom_unitVec_unstructured_witness
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v₀
  have hγ : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (1 / 200 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC, c, hc, hthm⟩ := exists_linear_small_ball_large_dev_neg_corr zero_lt_one hγ
  let ε : ℝ := C / 2
  have hε : 0 < ε := half_pos hC
  have hlcd : C / ε < leastCommonDenom (1 / 200) (1 / 10) v := by
    rw [show C / ε = 2 by dsimp [ε]; field_simp [hC.ne']]
    exact (by norm_num : (2 : ℝ) < 4).trans_le hv₀_ge
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) := ⟨0, v, fun h0v ↦ by
    have h := congrArg norm h0v.symm
    rw [hv₀_norm, norm_zero] at h; norm_num at h⟩
  refine ⟨μ, P, v, v, C, c, ε, hnt, hX, hμ, hv₀_norm, hv₀_norm, hC, hc, hε, hlcd, ?_⟩
  simpa using hthm hα hX hμ hv₀_norm hv₀_norm hε zero_le_one hlcd

end Witnesses

end ProbabilityTheory
