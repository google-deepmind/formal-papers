/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.SpikedSampleCovariance.IsotropicResolventBounds

import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedNormBound
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Isotropic Sample-Covariance Resolvent Deterministic Equivalents

Uniform deterministic-equivalent theory on compact `K ⊆ slitRight` for isotropic sample-covariance
resolvents `R(ζ) = (m⁻¹ Z Zᵀ - ζ I)⁻¹` and derivatives `R(ζ)²`, publicly re-exporting
`IsotropicResolventCore` and `IsotropicResolventBounds`:

1. **Cauchy-integral compact-uniform upgrade** for bounded standardized arrays via Tonelli.
2. **Eighth-moment `m ^ (1 / 3)` truncation lift** to varying-space eighth-moment arrays
   `Z k : Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ` (`m k → ∞`, `p k / m k → κ > 0`).
3. **Concrete non-vacuity witness** on the canonical Rademacher product array space.

## Main declarations

* Re-exported from `IsotropicResolventCore` and `IsotropicResolventBounds`:
  `isotropicSampleResolvent`, `isotropicDetScalar`, `isotropicDetScalarDeriv`, `matrixTraceNorm`,
  `slitDist`, `betaBound`, `hasDerivAt_isotropicDetScalar`,
  `tendsto_uniform_isotropicDetScalar_on_compact`,
  `tendsto_uniform_isotropicDetScalarDeriv_on_compact`,
  `hasDerivAt_trace_mul_isotropicSampleResolvent`,
  `integral_norm_trace_isotropicSampleResolvent_sub_le`.
* Finite-sample `O_P(‖Θ_k‖_F / √(m k))` concentration (`ProbabilityTheory`):
  `exists_const_compact_boundedStandardizedArray_isotropicSampleResolvent_le`,
  `eventually_prob_exists_norm_trace_isotropicSampleResolvent_sub_finite_gt_le`,
  `eventually_prob_sSup_norm_trace_isotropicSampleResolvent_sub_finite_gt_le`,
  `isBigOInProbability_sSup_norm_trace_isotropicSampleResolvent_sub_finite`,
  `eventually_prob_exists_norm_trace_isotropicSampleResolvent_sq_sub_gt_le`.
* Limiting `o_P(1)` equivalents & witness (`ProbabilityTheory`):
  `tendsto_prob_exists_norm_trace_isotropicSampleResolvent_sub_gt`,
  `tendsto_prob_sSup_norm_trace_isotropicSampleResolvent_sub_gt`,
  `tendsto_prob_exists_norm_trace_isotropicSampleResolvent_sq_sub_gt`,
  `tendsto_prob_sSup_norm_trace_isotropicSampleResolvent_sq_sub_gt`,
  `tendsto_prob_sSup_norm_trace_rademacherResolvent_sub_gt`.

## References

* Maya Ramchandran, Rajarshi Mukherjee, *On Ensembling vs Merging: Least Squares and Random
  Forests under Covariate Shift*, arXiv:2106.02589 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix MatrixOrder
open scoped NNReal Real

namespace ProbabilityTheory

/-! ### Section 1: Cauchy-Integral Compact-Uniform Upgrade for Bounded Standardized Arrays -/

section CauchyUpgrade

private theorem cauchy_closedBall_bounds_of_hasDerivAt {c : ℂ} {r : ℝ} (hr : 0 < r)
    {f f' : ℂ → ℂ} (hd : ∀ z ∈ Metric.closedBall c (2 * r), HasDerivAt f (f' z) z) :
    ∀ w ∈ Metric.closedBall c r,
      ‖f w‖ ≤ Real.pi⁻¹ *
        ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖f (circleMap c (2 * r) θ)‖ ∧
      ‖f' w‖ ≤ (Real.pi * r)⁻¹ *
        ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖f (circleMap c (2 * r) θ)‖ := by
  have hdiffOn : DifferentiableOn ℂ f (Metric.closedBall c (2 * r)) := fun z hz ↦
    (hd z hz).differentiableAt.differentiableWithinAt
  have hcontOn : ContinuousOn f (Metric.closedBall c (2 * r)) := hdiffOn.continuousOn
  have hci : CircleIntegrable f c (2 * r) :=
    (hcontOn.mono Metric.sphere_subset_closedBall).circleIntegrable (by positivity)
  have hcont_c : Continuous (fun θ : ℝ ↦ f (circleMap c (2 * r) θ)) :=
    hcontOn.comp_continuous (continuous_circleMap c (2 * r)) fun θ ↦
      Metric.sphere_subset_closedBall (circleMap_mem_sphere c (by positivity) θ)
  have hint_norm : IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap c (2 * r) θ)‖)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    (hcont_c.norm.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  intro w hw
  have hw_dist : dist w c ≤ r := Metric.mem_closedBall.mp hw
  have hw_ball : w ∈ Metric.ball c (2 * r) := Metric.mem_ball.mpr (by linarith)
  have hw_not_sph : w ∉ Metric.sphere c |2 * r| := by
    rw [abs_of_pos (by positivity : 0 < 2 * r), Metric.mem_sphere]; linarith
  have hzw_lb : ∀ θ : ℝ, r ≤ ‖circleMap c (2 * r) θ - w‖ := fun θ ↦ by
    have h1 : ‖circleMap c (2 * r) θ - c‖ = 2 * r := by
      rw [← dist_eq_norm, Metric.mem_sphere.mp (circleMap_mem_sphere c (by positivity) θ)]
    have htri := norm_sub_le (circleMap c (2 * r) θ - w) (c - w)
    rw [sub_sub_sub_cancel_right, norm_sub_rev c w, h1] at htri
    linarith [show ‖w - c‖ ≤ r by rwa [← dist_eq_norm]]
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm_2pi : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hderiv_cm : ∀ θ : ℝ, ‖deriv (circleMap c (2 * r)) θ‖ = 2 * r := fun θ ↦ by
    rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
      abs_of_pos (by positivity)]
  have hcirc : ∀ m : ℕ, ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(c, 2 * r), (z - w) ^ (-(m : ℤ)) • f z‖ ≤
      (2 * Real.pi)⁻¹ * ((2 * r * (r ^ m)⁻¹) *
        ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖f (circleMap c (2 * r) θ)‖) := fun m ↦ by
    rw [norm_mul, hnorm_2pi, circleIntegral,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hpt : ∀ θ : ℝ, ‖deriv (circleMap c (2 * r)) θ •
          ((circleMap c (2 * r) θ - w) ^ (-(m : ℤ)) • f (circleMap c (2 * r) θ))‖ ≤
        (2 * r * (r ^ m)⁻¹) * ‖f (circleMap c (2 * r) θ)‖ := fun θ ↦ by
      rw [norm_smul, norm_smul, hderiv_cm θ, norm_zpow, zpow_neg, zpow_natCast]
      have hinvm := inv_anti₀ (pow_pos hr m) (pow_le_pow_left₀ hr.le (hzw_lb θ) m)
      calc 2 * r * ((‖circleMap c (2 * r) θ - w‖ ^ m)⁻¹ * ‖f (circleMap c (2 * r) θ)‖)
          ≤ 2 * r * ((r ^ m)⁻¹ * ‖f (circleMap c (2 * r) θ)‖) := by gcongr
        _ = (2 * r * (r ^ m)⁻¹) * ‖f (circleMap c (2 * r) θ)‖ := by ring
    have hint_g : IntegrableOn (fun θ : ℝ ↦ deriv (circleMap c (2 * r)) θ •
        ((circleMap c (2 * r) θ - w) ^ (-(m : ℤ)) • f (circleMap c (2 * r) θ)))
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      (hci.sub_zpow_smul (-(m : ℤ)) hw_not_sph).out.1.congr_fun
        (fun θ _ ↦ by simp [deriv_circleMap]) measurableSet_Ioc
    have hint_le := (norm_integral_le_integral_norm _).trans <|
      (integral_mono hint_g.norm (hint_norm.const_mul _) hpt).trans_eq (integral_const_mul _ _)
    gcongr
  constructor
  · have hcf : f w = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(c, 2 * r), (z - w) ^ (-(1 : ℕ) : ℤ) • f z := by
      simp only [Nat.cast_one, zpow_neg_one]
      rw [hdiffOn.circleIntegral_sub_inv_smul hw_ball, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ h2pi_ne, one_mul]
    rw [hcf]; exact (hcirc 1).trans_eq (by field_simp [Real.pi_ne_zero, hr.ne'])
  · have hdg := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hw_not_sph).const_mul
      (2 * Real.pi * Complex.I : ℂ)⁻¹
    have heq_ev : (fun u ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(c, 2 * r), (z - u)⁻¹ • f z) =ᶠ[𝓝 w] f :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) fun u hu ↦ by
        dsimp only
        rw [hdiffOn.circleIntegral_sub_inv_smul hu, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ h2pi_ne, one_mul]
    have hf'_eq : f' w = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(c, 2 * r), (z - w) ^ (-(2 : ℕ) : ℤ) • f z :=
      (hd w (Metric.ball_subset_closedBall hw_ball)).unique (hdg.congr_of_eventuallyEq heq_ev.symm)
    rw [hf'_eq]; exact (hcirc 2).trans_eq (by field_simp [Real.pi_ne_zero, hr.ne'])

private theorem continuous_norm_trace_isotropicSampleResolvent_circleMap {p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.closedBall c (2 * r) ⊆ slitRight) (Θ : Matrix (Fin p) (Fin p) ℂ) :
    Continuous (fun q : Matrix (Fin p) (Fin n) ℝ × ℝ ↦
      ‖(Θ * (isotropicSampleResolvent q.1 (circleMap c (2 * r) q.2) -
        isotropicDetScalar ((p : ℝ) / (n : ℝ)) (circleMap c (2 * r) q.2) • 1)).trace‖) := by
  have hκ_pos : 0 < (p : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hn)
  have hR_c : Continuous (fun q : Matrix (Fin p) (Fin n) ℝ × ℝ ↦
      isotropicSampleResolvent q.1 (circleMap c (2 * r) q.2)) :=
    continuousOn_isotropicSampleResolvent_joint.comp_continuous
      (continuous_fst.prodMk ((continuous_circleMap c (2 * r)).comp continuous_snd)) fun q ↦
      ⟨Set.mem_univ _, hball_sub (Metric.sphere_subset_closedBall
        (circleMap_mem_sphere c (by positivity) q.2))⟩
  have hD_c : Continuous (fun q : Matrix (Fin p) (Fin n) ℝ × ℝ ↦
      isotropicDetScalar ((p : ℝ) / (n : ℝ)) (circleMap c (2 * r) q.2)) :=
    continuousOn_isotropicDetScalar_joint.comp_continuous
      (continuous_const.prodMk ((continuous_circleMap c (2 * r)).comp continuous_snd)) fun q ↦
      ⟨hκ_pos, hball_sub (Metric.sphere_subset_closedBall
        (circleMap_mem_sphere c (by positivity) q.2))⟩
  have htr_c : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  have hmul_c : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦ Θ * M) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((continuous_apply j).comp (continuous_apply k))
  exact (htr_c.comp (hmul_c.comp (hR_c.sub (hD_c.smul continuous_const)))).norm

private theorem aemeasurable_and_lintegral_Ioc_le {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → E} (hW : AEMeasurable W P)
    {h : E × ℝ → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ x θ, 0 ≤ h (x, θ))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hpt : ∀ θ : ℝ, ∫⁻ ω, ENNReal.ofReal (h (W ω, θ)) ∂P ≤ ENNReal.ofReal B) :
    let ν : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    AEMeasurable (fun ω ↦ ∫⁻ θ, ENNReal.ofReal (h (W ω, θ)) ∂ν) P ∧
    (∀ ω, ∫⁻ θ, ENNReal.ofReal (h (W ω, θ)) ∂ν =
      ENNReal.ofReal (∫ θ in Set.Ioc 0 (2 * Real.pi), h (W ω, θ))) ∧
    ∫⁻ ω, (∫⁻ θ, ENNReal.ofReal (h (W ω, θ)) ∂ν) ∂P ≤
      ENNReal.ofReal (2 * Real.pi * B) := by
  intro ν
  have hg_aem : AEMeasurable (fun q : Ω × ℝ ↦ ENNReal.ofReal (h (W q.1, q.2))) (P.prod ν) :=
    (ENNReal.continuous_ofReal.comp hh_cont).measurable.comp_aemeasurable
      (hW.prodMap aemeasurable_id)
  refine ⟨hg_aem.lintegral_prod_right', fun ω ↦ ?_, ?_⟩
  · have hcont_ω : Continuous (fun θ : ℝ ↦ h (W ω, θ)) :=
      hh_cont.comp (continuous_const.prodMk continuous_id)
    have hint_ω : Integrable (fun θ : ℝ ↦ h (W ω, θ)) ν :=
      (hcont_ω.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (ofReal_integral_eq_lintegral_ofReal hint_ω (.of_forall (hh_nn (W ω)))).symm
  · rw [lintegral_lintegral_swap hg_aem]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const, show ν Set.univ = ENNReal.ofReal (2 * Real.pi) by
      simp [ν, Real.volume_Ioc], ← ENNReal.ofReal_mul (by positivity), mul_comm]

private theorem prob_closedBall_bsa_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℂ} {r M₄ κ_hi M : ℝ} (hr : 0 < r) (hM_nn : 0 ≤ M)
    (hball_sub : Metric.closedBall c (2 * r) ⊆ slitRight)
    (hM_ge : ∀ z ∈ Metric.closedBall c (2 * r), isotropicPointwiseConst M₄ κ_hi z ≤ M)
    {p n : ℕ} (hn : 0 < n) {K_bd : ℝ} (hκ_hi : (p : ℝ) / (n : ℝ) ≤ κ_hi)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K_bd M₄)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {t : ℝ} (ht : 0 < t) :
    let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
    P {ω | ∃ ζ ∈ Metric.closedBall c r, t * (frobΘ / Real.sqrt n) <
        ‖(Θ * (isotropicSampleResolvent (W ω) ζ -
          isotropicDetScalar ((p : ℝ) / (n : ℝ)) ζ • 1)).trace‖} ≤
      ENNReal.ofReal (max (2 * M) (2 * M / r) / t) ∧
    P {ω | ∃ ζ ∈ Metric.closedBall c r, t * (frobΘ / Real.sqrt n) <
        ‖(Θ * ((isotropicSampleResolvent (W ω) ζ) ^ 2 -
          isotropicDetScalarDeriv ((p : ℝ) / (n : ℝ)) ζ • 1)).trace‖} ≤
      ENNReal.ofReal (max (2 * M) (2 * M / r) / t) := by
  intro frobΘ
  by_cases hΘ0 : frobΘ = 0
  · have hΘ_eq : Θ = 0 := by open scoped Matrix.Norms.Frobenius in exact norm_eq_zero.mp hΘ0
    have hE : ∀ G : Ω → ℂ → Matrix (Fin p) (Fin p) ℂ,
        {ω | ∃ ζ ∈ Metric.closedBall c r,
          t * (frobΘ / Real.sqrt n) < ‖(Θ * G ω ζ).trace‖} = ∅ :=
      fun G ↦ by ext ω; simp [hΘ0, hΘ_eq]
    rw [hE, hE, measure_empty]; exact ⟨zero_le, zero_le⟩
  have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ hΘ0 <| by
    subst hp0; open scoped Matrix.Norms.Frobenius in
    exact sq_eq_zero_iff.mp (by rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ_pos : 0 < (p : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hp) hn_pos
  have hfrob_pos : 0 < frobΘ := lt_of_le_of_ne
    (by open scoped Matrix.Norms.Frobenius in exact norm_nonneg Θ) (Ne.symm hΘ0)
  let F : Matrix (Fin p) (Fin n) ℝ → ℂ → ℂ := fun Z ζ ↦
    (Θ * (isotropicSampleResolvent Z ζ -
      isotropicDetScalar ((p : ℝ) / (n : ℝ)) ζ • 1)).trace
  let F' : Matrix (Fin p) (Fin n) ℝ → ℂ → ℂ := fun Z ζ ↦
    (Θ * ((isotropicSampleResolvent Z ζ) ^ 2 -
      isotropicDetScalarDeriv ((p : ℝ) / (n : ℝ)) ζ • 1)).trace
  have hhd : ∀ (Z : Matrix (Fin p) (Fin n) ℝ) (z : ℂ), z ∈ Metric.closedBall c (2 * r) →
      HasDerivAt (F Z) (F' Z z) z := fun Z z hz ↦ by
    have hz_slit : z ∈ slitRight := hball_sub hz
    have h1 := hasDerivAt_trace_mul_isotropicSampleResolvent Z Θ hz_slit
    have h2 := (hasDerivAt_isotropicDetScalar hκ_pos hz_slit).mul_const Θ.trace
    have heq : F Z = fun u ↦ (Θ * isotropicSampleResolvent Z u).trace -
        isotropicDetScalar ((p : ℝ) / (n : ℝ)) u * Θ.trace := funext fun u ↦ by
      simp only [F, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul]
    have hd_eq : F' Z z = (Θ * (isotropicSampleResolvent Z z) ^ 2).trace -
        isotropicDetScalarDeriv ((p : ℝ) / (n : ℝ)) z * Θ.trace := by
      simp only [F', Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul]
    rw [heq, hd_eq]; exact h1.sub h2
  have hpt_θ : ∀ θ : ℝ,
      ∫⁻ ω, ENNReal.ofReal ‖F (W ω) (circleMap c (2 * r) θ)‖ ∂P ≤
        ENNReal.ofReal (M * frobΘ / Real.sqrt n) := fun θ ↦ by
    have hθ_ball : circleMap c (2 * r) θ ∈ Metric.closedBall c (2 * r) :=
      Metric.sphere_subset_closedBall (circleMap_mem_sphere c (by positivity) θ)
    have hθ_slit : circleMap c (2 * r) θ ∈ slitRight := hball_sub hθ_ball
    have hInt : Integrable (fun ω ↦ ‖F (W ω) (circleMap c (2 * r) θ)‖) P := by
      have h1 := integrable_trace_mul_isotropicSampleResolvent hW.1.aemeasurable Θ hθ_slit
      exact ((h1.sub (integrable_const
        (isotropicDetScalar ((p : ℝ) / (n : ℝ)) (circleMap c (2 * r) θ) * Θ.trace))).congr
        (.of_forall fun ω ↦ by
          simp only [F, Pi.sub_apply, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
            Matrix.mul_one, Matrix.trace_smul, smul_eq_mul])).norm
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ ↦ norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal <|
      (integral_norm_trace_isotropicSampleResolvent_sub_le hn hκ_hi hW Θ hθ_slit).trans ?_
    have hM_θ := hM_ge (circleMap c (2 * r) θ) hθ_ball; gcongr
  obtain ⟨hI_aem, hI_eq, hlint_I⟩ := aemeasurable_and_lintegral_Ioc_le hW.1.aemeasurable
    (continuous_norm_trace_isotropicSampleResolvent_circleMap hp hn hr hball_sub Θ)
    (fun _ _ ↦ norm_nonneg _) (by positivity) hpt_θ
  set I : Ω → ℝ≥0∞ := fun ω ↦
    ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖F (W ω) (circleMap c (2 * r) θ)‖
  have hbranch : ∀ (G : Matrix (Fin p) (Fin n) ℝ → ℂ → ℂ) (a : ℝ), 0 < a →
      (∀ ω, ∀ ζ ∈ Metric.closedBall c r, ‖G (W ω) ζ‖ ≤
        a⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖F (W ω) (circleMap c (2 * r) θ)‖) →
      2 * M / (a / Real.pi) ≤ max (2 * M) (2 * M / r) →
      P {ω | ∃ ζ ∈ Metric.closedBall c r, t * (frobΘ / Real.sqrt n) < ‖G (W ω) ζ‖} ≤
        ENNReal.ofReal (max (2 * M) (2 * M / r) / t) := fun G a ha hcau hmax ↦ by
    set u : ℝ := a * (t * (frobΘ / Real.sqrt n))
    have hu_pos : 0 < u := by positivity
    have hsub : {ω | ∃ ζ ∈ Metric.closedBall c r,
          t * (frobΘ / Real.sqrt n) < ‖G (W ω) ζ‖} ⊆
        {ω | ENNReal.ofReal u ≤ I ω} := fun ω ⟨ζ, hζ, hlt⟩ ↦ by
      rw [Set.mem_ofPred_eq, show I ω = _ from hI_eq ω]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := mul_lt_mul_of_pos_left (hlt.trans_le (hcau ω ζ hζ)) ha
      rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul] at h2
      exact h2.le
    have h1 := (mul_meas_ge_le_lintegral₀ hI_aem (ENNReal.ofReal u)).trans hlint_I
    have h2 : P {ω | ENNReal.ofReal u ≤ I ω} ≤
        ENNReal.ofReal (2 * Real.pi * (M * frobΘ / Real.sqrt n)) / ENNReal.ofReal u :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hu_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    have heq_div : ENNReal.ofReal (2 * Real.pi * (M * frobΘ / Real.sqrt n)) / ENNReal.ofReal u =
        ENNReal.ofReal ((2 * M / (a / Real.pi)) / t) := by
      rw [← ENNReal.ofReal_div_of_pos hu_pos]; congr 1; dsimp only [u]
      have hsq_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [ha.ne', ht.ne', hfrob_pos.ne', hsq_ne, Real.pi_ne_zero]
    exact ((measure_mono hsub).trans (h2.trans_eq heq_div)).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmax ht.le))
  exact ⟨hbranch F Real.pi Real.pi_pos
      (fun ω ζ hζ ↦ (cauchy_closedBall_bounds_of_hasDerivAt hr (hhd (W ω)) ζ hζ).1)
      (by rw [div_self Real.pi_ne_zero, div_one]; exact le_max_left _ _),
    hbranch F' (Real.pi * r) (mul_pos Real.pi_pos hr)
      (fun ω ζ hζ ↦ (cauchy_closedBall_bounds_of_hasDerivAt hr (hhd (W ω)) ζ hζ).2)
      (by rw [mul_div_cancel_left₀ r Real.pi_ne_zero]; exact le_max_right _ _)⟩

/-- Compact-uniform simultaneous tail bound for the isotropic sample-covariance resolvent and its
square under `IsBoundedStandardizedArray`, obtained by Cauchy-integral upgrading on a finite cover
of `K ⊆ slitRight`. -/
theorem exists_const_compact_boundedStandardizedArray_isotropicSampleResolvent_le.{u}
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) (M₄ κ_hi : ℝ) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {p n : ℕ} (hn : 0 < n) {K_bd : ℝ} (hκ_hi : (p : ℝ) / (n : ℝ) ≤ κ_hi)
        {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K_bd M₄)
        (Θ : Matrix (Fin p) (Fin p) ℂ) {t : ℝ} (ht : 0 < t),
        let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
        P {ω | ∃ ζ ∈ K, t * (frobΘ / Real.sqrt n) <
            ‖(Θ * (isotropicSampleResolvent (W ω) ζ -
              isotropicDetScalar ((p : ℝ) / (n : ℝ)) ζ • 1)).trace‖} ≤
          ENNReal.ofReal (C_K / t) ∧
        P {ω | ∃ ζ ∈ K, t * (frobΘ / Real.sqrt n) <
            ‖(Θ * ((isotropicSampleResolvent (W ω) ζ) ^ 2 -
              isotropicDetScalarDeriv ((p : ℝ) / (n : ℝ)) ζ • 1)).trace‖} ≤
          ENNReal.ofReal (C_K / t) := by
  have hrad : ∀ z : K, ∃ r : ℝ,
      0 < r ∧ Metric.closedBall (z : ℂ) (2 * r) ⊆ slitRight := fun z ↦ by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp isOpen_slitRight z.val (hK_sub z.property)
    refine ⟨ρ / 4, by positivity, fun w hw ↦ hsub (Metric.mem_ball.mpr ?_)⟩
    linarith [Metric.mem_closedBall.mp hw]
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K ↦ Metric.ball (z : ℂ) (rad z))
    (fun _ ↦ Metric.isOpen_ball) fun z hz ↦
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad_pos ⟨z, hz⟩)⟩
  have hMz : ∀ z : K, ∃ M : ℝ, 0 ≤ M ∧
      ∀ w ∈ Metric.closedBall (z : ℂ) (2 * rad z),
        isotropicPointwiseConst M₄ κ_hi w ≤ M := fun z ↦ by
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_closedBall (z : ℂ) (2 * rad z)).exists_bound_of_continuousOn
        ((continuousOn_isotropicPointwiseConst M₄ κ_hi).mono (hrad_sub z))
    exact ⟨max M₀ 0, le_max_right _ _, fun w hw ↦
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ w hw)).trans
        (le_max_left _ _)⟩
  choose Mz hMz_nn hMz_ge using hMz
  let Cz : K → ℝ := fun z ↦ max (2 * Mz z) (2 * Mz z / rad z)
  have hCz_nn : ∀ z : K, 0 ≤ Cz z := fun z ↦
    le_trans (mul_nonneg zero_le_two (hMz_nn z)) (le_max_left _ _)
  refine ⟨∑ z ∈ s, Cz z, Finset.sum_nonneg fun z _ ↦ hCz_nn z, ?_⟩
  intro Ω _ P _ p n hn K_bd hκ_hi W hW Θ t ht frobΘ
  have hcov : ∀ G : Ω → ℂ → ℝ,
      (∀ z ∈ s, P {ω | ∃ ζ ∈ Metric.closedBall (z : ℂ) (rad z),
        t * (frobΘ / Real.sqrt n) < G ω ζ} ≤ ENNReal.ofReal (Cz z / t)) →
      P {ω | ∃ ζ ∈ K, t * (frobΘ / Real.sqrt n) < G ω ζ} ≤
        ENNReal.ofReal ((∑ z ∈ s, Cz z) / t) := fun G hG ↦ by
    have hsub : {ω | ∃ ζ ∈ K, t * (frobΘ / Real.sqrt n) < G ω ζ} ⊆
        ⋃ z ∈ s, {ω | ∃ ζ ∈ Metric.closedBall (z : ℂ) (rad z),
          t * (frobΘ / Real.sqrt n) < G ω ζ} := fun ω ⟨ζ, hζ, hlt⟩ ↦ by
      obtain ⟨z, hz_mem, hζ_ball⟩ := Set.mem_iUnion₂.mp (hs hζ)
      exact Set.mem_iUnion₂.mpr ⟨z, hz_mem, ζ, Metric.ball_subset_closedBall hζ_ball, hlt⟩
    refine ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans <|
      (Finset.sum_le_sum hG).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ div_nonneg (hCz_nn z) ht.le, Finset.sum_div]
  exact ⟨hcov _ fun z _ ↦
      (prob_closedBall_bsa_le (hrad_pos z) (hMz_nn z) (hrad_sub z) (hMz_ge z)
        hn hκ_hi hW Θ ht).1,
    hcov _ fun z _ ↦
      (prob_closedBall_bsa_le (hrad_pos z) (hMz_nn z) (hrad_sub z) (hMz_ge z)
        hn hκ_hi hW Θ ht).2⟩

end CauchyUpgrade

/-! ### Section 2: Deterministic Perturbation, `sSup` Bridge, and Eighth-Moment Truncation -/

section PerturbationAndTruncation

private theorem norm_trace_isotropicSampleResolvent_pert_le {p n : ℕ}
    (Z W : Matrix (Fin p) (Fin n) ℝ) (Θ : Matrix (Fin p) (Fin p) ℂ)
    {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
    let dS : ℝ := by open scoped Matrix.Norms.L2Operator in
      exact ‖Matrix.sampleCovariance Z - Matrix.sampleCovariance W‖
    ‖(Θ * (isotropicSampleResolvent Z ζ - isotropicSampleResolvent W ζ)).trace‖ ≤
      Real.sqrt p * (slitDist ζ)⁻¹ ^ 2 * dS * frobΘ ∧
    ‖(Θ * ((isotropicSampleResolvent Z ζ) ^ 2 -
        (isotropicSampleResolvent W ζ) ^ 2)).trace‖ ≤
      2 * Real.sqrt p * (slitDist ζ)⁻¹ ^ 3 * dS * frobΘ := by
  intro frobΘ dS
  open scoped Matrix.Norms.L2Operator in
  set RZ := isotropicSampleResolvent Z ζ; set RW := isotropicSampleResolvent W ζ
  set SZ : Matrix (Fin p) (Fin p) ℂ := ofRealMat (Matrix.sampleCovariance Z)
  set SW : Matrix (Fin p) (Fin p) ℂ := ofRealMat (Matrix.sampleCovariance W)
  have hd_pos : 0 < slitDist ζ := slitDist_pos hζ
  have hdS_nn : 0 ≤ dS := norm_nonneg _
  have hfrob_nn : 0 ≤ frobΘ := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg Θ
  have hRZ_op : ‖RZ‖ ≤ (slitDist ζ)⁻¹ := by
    rw [show RZ = (SZ - ζ • 1)⁻¹ from isotropicSampleResolvent_def Z ζ]
    exact l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight
      (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance Z)) hζ
  have hRW_op : ‖RW‖ ≤ (slitDist ζ)⁻¹ := by
    rw [show RW = (SW - ζ • 1)⁻¹ from isotropicSampleResolvent_def W ζ]
    exact l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight
      (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance W)) hζ
  have huZ : IsUnit (SZ - ζ • 1) := (notMem_spectrum_and_isUnit_of_posSemidef_slitRight
    (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance Z)) hζ).2
  have huW : IsUnit (SW - ζ • 1) := (notMem_spectrum_and_isUnit_of_posSemidef_slitRight
    (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance W)) hζ).2
  have hZ_l : RZ * (SZ - ζ • 1) = 1 := by
    rw [show RZ = (SZ - ζ • 1)⁻¹ from isotropicSampleResolvent_def Z ζ]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huZ)
  have hW_r : (SW - ζ • 1) * RW = 1 := by
    rw [show RW = (SW - ζ • 1)⁻¹ from isotropicSampleResolvent_def W ζ]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huW)
  have hdiff_id : RZ - RW = RZ * (SW - SZ) * RW := by
    rw [show SW - SZ = (SW - ζ • 1) - (SZ - ζ • 1) by abel, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, hW_r, Matrix.mul_one, hZ_l, Matrix.one_mul]
  have hS_op : ‖SW - SZ‖ ≤ dS := by
    rw [show SW - SZ = -(ofRealMat (Matrix.sampleCovariance Z - Matrix.sampleCovariance W)) by
      rw [ofRealMat_sub]; abel, norm_neg]
    exact l2_opNorm_ofRealMat_le _
  have hdiff_op : ‖RZ - RW‖ ≤ (slitDist ζ)⁻¹ ^ 2 * dS := by
    rw [hdiff_id]
    calc ‖RZ * (SW - SZ) * RW‖
        ≤ ‖RZ‖ * ‖SW - SZ‖ * ‖RW‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (slitDist ζ)⁻¹ * dS * (slitDist ζ)⁻¹ := by gcongr
      _ = (slitDist ζ)⁻¹ ^ 2 * dS := by ring
  have hsq_op : ‖RZ ^ 2 - RW ^ 2‖ ≤ 2 * (slitDist ζ)⁻¹ ^ 3 * dS := by
    rw [show RZ ^ 2 - RW ^ 2 = RZ * (RZ - RW) + (RZ - RW) * RW by
      rw [sq, sq, Matrix.mul_sub, Matrix.sub_mul]; abel]
    calc ‖RZ * (RZ - RW) + (RZ - RW) * RW‖
        ≤ ‖RZ‖ * ‖RZ - RW‖ + ‖RZ - RW‖ * ‖RW‖ :=
          (norm_add_le _ _).trans
            (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
      _ ≤ (slitDist ζ)⁻¹ * ((slitDist ζ)⁻¹ ^ 2 * dS) +
            ((slitDist ζ)⁻¹ ^ 2 * dS) * (slitDist ζ)⁻¹ := by gcongr
      _ = 2 * (slitDist ζ)⁻¹ ^ 3 * dS := by ring
  exact ⟨(norm_trace_mul_le_sqrt_card_mul Θ (RZ - RW)).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_op (Real.sqrt_nonneg _))
        hfrob_nn).trans_eq (by ring),
    (norm_trace_mul_le_sqrt_card_mul Θ (RZ ^ 2 - RW ^ 2)).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_op (Real.sqrt_nonneg _))
        hfrob_nn).trans_eq (by ring)⟩

private theorem exists_lt_of_lt_sSup_image {K : Set ℂ} {g : ℂ → ℝ} {A : ℝ}
    (hA : 0 < A) (hlt : A < sSup (g '' K)) : ∃ ζ ∈ K, A < g ζ := by
  have hne : (g '' K).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hlt; linarith
  obtain ⟨y, ⟨ζ, hζ, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨ζ, hζ, hy⟩

private theorem exists_pos_le_slitDist_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ slitRight) : ∃ d_K : ℝ, 0 < d_K ∧ ∀ ζ ∈ K, d_K ≤ slitDist ζ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · obtain ⟨ζ₀, hζ₀, hmin⟩ := hK.exists_isMinOn hne continuous_slitDist.continuousOn
    exact ⟨slitDist ζ₀, slitDist_pos (hK_sub hζ₀), fun ζ hζ ↦ hmin hζ⟩

private theorem abs_pow_eight_eq' (x : ℝ) : |x| ^ 8 = x ^ 8 := by
  calc |x| ^ 8 = (|x| ^ 2) ^ 4 := by ring
    _ = (x ^ 2) ^ 4 := by rw [sq_abs]
    _ = x ^ 8 := by ring

private theorem integrable_pow_le_eight' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_aem : AEMeasurable X P)
    (hX8 : Integrable (fun ω ↦ X ω ^ 8) P) (m : ℕ) (hm : m ≤ 8) :
    Integrable (fun ω ↦ X ω ^ m) P := by
  refine (hX8.add (integrable_const 1)).mono' (hX_aem.pow_const m).aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]; change |X ω| ^ m ≤ X ω ^ 8 + 1
  rcases le_or_gt |X ω| 1 with h1 | h1
  · linarith [pow_le_one₀ (abs_nonneg (X ω)) h1 (n := m),
      show (0 : ℝ) ≤ X ω ^ 8 by positivity]
  · have hle := pow_le_pow_right₀ h1.le hm; rw [abs_pow_eight_eq'] at hle; linarith

private theorem measure_abs_gt_le_of_pow_eight' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX8 : Integrable (fun ω ↦ X ω ^ 8) P)
    {M₈ R : ℝ} (hR : 0 < R) (hM₈ : ∫ ω, X ω ^ 8 ∂P ≤ M₈) :
    P {ω | R < |X ω|} ≤ ENNReal.ofReal (M₈ / R ^ 8) := by
  have hsub : {ω | R < |X ω|} ⊆ {ω | R ^ 8 ≤ X ω ^ 8} := fun ω hω ↦ by
    simpa [abs_pow_eight_eq'] using pow_le_pow_left₀ hR.le (le_of_lt hω) 8
  have hreal : P.real {ω | R ^ 8 ≤ X ω ^ 8} ≤ M₈ / R ^ 8 :=
    (le_div_iff₀' (pow_pos hR 8)).mpr <|
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ by positivity) hX8
        (R ^ 8)).trans hM₈
  exact ((measure_mono hsub).trans_eq (ENNReal.ofReal_toReal (measure_ne_top P _)).symm).trans
    (ENNReal.ofReal_le_ofReal hreal)

private theorem exists_trunc_bsa_uniform_m4 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} {M₈ : ℝ}
    (hn : 2 ≤ n) (hM₈ : 0 ≤ M₈)
    (hdef : M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 ≤ (1 : ℝ) / 4)
    (hμ1 : M₈ / (n : ℝ) ^ 2 ≤ 1) {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    (hZ_aem : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0)
    (hZ_var : ∀ i j, ∫ ω, (Z ω i j) ^ 2 ∂P = 1)
    (hZ_int8 : ∀ i j, Integrable (fun ω ↦ (Z ω i j) ^ 8) P)
    (hZ_m8 : ∀ i j, ∫ ω, (Z ω i j) ^ 8 ∂P ≤ M₈) :
    let R : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    ∃ W : Ω → Matrix (Fin p) (Fin n) ℝ,
      IsBoundedStandardizedArray W P (4 * R) (256 * (1 + M₈)) ∧
      ∀ ω, (∀ i j, |Z ω i j| ≤ R) →
        ∀ i j, |Z ω i j - W ω i j| ≤ (4 * M₈ + 2 * M₈ ^ 2) * R / (n : ℝ) ^ 2 := by
  dsimp only; set R : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hR1 : 1 ≤ R := Real.one_le_rpow hn1 (by positivity)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR3 : R ^ 3 = (n : ℝ) := by
    dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  have hR6 : R ^ 6 = (n : ℝ) ^ 2 := by rw [show R ^ 6 = (R ^ 3) ^ 2 by ring, hR3]
  have hR7_ge : (n : ℝ) ^ 2 ≤ R ^ 7 := by
    calc (n : ℝ) ^ 2 = R ^ 6 * 1 := by rw [hR6, mul_one]
      _ ≤ R ^ 6 * R := by gcongr
      _ = R ^ 7 := by ring
  let trFun (R₀ μ₀ σ₀ x : ℝ) : ℝ := ((if |x| ≤ R₀ then x else 0) - μ₀) / σ₀
  have htr_meas (R₀ μ₀ σ₀ : ℝ) : Measurable (trFun R₀ μ₀ σ₀) :=
    ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).sub measurable_const).div_const σ₀
  let T (i : Fin p) (j : Fin n) (ω : Ω) : ℝ := if |Z ω i j| ≤ R then Z ω i j else 0
  let μ (i : Fin p) (j : Fin n) : ℝ := ∫ ω, T i j ω ∂P
  let v (i : Fin p) (j : Fin n) : ℝ := ∫ ω, (T i j ω - μ i j) ^ 2 ∂P
  let σ (i : Fin p) (j : Fin n) : ℝ := Real.sqrt (v i j)
  let W (ω : Ω) : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun i j ↦ trFun R (μ i j) (σ i j) (Z ω i j)
  have hT_meas : ∀ i j, AEMeasurable (T i j) P := fun i j ↦
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).comp_aemeasurable (hZ_aem i j)
  have hT_le : ∀ ω i j, |T i j ω| ≤ R := fun ω i j ↦ by
    dsimp only [T]; split_ifs with h
    · exact h
    · rw [abs_zero]; exact hR_pos.le
  have hT_int : ∀ i j, Integrable (T i j) P := fun i j ↦
    (integrable_const R).mono' (hT_meas i j).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hT_le ω i j)
  have hT_sq_int : ∀ i j, Integrable (fun ω ↦ T i j ω ^ 2) P := fun i j ↦
    (integrable_const (R ^ 2)).mono' ((hT_meas i j).pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hT_le ω i j) 2)
  have hμ_n2 : ∀ i j, |μ i j| ≤ M₈ / (n : ℝ) ^ 2 := fun i j ↦ by
    have hX1 : Integrable (fun ω ↦ Z ω i j) P := by
      simpa using integrable_pow_le_eight' (hZ_aem i j) (hZ_int8 i j) 1 (by norm_num)
    have htail_int : Integrable (fun ω ↦ if |Z ω i j| ≤ R then 0 else Z ω i j) P :=
      (hX1.sub (hT_int i j)).congr (ae_of_all P fun ω ↦ by
        dsimp only [Pi.sub_apply, T]; split_ifs <;> ring)
    have hsum0 : μ i j + ∫ ω, (if |Z ω i j| ≤ R then 0 else Z ω i j) ∂P = 0 := by
      rw [show μ i j = ∫ ω, T i j ω ∂P from rfl, ← integral_add (hT_int i j) htail_int]
      simpa [T, show ∀ ω, (if |Z ω i j| ≤ R then Z ω i j else 0) +
          (if |Z ω i j| ≤ R then 0 else Z ω i j) = Z ω i j from
          fun ω ↦ by split_ifs <;> ring] using hZ_mean i j
    have hpw : ∀ ω, |(if |Z ω i j| ≤ R then 0 else Z ω i j)| ≤ Z ω i j ^ 8 / R ^ 7 := fun ω ↦ by
      split_ifs with h
      · rw [abs_zero]; positivity
      · push Not at h; rw [le_div_iff₀ (pow_pos hR_pos 7)]
        have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le h.le 7)
          (abs_nonneg (Z ω i j))
        rwa [← pow_succ', abs_pow_eight_eq'] at h1
    have hneg : μ i j = -(∫ ω, (if |Z ω i j| ≤ R then 0 else Z ω i j) ∂P) := by linarith
    rw [hneg, abs_neg]
    exact ((abs_integral_le_integral_abs.trans
      (integral_mono htail_int.abs ((hZ_int8 i j).div_const _) hpw)).trans (by
        rw [integral_div]; exact div_le_div_of_nonneg_right (hZ_m8 i j) (by positivity))).trans
      (div_le_div_of_nonneg_left hM₈ (sq_pos_of_pos hnpos) hR7_ge)
  have hv_def : ∀ i j,
      0 ≤ 1 - v i j ∧ 1 - v i j ≤ M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 := fun i j ↦ by
    have hv_eq : v i j = (∫ ω, T i j ω ^ 2 ∂P) - (μ i j) ^ 2 := by
      dsimp only [v]
      rw [show (fun ω ↦ (T i j ω - μ i j) ^ 2) = fun ω ↦
            (T i j ω ^ 2 - 2 * μ i j * T i j ω) + (μ i j) ^ 2 from funext fun _ ↦ by ring,
        integral_add (f := fun ω ↦ T i j ω ^ 2 - 2 * μ i j * T i j ω)
          ((hT_sq_int i j).sub ((hT_int i j).const_mul _)) (integrable_const _),
        integral_sub (hT_sq_int i j) ((hT_int i j).const_mul _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      change (∫ ω, T i j ω ^ 2 ∂P) - 2 * μ i j * μ i j + (μ i j) ^ 2 = _; ring
    have hX2_int := integrable_pow_le_eight' (hZ_aem i j) (hZ_int8 i j) 2 (by norm_num)
    have hdiff : 1 - ∫ ω, T i j ω ^ 2 ∂P =
        ∫ ω, (if |Z ω i j| ≤ R then 0 else Z ω i j ^ 2) ∂P := by
      rw [← hZ_var i j, ← integral_sub hX2_int (hT_sq_int i j)]
      exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only [T]; split_ifs <;> ring)
    have hsq_nn : 0 ≤ 1 - ∫ ω, T i j ω ^ 2 ∂P :=
      hdiff ▸ integral_nonneg fun ω ↦ by split_ifs <;> positivity
    have hsq_le : 1 - ∫ ω, T i j ω ^ 2 ∂P ≤ M₈ / (n : ℝ) ^ 2 := by
      rw [hdiff, ← hR6]
      have hpw : ∀ ω, (if |Z ω i j| ≤ R then (0 : ℝ) else Z ω i j ^ 2) ≤
          Z ω i j ^ 8 / R ^ 6 := fun ω ↦ by
        split_ifs with h
        · positivity
        · push Not at h; rw [le_div_iff₀ (pow_pos hR_pos 6), ← sq_abs (Z ω i j)]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le h.le 6)
            (sq_nonneg _)).trans_eq (by rw [← pow_add, abs_pow_eight_eq'])
      exact (integral_mono ((hX2_int.sub (hT_sq_int i j)).congr (ae_of_all P fun ω ↦ by
          dsimp only [Pi.sub_apply, T]; split_ifs <;> ring)) ((hZ_int8 i j).div_const _) hpw).trans
        (by rw [integral_div]; exact div_le_div_of_nonneg_right (hZ_m8 i j) (by positivity))
    have hμ_sq : (μ i j) ^ 2 ≤ (M₈ / (n : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμ_n2 i j) 2
    rw [hv_eq]; exact ⟨by nlinarith [sq_nonneg (μ i j)], by linarith⟩
  have hv_ge : ∀ i j, (3 : ℝ) / 4 ≤ v i j := fun i j ↦ by linarith [(hv_def i j).2]
  have hσ_ge : ∀ i j, (1 : ℝ) / 2 ≤ σ i j := fun i j ↦
    (show (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num).trans (Real.sqrt_le_sqrt (hv_ge i j))
  have hσ_le : ∀ i j, σ i j ≤ 1 := fun i j ↦ Real.sqrt_le_one.mpr (by linarith [(hv_def i j).1])
  have hσ_pos : ∀ i j, 0 < σ i j := fun i j ↦ by linarith [hσ_ge i j]
  have hW_apply : ∀ ω i j, W ω i j = (T i j ω - μ i j) / σ i j := fun _ _ _ ↦ rfl
  have hW_bdd : ∀ ω i j, |W ω i j| ≤ 4 * R := fun ω i j ↦ by
    rw [hW_apply, abs_div, abs_of_pos (hσ_pos i j), div_le_iff₀ (hσ_pos i j)]
    have hsub : |T i j ω - μ i j| ≤ 2 * R := (abs_sub (T i j ω) (μ i j)).trans
      (by linarith [hT_le ω i j, (hμ_n2 i j).trans (hμ1.trans hR1)])
    nlinarith [hσ_ge i j]
  have hW_aem : ∀ i j, AEMeasurable (fun ω ↦ W ω i j) P := fun i j ↦
    (htr_meas _ _ _).comp_aemeasurable (hZ_aem i j)
  have hW_int : ∀ i j, Integrable (fun ω ↦ W ω i j) P := fun i j ↦
    (integrable_const (4 * R)).mono' (hW_aem i j).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bdd ω i j)
  have hpow4_abs : ∀ x : ℝ, x ^ 4 = |x| ^ 4 := fun x ↦ by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |x| ^ 4 := by ring
  have hW_int4 : ∀ i j, Integrable (fun ω ↦ (W ω i j) ^ 4) P := fun i j ↦
    (integrable_const ((4 * R) ^ 4)).mono' ((hW_aem i j).pow_const 4).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd ω i j) 4)
  refine ⟨W, ⟨(isStandardizedFourthMomentMatrix_iff _ _ _).mpr
    ⟨hZ_indep.comp (fun ij ↦ trFun R (μ ij.1 ij.2) (σ ij.1 ij.2)) (fun _ ↦ htr_meas _ _ _),
      hW_int, fun i j ↦ ?_, fun i j ↦ ?_, hW_int4, fun i j ↦ ?_⟩, hW_bdd⟩, fun ω hgood i j ↦ ?_⟩
  · simp_rw [hW_apply]
    rw [integral_div, integral_sub (hT_int i j) (integrable_const _), integral_const, probReal_univ,
      one_smul]; change (μ i j - μ i j) / σ i j = 0; simp
  · simp_rw [hW_apply, div_pow]
    rw [integral_div, Real.sq_sqrt (by linarith [hv_ge i j])]
    exact div_self (by linarith [hv_ge i j])
  · have hpt4 : ∀ ω, (W ω i j) ^ 4 ≤ 128 * (Z ω i j) ^ 8 + 256 := fun ω ↦ by
      rw [hW_apply, div_pow]
      have hσ4 : (1 : ℝ) / 16 ≤ (σ i j) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (hσ_ge i j) 4
        norm_num at this; exact this
      have hμ4 : (μ i j) ^ 4 ≤ 1 := by
        rw [hpow4_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) ((hμ_n2 i j).trans hμ1) 4).trans_eq (one_pow 4)
      have hT4 : (T i j ω) ^ 4 ≤ (Z ω i j) ^ 4 := by
        dsimp only [T]; split_ifs
        · exact le_rfl
        · rw [zero_pow (by norm_num)]; positivity
      have hZ4 : (Z ω i j) ^ 4 ≤ (Z ω i j) ^ 8 + 1 := by
        nlinarith [sq_nonneg ((Z ω i j) ^ 4 - 1), show (0 : ℝ) ≤ (Z ω i j) ^ 4 by positivity]
      have hsub4 : (T i j ω - μ i j) ^ 4 ≤ 8 * (T i j ω) ^ 4 + 8 * (μ i j) ^ 4 := by
        have h1 : (T i j ω - μ i j) ^ 2 ≤ 2 * (T i j ω) ^ 2 + 2 * (μ i j) ^ 2 := by
          nlinarith [sq_nonneg (T i j ω + μ i j)]
        have h2 : (T i j ω - μ i j) ^ 4 ≤ (2 * (T i j ω) ^ 2 + 2 * (μ i j) ^ 2) ^ 2 := by
          rw [show (T i j ω - μ i j) ^ 4 = ((T i j ω - μ i j) ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (sq_nonneg _) h1 2
        nlinarith [sq_nonneg ((T i j ω) ^ 2 - (μ i j) ^ 2)]
      rw [div_le_iff₀ (pow_pos (hσ_pos i j) 4)]
      have hnum : (T i j ω - μ i j) ^ 4 ≤ 8 * (Z ω i j) ^ 8 + 16 := by linarith
      have hnn : 0 ≤ 128 * (Z ω i j) ^ 8 + 256 := by positivity
      nlinarith
    have hint_rhs : Integrable (fun ω ↦ 128 * (Z ω i j) ^ 8 + 256) P :=
      ((hZ_int8 i j).const_mul 128).add (integrable_const 256)
    refine (integral_mono (hW_int4 i j) hint_rhs hpt4).trans ?_
    rw [integral_add ((hZ_int8 i j).const_mul 128) (integrable_const 256), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    linarith [hZ_m8 i j]
  · have hZ_le := hgood i j
    have hdiff_eq : Z ω i j - W ω i j = ((σ i j - 1) / σ i j) * Z ω i j + μ i j / σ i j := by
      rw [hW_apply]; dsimp only [T]; rw [ite_eq_left hZ_le]; field_simp [(hσ_pos i j).ne']; ring
    have h1σ : 1 - σ i j ≤ M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 := by
      have : (σ i j) ^ 2 = v i j := Real.sq_sqrt (by linarith [hv_ge i j])
      nlinarith [hσ_le i j, hσ_pos i j, (hv_def i j).2]
    have hMn_nn : 0 ≤ M₈ / (n : ℝ) ^ 2 := div_nonneg hM₈ (sq_nonneg _)
    have hterm1 : |((σ i j - 1) / σ i j) * Z ω i j| ≤
        2 * (M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2) * R := by
      rw [abs_mul, abs_div, abs_of_pos (hσ_pos i j), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hσ_le i j))]
      have hdiv : (1 - σ i j) / σ i j ≤ 2 * (M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2) := by
        rw [div_le_iff₀ (hσ_pos i j)]
        have : 0 ≤ M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 := by positivity
        nlinarith [hσ_ge i j]
      exact mul_le_mul hdiv hZ_le (abs_nonneg _) (by positivity)
    have hterm2 : |μ i j / σ i j| ≤ 2 * (M₈ / (n : ℝ) ^ 2) := by
      rw [abs_div, abs_of_pos (hσ_pos i j), div_le_iff₀ (hσ_pos i j)]
      nlinarith [hμ_n2 i j, hσ_ge i j, hMn_nn]
    have hsq_le : (M₈ / (n : ℝ) ^ 2) ^ 2 ≤ M₈ ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_pow]; have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hn1]
      exact div_le_div_of_nonneg_left (sq_nonneg M₈) (sq_pos_of_pos hnpos) (by nlinarith)
    have hμ_R : 2 * (M₈ / (n : ℝ) ^ 2) ≤ 2 * M₈ * R / (n : ℝ) ^ 2 := by
      rw [show 2 * (M₈ / (n : ℝ) ^ 2) = 2 * M₈ * 1 / (n : ℝ) ^ 2 by ring]; gcongr
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
    have hsum_le : 2 * (M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2) * R ≤
        2 * (M₈ / (n : ℝ) ^ 2 + M₈ ^ 2 / (n : ℝ) ^ 2) * R := by gcongr
    linarith [show 2 * (M₈ / (n : ℝ) ^ 2 + M₈ ^ 2 / (n : ℝ) ^ 2) * R +
        2 * M₈ * R / (n : ℝ) ^ 2 = (4 * M₈ + 2 * M₈ ^ 2) * R / (n : ℝ) ^ 2 by ring]

private theorem isBoundedStandardizedArray_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {f : Ω' → Ω} (hf : MeasurePreserving f P' P)
    {p n : ℕ} {W : Ω → Matrix (Fin p) (Fin n) ℝ} {K M₄ : ℝ}
    (hW : IsBoundedStandardizedArray W P K M₄) :
    IsBoundedStandardizedArray (fun ω' ↦ W (f ω')) P' K M₄ := by
  obtain ⟨hstd, hbdd⟩ := hW
  have hint_eq : ∀ u : Ω → ℝ, AEStronglyMeasurable u P → ∫ ω', u (f ω') ∂P' = ∫ x, u x ∂P :=
    fun u hu ↦ (MeasureTheory.integral_map hf.aemeasurable (by rwa [hf.map_eq])).symm.trans
      (by rw [hf.map_eq])
  refine ⟨(isStandardizedFourthMomentMatrix_iff _ _ _).mpr ⟨?_, fun a b ↦ ?_, fun a b ↦ ?_,
    fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩, fun ω' a b ↦ hbdd (f ω') a b⟩
  · let g : Fin p × Fin n → Ω → ℝ := fun ij ↦
      (hstd.aemeasurable_entry ij.1 ij.2).mk (fun u ↦ W u ij.1 ij.2)
    have hg_meas : ∀ ij, Measurable (g ij) := fun ij ↦
      (hstd.aemeasurable_entry ij.1 ij.2).measurable_mk
    have hmk : ∀ ij, (fun u ↦ W u ij.1 ij.2) =ᵐ[P] g ij := fun ij ↦
      (hstd.aemeasurable_entry ij.1 ij.2).ae_eq_mk
    have hind_mk : iIndepFun (fun ij ↦ g ij ∘ f) P' := by
      rw [iIndepFun_iff_map_fun_eq_pi_map fun ij ↦ ((hg_meas ij).comp hf.measurable).aemeasurable]
      have hlhs : P'.map (fun ω' ij ↦ g ij (f ω')) = P.map (fun u ij ↦ g ij u) := by
        rw [← hf.map_eq, Measure.map_map (.of_eval hg_meas) hf.measurable]; rfl
      change P'.map (fun ω' ij ↦ g ij (f ω')) = _
      rw [hlhs, (hstd.iIndepFun.congr hmk).map_fun_eq_pi_map fun ij ↦ (hg_meas ij).aemeasurable]
      congr 1; funext ij; rw [← hf.map_eq, Measure.map_map (hg_meas ij) hf.measurable]
    exact hind_mk.congr fun ij ↦ (hf.quasiMeasurePreserving.ae_eq_comp (hmk ij)).symm
  · exact hf.integrable_comp_of_integrable (hstd.integrable_entry a b)
  · exact (hint_eq _ (hstd.integrable_entry a b).aestronglyMeasurable).trans
      (hstd.integral_entry a b)
  · exact (hint_eq _ ((hstd.aemeasurable_entry a b).pow_const 2).aestronglyMeasurable).trans
      (hstd.integral_sq_entry a b)
  · exact hf.integrable_comp_of_integrable (hstd.integrable_pow_four_entry a b)
  · exact (hint_eq _ (hstd.integrable_pow_four_entry a b).aestronglyMeasurable).trans_le
      (hstd.integral_pow_four_entry_le a b)

end PerturbationAndTruncation

/-! ### Section 3: Asymptotic Uniform Deterministic Equivalents for Eighth-Moment Arrays -/

section AsymptoticEquivalents

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]

private theorem eventually_prob_exists_both_isotropicSampleResolvent_sub_finite_gt_le
    {p m : ℕ → ℕ} {κ M₈ : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ᶠ k in atTop,
      let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖
      P k {ω | ∃ ζ ∈ K, M * (frobΘ / Real.sqrt (m k)) <
        ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖} ≤ ENNReal.ofReal ε ∧
      P k {ω | ∃ ζ ∈ K, M * (frobΘ / Real.sqrt (m k)) <
        ‖(Θ k * ((isotropicSampleResolvent (Z k ω) ζ) ^ 2 -
          isotropicDetScalarDeriv ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖} ≤ ENNReal.ofReal ε := by
  obtain ⟨C_K, hCK_nn, hCK_bd⟩ :=
    exists_const_compact_boundedStandardizedArray_isotropicSampleResolvent_le hK hK_sub
      (256 * (1 + M₈)) (κ + 1)
  obtain ⟨d_K, hdK_pos, hdK_le⟩ := exists_pos_le_slitDist_on_compact hK hK_sub
  set M : ℝ := max (4 * C_K / ε) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM2_pos : 0 < M / 2 := by positivity
  refine ⟨M, hM_pos, ?_⟩
  set C₀ : ℝ := 4 * M₈ + 2 * M₈ ^ 2; set B_op : ℝ := 2 * Real.sqrt (32 * (2 + κ)) + 1
  have hm_real : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hev_rpow : ∀ (u : ℕ → ℝ) (L α b : ℝ), Tendsto u atTop (𝓝 L) → 0 < α → 0 < b →
      ∀ᶠ k in atTop, u k / (m k : ℝ) ^ α ≤ b := fun u _ α b hu hα hb ↦
    ((hu.div_atTop ((tendsto_rpow_atTop hα).comp hm_real)).eventually (gt_mem_nhds hb)).mono
      fun _ h ↦ h.le
  have hM_div : Tendsto (fun k ↦ M₈ / (m k : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hm_real)
  have hdef_ev : ∀ᶠ k in atTop, M₈ / (m k : ℝ) ^ 2 + (M₈ / (m k : ℝ) ^ 2) ^ 2 ≤ (1 : ℝ) / 4 :=
    ((by simpa using hM_div.add (hM_div.pow 2) :
      Tendsto (fun k ↦ M₈ / (m k : ℝ) ^ 2 + (M₈ / (m k : ℝ) ^ 2) ^ 2) atTop
        (𝓝 0)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  have hμ_ev : ∀ᶠ k in atTop, M₈ / (m k : ℝ) ^ 2 ≤ 1 :=
    (hM_div.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hbad_ev := hev_rpow (fun k ↦ (p k : ℝ) / (m k : ℝ) * M₈) (κ * M₈) (2 / 3) (ε / 4)
    (hp.mul_const M₈) (by positivity) (by positivity)
  have hm2_ev : ∀ᶠ k in atTop, 2 ≤ m k := hm.eventually (eventually_ge_atTop 2)
  have hratio_ev : ∀ᶠ k in atTop, (p k : ℝ) / (m k : ℝ) ≤ κ + 1 :=
    (hp.eventually (gt_mem_nhds (by linarith : κ < κ + 1))).mono fun _ h ↦ h.le
  have hp_pos_ev : ∀ᶠ k in atTop, 0 < p k := by
    filter_upwards [hm2_ev, hp.eventually (lt_mem_nhds hκ)] with k _ hpk
    by_contra hp0; rw [show p k = 0 by omega, Nat.cast_zero, zero_div] at hpk; exact lt_irrefl 0 hpk
  have hD1_ev := hev_rpow (fun _ ↦ Real.sqrt (κ + 1) * C₀) _ (7 / 6) 1
    tendsto_const_nhds (by positivity) zero_lt_one
  set coeff_p : ℝ := max (d_K⁻¹ ^ 2) (2 * d_K⁻¹ ^ 3) * (κ + 1) * B_op * C₀
  have hpert_ev := hev_rpow (fun _ ↦ coeff_p) _ (1 / 6) (M / 2)
    tendsto_const_nhds (by positivity) hM2_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm2_ev.and (hdef_ev.and (hμ_ev.and hp_pos_ev)))
  have hex_W : ∀ j : ℕ,
      ∃ W : Ω (j + N₀) → Matrix (Fin (p (j + N₀))) (Fin (m (j + N₀))) ℝ,
        IsBoundedStandardizedArray W (P (j + N₀))
          (4 * (m (j + N₀) : ℝ) ^ ((1 : ℝ) / 3)) (256 * (1 + M₈)) ∧
        ∀ ω, (∀ a b, |Z (j + N₀) ω a b| ≤ (m (j + N₀) : ℝ) ^ ((1 : ℝ) / 3)) →
          ∀ a b, |Z (j + N₀) ω a b - W ω a b| ≤
            C₀ * (m (j + N₀) : ℝ) ^ ((1 : ℝ) / 3) / (m (j + N₀) : ℝ) ^ 2 := fun j ↦ by
    obtain ⟨hm2, hdef, hμ, _⟩ := hN₀ (j + N₀) (Nat.le_add_left N₀ j)
    exact exists_trunc_bsa_uniform_m4 hm2 hM₈ hdef hμ (hZ_indep _) (hZ_aem _) (hZ_mean _)
      (hZ_var _) (hZ_int8 _) (hZ_m8 _)
  choose W_seq hW_seq_bsa hW_seq_diff using hex_W
  have hS_mp : IsMarchenkoPasturSchedule (fun j ↦ p (j + N₀)) (fun j ↦ m (j + N₀)) κ :=
    (isMarchenkoPasturSchedule_iff _ _ _).mpr
      ⟨fun j ↦ (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).2.2.2,
        fun j ↦ by have := (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).1; omega,
        hm.comp (tendsto_add_atTop_nat N₀), hκ, hp.comp (tendsto_add_atTop_nat N₀)⟩
  have hop_tendsto := tendsto_measure_l2_opNorm_sampleCovariance_gt
    (P := Measure.infinitePi P) hS_mp
    (W := fun j (ω : ∀ k, Ω k) ↦ W_seq j (ω (j + N₀))) fun j ↦
      isBoundedStandardizedArray_comp_measurePreserving
        (measurePreserving_eval_infinitePi P (j + N₀)) (hW_seq_bsa j)
  have hop_seq_ev : ∀ᶠ j in atTop, P (j + N₀) {ω | 32 * (2 + κ) <
      (by open scoped Matrix.Norms.L2Operator in
        exact ‖Matrix.sampleCovariance (W_seq j ω)‖)} ≤ ENNReal.ofReal (ε / 4) := by
    refine (hop_tendsto.eventually (gt_mem_nhds
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4)))).mono fun j hj ↦ ?_
    open scoped Matrix.Norms.L2Operator in
    have hcont_op : Continuous (fun M : Matrix (Fin (p (j + N₀))) (Fin (m (j + N₀))) ℝ ↦
        ‖Matrix.sampleCovariance M‖) := continuous_norm.comp <|
      continuous_pi fun a ↦ continuous_pi fun b ↦ by
        simp only [Matrix.sampleCovariance_apply, star_trivial]
        exact continuous_const.mul (continuous_finsetSum _ fun l _ ↦
          Continuous.mul (f := fun M : Matrix (Fin (p (j + N₀))) (Fin (m (j + N₀))) ℝ ↦ M a l)
            (g := fun M ↦ M b l) ((continuous_apply l).comp (continuous_apply a))
            ((continuous_apply l).comp (continuous_apply b)))
    have hnull : NullMeasurableSet {ω | 32 * (2 + κ) < ‖Matrix.sampleCovariance (W_seq j ω)‖}
        (P (j + N₀)) :=
      (hcont_op.measurable.comp_aemeasurable (hW_seq_bsa j).1.aemeasurable).nullMeasurable
        measurableSet_Ioi
    exact ((measurePreserving_eval_infinitePi P (j + N₀)).measure_preimage hnull ▸ hj).le
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hop_seq_ev
  filter_upwards [eventually_ge_atTop (J₀ + N₀), hratio_ev, hbad_ev, hD1_ev, hpert_ev]
    with k hk_ge hrat hbad_le hD1 hpert
  obtain ⟨j, rfl⟩ : ∃ j, k = j + N₀ := ⟨k - N₀, (Nat.sub_add_cancel (by omega)).symm⟩
  intro frobΘ; set k := j + N₀
  have hm_pos : 0 < m k := by have := (hN₀ k (Nat.le_add_left N₀ j)).1; omega
  have hmpos : (0 : ℝ) < m k := Nat.cast_pos.mpr hm_pos
  have hfrob_nn : 0 ≤ frobΘ := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg (Θ k)
  set R : ℝ := (m k : ℝ) ^ ((1 : ℝ) / 3); have hR_pos : 0 < R := Real.rpow_pos_of_pos hmpos _
  have hR3 : R ^ 3 = (m k : ℝ) := by
    dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]; norm_num
  have hR2 : R ^ 2 = (m k : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]; norm_num
  have hR8 : R ^ 8 = (m k : ℝ) ^ 2 * (m k : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show R ^ 8 = (R ^ 3) ^ 2 * R ^ 2 by ring, hR3, hR2]
  set W := W_seq j
  have hW_bsa : IsBoundedStandardizedArray W (P k) (4 * R) (256 * (1 + M₈)) := hW_seq_bsa j
  have hW_diff : ∀ ω, (∀ a b, |Z k ω a b| ≤ R) →
      ∀ a b, |Z k ω a b - W ω a b| ≤ C₀ * R / (m k : ℝ) ^ 2 := hW_seq_diff j
  have hBigOp_le : P k {ω | 32 * (2 + κ) <
      (by open scoped Matrix.Norms.L2Operator in exact ‖Matrix.sampleCovariance (W ω)‖)} ≤
      ENNReal.ofReal (ε / 4) := hJ₀ j (by omega)
  set Bad : Set (Ω k) := ⋃ ij : Fin (p k) × Fin (m k), {ω | R < |Z k ω ij.1 ij.2|}
  set BigOp : Set (Ω k) := {ω | 32 * (2 + κ) <
    (by open scoped Matrix.Norms.L2Operator in exact ‖Matrix.sampleCovariance (W ω)‖)}
  have hBad_le : P k Bad ≤ ENNReal.ofReal (ε / 4) := by
    refine ((measure_iUnion_fintype_le (P k) _).trans ?_).trans (ENNReal.ofReal_le_ofReal hbad_le)
    calc ∑ ij : Fin (p k) × Fin (m k), P k {ω | R < |Z k ω ij.1 ij.2|}
        ≤ ∑ _ij : Fin (p k) × Fin (m k), ENNReal.ofReal (M₈ / R ^ 8) :=
          Finset.sum_le_sum fun ij _ ↦
            measure_abs_gt_le_of_pow_eight' (hZ_int8 k ij.1 ij.2) hR_pos (hZ_m8 k ij.1 ij.2)
      _ = ENNReal.ofReal ((p k : ℝ) * (m k : ℝ) * (M₈ / R ^ 8)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          rw [← ENNReal.ofReal_natCast (p k), ← ENNReal.ofReal_natCast (m k),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((p k : ℝ) / (m k : ℝ) * M₈ / (m k : ℝ) ^ ((2 : ℝ) / 3)) := by
          congr 1; rw [hR8]
          have h23 : (m k : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hmpos _).ne'
          field_simp [hmpos.ne', h23]
  have hGood_pert : ∀ ω, ω ∉ Bad → ω ∉ BigOp → ∀ ζ ∈ K,
      ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicSampleResolvent (W ω) ζ)).trace‖ ≤ (M / 2) * (frobΘ / Real.sqrt (m k)) ∧
      ‖(Θ k * ((isotropicSampleResolvent (Z k ω) ζ) ^ 2 -
          (isotropicSampleResolvent (W ω) ζ) ^ 2)).trace‖ ≤
        (M / 2) * (frobΘ / Real.sqrt (m k)) := by
    intro ω hnotBad hnotBig ζ hζ
    open scoped Matrix.Norms.L2Operator in
    simp only [Bad, BigOp, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnotBad hnotBig
    have hD_le : ‖(Real.sqrt (m k) : ℝ)⁻¹ • (Z k ω - W ω)‖ ≤
        Real.sqrt (κ + 1) * C₀ / (m k : ℝ) ^ ((7 : ℝ) / 6) := by
      have hsq : ∑ i : Fin (p k), ∑ j : Fin (m k),
            (((Real.sqrt (m k) : ℝ)⁻¹ • (Z k ω - W ω)) i j) ^ 2 ≤
          (Real.sqrt (κ + 1) * C₀ / (m k : ℝ) ^ ((7 : ℝ) / 6)) ^ 2 := by
        have h76 : ((m k : ℝ) ^ ((7 : ℝ) / 6)) ^ 2 = (m k : ℝ) ^ 3 / R ^ 2 := by
          have h1 : ((m k : ℝ) ^ ((7 : ℝ) / 6)) ^ 2 = (m k : ℝ) ^ ((7 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]; norm_num
          rw [h1, hR2, eq_div_iff (Real.rpow_pos_of_pos hmpos _).ne', ← Real.rpow_add hmpos,
            show (7 : ℝ) / 3 + 2 / 3 = (3 : ℕ) by norm_num, Real.rpow_natCast]
        calc ∑ i : Fin (p k), ∑ j : Fin (m k),
              (((Real.sqrt (m k) : ℝ)⁻¹ • (Z k ω - W ω)) i j) ^ 2
            = (m k : ℝ)⁻¹ * ∑ i : Fin (p k), ∑ j : Fin (m k), (Z k ω i j - W ω i j) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [mul_pow, Real.sq_sqrt hmpos.le]
          _ ≤ (m k : ℝ)⁻¹ * ∑ _i : Fin (p k), ∑ _j : Fin (m k), (C₀ * R / (m k : ℝ) ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (hW_diff ω (fun a b ↦ hnotBad (a, b)) i j) 2) (by positivity)
          _ = ((p k : ℝ) / (m k : ℝ)) * C₀ ^ 2 * R ^ 2 / (m k : ℝ) ^ 3 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hmpos.ne']
          _ ≤ (κ + 1) * C₀ ^ 2 * R ^ 2 / (m k : ℝ) ^ 3 := by gcongr
          _ = (Real.sqrt (κ + 1) * C₀ / (m k : ℝ) ^ ((7 : ℝ) / 6)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), h76]
              field_simp [hmpos.ne', hR_pos.ne']
      exact ((Matrix.l2_opNorm_le_sqrt_sum_sq _).trans (Real.sqrt_le_sqrt hsq)).trans_eq
        (Real.sqrt_sq (by positivity))
    have hW_op : ‖(Real.sqrt (m k) : ℝ)⁻¹ • W ω‖ ≤ Real.sqrt (32 * (2 + κ)) :=
      Real.le_sqrt_of_sq_le ((Matrix.l2_opNorm_inv_sqrt_smul_sq hm_pos (W ω)).le.trans hnotBig)
    have h2W : 2 * ‖(Real.sqrt (m k) : ℝ)⁻¹ • W ω‖ +
        ‖(Real.sqrt (m k) : ℝ)⁻¹ • (Z k ω - W ω)‖ ≤ B_op := by
      linarith [hD_le.trans hD1, show B_op = 2 * Real.sqrt (32 * (2 + κ)) + 1 from rfl]
    have hdS_le : ‖Matrix.sampleCovariance (Z k ω) - Matrix.sampleCovariance (W ω)‖ ≤
        B_op * Real.sqrt (κ + 1) * C₀ / (m k : ℝ) ^ ((7 : ℝ) / 6) := by
      have hle := Matrix.l2_opNorm_anisoSampleCov_sub_le hm_pos
        (Matrix.PosSemidef.one (n := Fin (p k)) (R := ℝ)) (Z k ω) (W ω)
      simp only [Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one, Matrix.one_mul,
        Matrix.mul_one] at hle
      refine hle.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right Matrix.l2_opNorm_one_le (norm_nonneg _))
        (by positivity)).trans ?_)
      rw [one_mul]
      exact (mul_le_mul hD_le h2W (by positivity) (by positivity)).trans_eq (by ring)
    have hsqrtp : Real.sqrt (p k) ≤ Real.sqrt (κ + 1) * Real.sqrt (m k) :=
      (Real.sqrt_le_sqrt ((div_le_iff₀ hmpos).mp hrat)).trans_eq (Real.sqrt_mul (by positivity) _)
    have hm_exp : Real.sqrt (m k) / (m k : ℝ) ^ ((7 : ℝ) / 6) =
        ((m k : ℝ) ^ ((1 : ℝ) / 6))⁻¹ / Real.sqrt (m k) := by
      have hlhs : Real.sqrt (m k) * (m k : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (m k) =
          (m k : ℝ) ^ ((7 : ℝ) / 6) := by
        rw [mul_comm (Real.sqrt (m k)) _, mul_assoc, Real.mul_self_sqrt hmpos.le,
          ← Real.rpow_add_one hmpos.ne']; norm_num
      have h1 : (m k : ℝ) ^ ((7 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hmpos _).ne'
      have h2 : (m k : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hmpos _).ne'
      have h3 : Real.sqrt (m k) ≠ 0 := (Real.sqrt_pos.mpr hmpos).ne'
      rw [div_eq_div_iff h1 h3]
      exact mul_right_cancel₀ h2
        (by linear_combination hlhs - (m k : ℝ) ^ ((7 : ℝ) / 6) * inv_mul_cancel₀ h2)
    have hcommon : Real.sqrt (p k) *
          ‖Matrix.sampleCovariance (Z k ω) - Matrix.sampleCovariance (W ω)‖ ≤
        ((κ + 1) * B_op * C₀ / (m k : ℝ) ^ ((1 : ℝ) / 6)) / Real.sqrt (m k) := by
      calc Real.sqrt (p k) * ‖Matrix.sampleCovariance (Z k ω) - Matrix.sampleCovariance (W ω)‖
          ≤ (Real.sqrt (κ + 1) * Real.sqrt (m k)) *
              (B_op * Real.sqrt (κ + 1) * C₀ / (m k : ℝ) ^ ((7 : ℝ) / 6)) := by gcongr
        _ = (Real.sqrt (κ + 1) ^ 2) * B_op * C₀ *
              (Real.sqrt (m k) / (m k : ℝ) ^ ((7 : ℝ) / 6)) := by ring
        _ = ((κ + 1) * B_op * C₀ / (m k : ℝ) ^ ((1 : ℝ) / 6)) / Real.sqrt (m k) := by
            rw [Real.sq_sqrt (by positivity), hm_exp, div_eq_mul_inv]; ring
    have hd_pos : 0 < slitDist ζ := slitDist_pos (hK_sub hζ)
    have hd_inv : (slitDist ζ)⁻¹ ≤ d_K⁻¹ := inv_anti₀ hdK_pos (hdK_le ζ hζ)
    obtain ⟨hp1, hp2⟩ :=
      norm_trace_isotropicSampleResolvent_pert_le (Z k ω) (W ω) (Θ k) (hK_sub hζ)
    have hscale : ∀ a : ℝ, 0 ≤ a → a ≤ max (d_K⁻¹ ^ 2) (2 * d_K⁻¹ ^ 3) →
        a * (Real.sqrt (p k) * ‖Matrix.sampleCovariance (Z k ω) - Matrix.sampleCovariance (W ω)‖) *
          frobΘ ≤ (M / 2) * (frobΘ / Real.sqrt (m k)) := fun a ha hmax ↦ by
      calc a * (Real.sqrt (p k) *
              ‖Matrix.sampleCovariance (Z k ω) - Matrix.sampleCovariance (W ω)‖) * frobΘ
          ≤ max (d_K⁻¹ ^ 2) (2 * d_K⁻¹ ^ 3) *
              (((κ + 1) * B_op * C₀ / (m k : ℝ) ^ ((1 : ℝ) / 6)) / Real.sqrt (m k)) * frobΘ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hmax hcommon (by positivity) (by positivity))
              hfrob_nn
        _ = (coeff_p / (m k : ℝ) ^ ((1 : ℝ) / 6)) * (frobΘ / Real.sqrt (m k)) := by
            dsimp only [coeff_p]; ring
        _ ≤ (M / 2) * (frobΘ / Real.sqrt (m k)) := by gcongr
    exact ⟨(hp1.trans_eq (by ring)).trans (hscale ((slitDist ζ)⁻¹ ^ 2) (by positivity)
        ((pow_le_pow_left₀ (inv_nonneg.mpr hd_pos.le) hd_inv 2).trans (le_max_left _ _))),
      (hp2.trans_eq (by ring)).trans (hscale (2 * (slitDist ζ)⁻¹ ^ 3) (by positivity)
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hd_pos.le) hd_inv 3)
          zero_le_two).trans (le_max_right _ _)))⟩
  obtain ⟨hW1, hW2⟩ := hCK_bd hm_pos hrat hW_bsa (Θ k) hM2_pos
  have hCK_half : C_K / (M / 2) ≤ ε / 2 := by
    rw [div_le_iff₀ hM2_pos]; linarith [(div_le_iff₀ hε).mp (le_max_left (4 * C_K / ε) 1)]
  have hunion : ∀ (AZ AW : Ω k → ℂ → Matrix (Fin (p k)) (Fin (p k)) ℂ) (D : ℂ → ℂ),
      (∀ ω, ω ∉ Bad → ω ∉ BigOp → ∀ ζ ∈ K,
        ‖(Θ k * (AZ ω ζ - AW ω ζ)).trace‖ ≤ (M / 2) * (frobΘ / Real.sqrt (m k))) →
      P k {ω | ∃ ζ ∈ K, (M / 2) * (frobΘ / Real.sqrt (m k)) <
        ‖(Θ k * (AW ω ζ - D ζ • 1)).trace‖} ≤ ENNReal.ofReal (C_K / (M / 2)) →
      P k {ω | ∃ ζ ∈ K, M * (frobΘ / Real.sqrt (m k)) <
        ‖(Θ k * (AZ ω ζ - D ζ • 1)).trace‖} ≤ ENNReal.ofReal ε := fun AZ AW D hG hPW ↦ by
    have hsub : {ω | ∃ ζ ∈ K, M * (frobΘ / Real.sqrt (m k)) <
          ‖(Θ k * (AZ ω ζ - D ζ • 1)).trace‖} ⊆
        Bad ∪ BigOp ∪ {ω | ∃ ζ ∈ K, (M / 2) * (frobΘ / Real.sqrt (m k)) <
          ‖(Θ k * (AW ω ζ - D ζ • 1)).trace‖} := fun ω ⟨ζ, hζ, hlt⟩ ↦ by
      by_cases h1 : ω ∈ Bad; · exact Or.inl (Or.inl h1)
      by_cases h2 : ω ∈ BigOp; · exact Or.inl (Or.inr h2)
      refine Or.inr ⟨ζ, hζ, ?_⟩
      have htri : ‖(Θ k * (AZ ω ζ - D ζ • 1)).trace‖ ≤
          ‖(Θ k * (AZ ω ζ - AW ω ζ)).trace‖ + ‖(Θ k * (AW ω ζ - D ζ • 1)).trace‖ := by
        rw [show (Θ k * (AZ ω ζ - D ζ • 1)).trace = (Θ k * (AZ ω ζ - AW ω ζ)).trace +
            (Θ k * (AW ω ζ - D ζ • 1)).trace by simp only [Matrix.mul_sub, Matrix.trace_sub]; ring]
        exact norm_add_le _ _
      linarith [hG ω h1 h2 ζ hζ]
    refine ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))).trans <|
      (add_le_add (add_le_add hBad_le hBigOp_le)
        (hPW.trans (ENNReal.ofReal_le_ofReal hCK_half))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  exact ⟨hunion (fun ω ζ ↦ isotropicSampleResolvent (Z k ω) ζ)
      (fun ω ζ ↦ isotropicSampleResolvent (W ω) ζ) (isotropicDetScalar ((p k : ℝ) / (m k : ℝ)))
      (fun ω h1 h2 ζ hζ ↦ (hGood_pert ω h1 h2 ζ hζ).1) hW1,
    hunion (fun ω ζ ↦ (isotropicSampleResolvent (Z k ω) ζ) ^ 2)
      (fun ω ζ ↦ (isotropicSampleResolvent (W ω) ζ) ^ 2)
      (isotropicDetScalarDeriv ((p k : ℝ) / (m k : ℝ)))
      (fun ω h1 h2 ζ hζ ↦ (hGood_pert ω h1 h2 ζ hζ).2) hW2⟩

/-- **Finite-sample uniform deterministic equivalent (existential form)** on compact
`K ⊆ slitRight`: uniform `O_P(‖Θ_k‖_F / √(m k))` concentration for `R(Z_k, ζ)`. -/
theorem eventually_prob_exists_norm_trace_isotropicSampleResolvent_sub_finite_gt_le
    {p m : ℕ → ℕ} {κ M₈ : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ᶠ k in atTop, P k {ω | ∃ ζ ∈ K,
      M * ((by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) / Real.sqrt (m k)) <
        ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖} ≤
      ENNReal.ofReal ε := by
  obtain ⟨M, hM, hev⟩ := eventually_prob_exists_both_isotropicSampleResolvent_sub_finite_gt_le
    hκ hM₈ hm hp hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 Θ hK hK_sub hε
  exact ⟨M, hM, hev.mono fun _ h ↦ h.1⟩

/-- **Finite-sample uniform deterministic equivalent (`sSup` form)** on compact
`K ⊆ slitRight`. -/
theorem eventually_prob_sSup_norm_trace_isotropicSampleResolvent_sub_finite_gt_le
    {p m : ℕ → ℕ} {κ M₈ : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ᶠ k in atTop, P k {ω |
      M * ((by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) / Real.sqrt (m k)) <
        sSup ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K)} ≤
      ENNReal.ofReal ε := by
  obtain ⟨M, hM, hev⟩ :=
    eventually_prob_exists_norm_trace_isotropicSampleResolvent_sub_finite_gt_le
      hκ hM₈ hm hp hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 Θ hK hK_sub hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [hev, hm.eventually (eventually_ge_atTop 1)] with k hk hm1
  refine (measure_mono fun ω hω ↦ ?_).trans hk
  set frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖
  by_cases hΘ0 : frobΘ = 0
  · have hΘ_eq : Θ k = 0 := by open scoped Matrix.Norms.Frobenius in exact norm_eq_zero.mp hΘ0
    have h0 : sSup ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
        isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K) ≤ 0 := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · simp
      · exact csSup_le (hne.image _) fun _ ⟨_, _, hy⟩ ↦ by rw [← hy, hΘ_eq]; simp
    change M * (frobΘ / Real.sqrt (m k)) < _ at hω
    exact (not_lt_of_ge h0 (by simpa [hΘ0] using hω)).elim
  · have hfrob_pos : 0 < frobΘ := lt_of_le_of_ne
      (by open scoped Matrix.Norms.Frobenius in exact norm_nonneg (Θ k)) (Ne.symm hΘ0)
    exact exists_lt_of_lt_sSup_image
      (mul_pos hM (div_pos hfrob_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))) hω

/-- **Uniform `IsBigOInProbability` deterministic equivalent** for isotropic sample-covariance
resolvents on compact subsets `K ⊆ slitRight`:
`sup_{ζ ∈ K} |tr(Θ_k (R(Z_k, ζ) - D_{p_k/m_k}(ζ) I))| = O_P(‖Θ_k‖_F / √(m k))`. -/
theorem isBigOInProbability_sSup_norm_trace_isotropicSampleResolvent_sub_finite
    {p m : ℕ → ℕ} {κ M₈ : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈)
    (hm_pos : ∀ k, 0 < m k) (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) :
    IsBigOInProbability P
      (fun k ω ↦ sSup ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
        isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K))
      (fun k ↦ (by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) /
        Real.sqrt (m k)) := by
  intro ε hε
  obtain ⟨M₀, hM₀, hev⟩ :=
    eventually_prob_sSup_norm_trace_isotropicSampleResolvent_sub_finite_gt_le
      hκ hM₈ hm hp hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 Θ hK hK_sub hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨d_K, hdK_pos, hdK_le⟩ := exists_pos_le_slitDist_on_compact hK hK_sub
  have hdet_k : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ ω,
      sSup ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K) ≤
        C_k * ((by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) / Real.sqrt (m k)) := by
    intro k
    set frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖
    have hfrob_nn : 0 ≤ frobΘ := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg (Θ k)
    by_cases hΘ0 : frobΘ = 0
    · refine ⟨0, le_rfl, fun ω ↦ ?_⟩
      have hΘ_eq : Θ k = 0 := by open scoped Matrix.Norms.Frobenius in exact norm_eq_zero.mp hΘ0
      have h0 : sSup ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K) ≤ 0 := by
        rcases K.eq_empty_or_nonempty with rfl | hne
        · simp
        · exact csSup_le (hne.image _) fun _ ⟨_, _, hy⟩ ↦ by rw [← hy, hΘ_eq]; simp
      exact h0.trans_eq (zero_mul _).symm
    · have hp_pos : 0 < p k := Nat.pos_of_ne_zero fun hp0 ↦ hΘ0 <| by
        open scoped Matrix.Norms.Frobenius in
        exact sq_eq_zero_iff.mp (by
          rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_eq_zero]
          intro i; exact (hp0 ▸ i).elim0)
      have hκk : 0 < (p k : ℝ) / (m k : ℝ) :=
        div_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr (hm_pos k))
      obtain ⟨Bk, hBk⟩ := hK.exists_bound_of_continuousOn
        (continuousOn_isotropicDetScalar_joint.comp (continuousOn_const.prodMk continuousOn_id)
          fun ζ hζ ↦ ⟨hκk, hK_sub hζ⟩)
      set C_k : ℝ := Real.sqrt (p k) * (d_K⁻¹ + max Bk 0) * Real.sqrt (m k)
      refine ⟨C_k, by positivity, fun ω ↦ ?_⟩
      rcases K.eq_empty_or_nonempty with rfl | hne
      · simp only [Set.image_empty, Real.sSup_empty]; positivity
      · refine csSup_le (hne.image _) fun _ ⟨ζ, hζ, hy⟩ ↦ ?_
        rw [← hy]; dsimp only
        open scoped Matrix.Norms.L2Operator in
        have hR_op : ‖isotropicSampleResolvent (Z k ω) ζ‖ ≤ d_K⁻¹ := by
          rw [isotropicSampleResolvent_def]
          exact (l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight
            (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance (Z k ω))) (hK_sub hζ)).trans
            (inv_anti₀ hdK_pos (hdK_le ζ hζ))
        have hD_op : ‖isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ •
              (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ)‖ ≤ max Bk 0 := by
          rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) Matrix.l2_opNorm_one_le).trans
            ((hBk ζ hζ).trans (le_max_left _ _))
        have hsub_op : ‖isotropicSampleResolvent (Z k ω) ζ -
            isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1‖ ≤ d_K⁻¹ + max Bk 0 :=
          (norm_sub_le _ _).trans (add_le_add hR_op hD_op)
        have hsq_ne : Real.sqrt (m k) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hm_pos k))).ne'
        refine (norm_trace_mul_le_sqrt_card_mul (Θ k) _).trans ?_
        calc Real.sqrt (p k) * ‖isotropicSampleResolvent (Z k ω) ζ -
                isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1‖ * frobΘ
            ≤ Real.sqrt (p k) * (d_K⁻¹ + max Bk 0) * frobΘ := by gcongr
          _ = C_k * (frobΘ / Real.sqrt (m k)) := by dsimp only [C_k]; field_simp [hsq_ne]
  choose Ck hCk_nn hCk_bd using hdet_k
  let M : ℝ := max M₀
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun k ↦ Ck k) + 1)
  refine ⟨M, lt_of_lt_of_le hM₀ (le_max_left _ _), eventually_top.mpr fun k ↦ ?_⟩
  set frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖
  have hrate_nn : 0 ≤ frobΘ / Real.sqrt (m k) :=
    div_nonneg (by open scoped Matrix.Norms.Frobenius in exact norm_nonneg (Θ k))
      (Real.sqrt_nonneg _)
  have hX_nn : ∀ ω, 0 ≤ sSup ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
      isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K) := fun ω ↦ by
    rcases K.eq_empty_or_nonempty with rfl | ⟨ζ₀, hζ₀⟩
    · simp
    · by_cases hbdd : BddAbove ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K)
      · exact (norm_nonneg _).trans (le_csSup hbdd ⟨ζ₀, hζ₀, rfl⟩)
      · rw [Real.sSup_of_not_bddAbove hbdd]
  by_cases hkN : N ≤ k
  · have hle : P k {ω | M * |frobΘ / Real.sqrt (m k)| <
        |sSup ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K)|} ≤
        ENNReal.ofReal ε :=
      (measure_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, abs_of_nonneg hrate_nn, abs_of_nonneg (hX_nn ω)] at hω
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hrate_nn) hω).trans
        (hN k hkN)
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hε.le)
  · push Not at hkN
    have hCk_le : Ck k ≤ M :=
      ((Finset.le_sup' (fun j ↦ Ck j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkN))).trans (by linarith)).trans
        (le_max_right _ _)
    have hemp : {ω | M * |frobΘ / Real.sqrt (m k)| <
        |sSup ((fun ζ ↦ ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖) '' K)|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        abs_of_nonneg hrate_nn, abs_of_nonneg (hX_nn ω)]
      exact (hCk_bd k ω).trans (mul_le_mul_of_nonneg_right hCk_le hrate_nn)
    rw [hemp, measureReal_empty]; exact hε.le

/-- **Finite-sample uniform derivative deterministic equivalent (existential form)** on compact
`K ⊆ slitRight`: uniform `O_P(‖Θ_k‖_F / √(m k))` concentration for `R(Z_k, ζ)²`. -/
theorem eventually_prob_exists_norm_trace_isotropicSampleResolvent_sq_sub_gt_le
    {p m : ℕ → ℕ} {κ M₈ : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ᶠ k in atTop, P k {ω | ∃ ζ ∈ K,
      M * ((by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) / Real.sqrt (m k)) <
        ‖(Θ k * ((isotropicSampleResolvent (Z k ω) ζ) ^ 2 -
          isotropicDetScalarDeriv ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖} ≤
      ENNReal.ofReal ε := by
  obtain ⟨M, hM, hev⟩ := eventually_prob_exists_both_isotropicSampleResolvent_sub_finite_gt_le
    hκ hM₈ hm hp hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 Θ hK hK_sub hε
  exact ⟨M, hM, hev.mono fun _ h ↦ h.2⟩

omit [∀ k, IsProbabilityMeasure (P k)] in
private theorem tendsto_prob_exists_of_finite_and_drift {p m : ℕ → ℕ} {κ C_Θ ε : ℝ}
    (hε : 0 < ε) (hm : Tendsto m atTop atTop)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ) (hΘ : ∀ k, matrixTraceNorm (Θ k) ≤ C_Θ)
    (A : ∀ k, Ω k → ℂ → Matrix (Fin (p k)) (Fin (p k)) ℂ) (D : ℝ → ℂ → ℂ) {K : Set ℂ}
    (hfin : ∀ {η : ℝ}, 0 < η → ∃ M > 0, ∀ᶠ k in atTop, P k {ω | ∃ ζ ∈ K,
      M * ((by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) / Real.sqrt (m k)) <
        ‖(Θ k * (A k ω ζ - D ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖} ≤ ENNReal.ofReal η)
    (hdrift : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ ζ ∈ K,
      ‖D ((p k : ℝ) / (m k : ℝ)) ζ - D κ ζ‖ < η) :
    Tendsto (fun k ↦ P k {ω | ∃ ζ ∈ K, ε < ‖(Θ k * (A k ω ζ - D κ ζ • 1)).trace‖})
      atTop (𝓝 0) := by
  have hC_nn : 0 ≤ C_Θ := (matrixTraceNorm_nonneg (Θ 0)).trans (hΘ 0)
  rw [ENNReal.tendsto_atTop_zero]; intro δ hδ
  by_cases htop : δ = ⊤; · subst htop; exact ⟨0, fun _ _ ↦ le_top⟩
  obtain ⟨M, hM, hev_M⟩ := hfin (ENNReal.toReal_pos hδ.ne' htop)
  have hdrift_ev := hdrift (ε / (2 * (C_Θ + 1))) (by positivity)
  have hm_real : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hrate_ev : ∀ᶠ k in atTop, M * (C_Θ / Real.sqrt (m k)) ≤ ε / 2 := by
    have hsq : Tendsto (fun k ↦ Real.sqrt (m k)) atTop atTop :=
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp hm_real).congr
        fun k ↦ (Real.sqrt_eq_rpow (m k)).symm
    have h0 : Tendsto (fun k ↦ M * (C_Θ / Real.sqrt (m k))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hsq).const_mul M
    exact (h0.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_M.and (hdrift_ev.and hrate_ev))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk_M, hk_drift, hk_rate⟩ := hN k hk
  have hsub : {ω | ∃ ζ ∈ K, ε < ‖(Θ k * (A k ω ζ - D κ ζ • 1)).trace‖} ⊆
      {ω | ∃ ζ ∈ K,
        M * ((by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) / Real.sqrt (m k)) <
          ‖(Θ k * (A k ω ζ - D ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖} :=
    fun ω ⟨ζ, hζ, hlt⟩ ↦ by
      refine ⟨ζ, hζ, ?_⟩
      have htrΘ : ‖(Θ k).trace‖ ≤ C_Θ := (norm_trace_le_matrixTraceNorm (Θ k)).trans (hΘ k)
      have hfrobΘ : (by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) ≤ C_Θ :=
        (frobenius_norm_le_matrixTraceNorm (Θ k)).trans (hΘ k)
      have htri : ‖(Θ k * (A k ω ζ - D κ ζ • 1)).trace‖ ≤
          ‖(Θ k * (A k ω ζ - D ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace‖ +
          ‖D ((p k : ℝ) / (m k : ℝ)) ζ - D κ ζ‖ * ‖(Θ k).trace‖ := by
        rw [show (Θ k * (A k ω ζ - D κ ζ • 1)).trace =
            (Θ k * (A k ω ζ - D ((p k : ℝ) / (m k : ℝ)) ζ • 1)).trace +
            (D ((p k : ℝ) / (m k : ℝ)) ζ - D κ ζ) * (Θ k).trace by
          simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
            Matrix.trace_smul, smul_eq_mul]; ring]
        exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
      have h2nd : ‖D ((p k : ℝ) / (m k : ℝ)) ζ - D κ ζ‖ * ‖(Θ k).trace‖ ≤ ε / 2 := by
        calc ‖D ((p k : ℝ) / (m k : ℝ)) ζ - D κ ζ‖ * ‖(Θ k).trace‖
            ≤ (ε / (2 * (C_Θ + 1))) * (C_Θ + 1) :=
              (mul_le_mul (hk_drift ζ hζ).le htrΘ (norm_nonneg _) (by positivity)).trans
                (by gcongr; linarith)
          _ = ε / 2 := by field_simp [show C_Θ + 1 ≠ 0 by positivity]
      have hrate_k : M * ((by open scoped Matrix.Norms.Frobenius in exact ‖Θ k‖) /
          Real.sqrt (m k)) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hfrobΘ (Real.sqrt_nonneg _)) hM.le).trans hk_rate
      linarith
  exact ((measure_mono hsub).trans hk_M).trans_eq (ENNReal.ofReal_toReal htop)

/-- **Limiting uniform deterministic equivalent (existential form)** under bounded trace norm
`matrixTraceNorm (Θ k) ≤ C_Θ`:
`P k {ω | ∃ ζ ∈ K, ε < ‖tr(Θ_k (R(Z_k, ζ) - D_κ(ζ) I))‖} → 0`. -/
theorem tendsto_prob_exists_norm_trace_isotropicSampleResolvent_sub_gt
    {p m : ℕ → ℕ} {κ M₈ C_Θ ε : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hε : 0 < ε)
    (hm : Tendsto m atTop atTop) (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ) (hΘ : ∀ k, matrixTraceNorm (Θ k) ≤ C_Θ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) :
    Tendsto (fun k ↦ P k {ω | ∃ ζ ∈ K, ε <
        ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar κ ζ • 1)).trace‖}) atTop (𝓝 0) :=
  tendsto_prob_exists_of_finite_and_drift hε hm Θ hΘ
    (fun k ω ζ ↦ isotropicSampleResolvent (Z k ω) ζ) isotropicDetScalar
    (fun hη ↦ eventually_prob_exists_norm_trace_isotropicSampleResolvent_sub_finite_gt_le
      hκ hM₈ hm hp hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 Θ hK hK_sub hη)
    (tendsto_uniform_isotropicDetScalar_on_compact hK hK_sub hκ hp)

/-- **Limiting uniform deterministic equivalent (`sSup` form)** under bounded trace norm
`matrixTraceNorm (Θ k) ≤ C_Θ`. -/
theorem tendsto_prob_sSup_norm_trace_isotropicSampleResolvent_sub_gt
    {p m : ℕ → ℕ} {κ M₈ C_Θ ε : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hε : 0 < ε)
    (hm : Tendsto m atTop atTop) (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ) (hΘ : ∀ k, matrixTraceNorm (Θ k) ≤ C_Θ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) :
    Tendsto (fun k ↦ P k {ω | ε < sSup ((fun ζ ↦
        ‖(Θ k * (isotropicSampleResolvent (Z k ω) ζ -
          isotropicDetScalar κ ζ • 1)).trace‖) '' K)}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_prob_exists_norm_trace_isotropicSampleResolvent_sub_gt
      hκ hM₈ hε hm hp hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 Θ hΘ hK hK_sub)
    (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ hω ↦ exists_lt_of_lt_sSup_image hε hω)

/-- **Limiting uniform derivative deterministic equivalent (existential form)** under bounded
trace norm `matrixTraceNorm (Θ k) ≤ C_Θ`:
`P k {ω | ∃ ζ ∈ K, ε < ‖tr(Θ_k (R(Z_k, ζ)² - D'_κ(ζ) I))‖} → 0`. -/
theorem tendsto_prob_exists_norm_trace_isotropicSampleResolvent_sq_sub_gt
    {p m : ℕ → ℕ} {κ M₈ C_Θ ε : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hε : 0 < ε)
    (hm : Tendsto m atTop atTop) (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ) (hΘ : ∀ k, matrixTraceNorm (Θ k) ≤ C_Θ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) :
    Tendsto (fun k ↦ P k {ω | ∃ ζ ∈ K, ε <
        ‖(Θ k * ((isotropicSampleResolvent (Z k ω) ζ) ^ 2 -
          isotropicDetScalarDeriv κ ζ • 1)).trace‖}) atTop (𝓝 0) :=
  tendsto_prob_exists_of_finite_and_drift hε hm Θ hΘ
    (fun k ω ζ ↦ (isotropicSampleResolvent (Z k ω) ζ) ^ 2) isotropicDetScalarDeriv
    (fun hη ↦ eventually_prob_exists_norm_trace_isotropicSampleResolvent_sq_sub_gt_le
      hκ hM₈ hm hp hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 Θ hK hK_sub hη)
    (tendsto_uniform_isotropicDetScalarDeriv_on_compact hK hK_sub hκ hp)

/-- **Limiting uniform derivative deterministic equivalent (`sSup` form)** under bounded trace norm
`matrixTraceNorm (Θ k) ≤ C_Θ`. -/
theorem tendsto_prob_sSup_norm_trace_isotropicSampleResolvent_sq_sub_gt
    {p m : ℕ → ℕ} {κ M₈ C_Θ ε : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hε : 0 < ε)
    (hm : Tendsto m atTop atTop) (hp : Tendsto (fun k ↦ (p k : ℝ) / (m k : ℝ)) atTop (𝓝 κ))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ}
    (hZ_indep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ Z k ω ij.1 ij.2) (P k))
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) (P k))
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂(P k) = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ 2 ∂(P k) = 1)
    (hZ_int8 : ∀ k i j, Integrable (fun ω ↦ (Z k ω i j) ^ 8) (P k))
    (hZ_m8 : ∀ k i j, ∫ ω, (Z k ω i j) ^ 8 ∂(P k) ≤ M₈)
    (Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ) (hΘ : ∀ k, matrixTraceNorm (Θ k) ≤ C_Θ)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight) :
    Tendsto (fun k ↦ P k {ω | ε < sSup ((fun ζ ↦
        ‖(Θ k * ((isotropicSampleResolvent (Z k ω) ζ) ^ 2 -
          isotropicDetScalarDeriv κ ζ • 1)).trace‖) '' K)}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_prob_exists_norm_trace_isotropicSampleResolvent_sq_sub_gt
      hκ hM₈ hε hm hp hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 Θ hΘ hK hK_sub)
    (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ hω ↦ exists_lt_of_lt_sSup_image hε hω)

end AsymptoticEquivalents

/-! ### Section 4: Concrete Non-Vacuity Witness -/

section Witness

private theorem rademacher_eighth_moment (k : ℕ) (i j : Fin (k + 1)) :
    Integrable (fun ω ↦ (rademacherMatrixSlice (k + 1) (k + 1) (k + 1) ω i j) ^ 8)
      rademacherArrayMeasure ∧
    ∫ ω, (rademacherMatrixSlice (k + 1) (k + 1) (k + 1) ω i j) ^ 8
      ∂rademacherArrayMeasure ≤ 1 := by
  have hae8 : (fun ω ↦ (rademacherMatrixSlice (k + 1) (k + 1) (k + 1) ω i j) ^ 8)
      =ᵐ[rademacherArrayMeasure] fun _ ↦ (1 : ℝ) :=
    (ae_sq_rademacherMatrixSlice_eq_one (k + 1) (k + 1) (k + 1) i j).mono fun ω hω ↦ by
      calc (rademacherMatrixSlice (k + 1) (k + 1) (k + 1) ω i j) ^ 8
          = ((rademacherMatrixSlice (k + 1) (k + 1) (k + 1) ω i j) ^ 2) ^ 4 := by ring
        _ = 1 := by rw [hω]; exact one_pow 4
  refine ⟨(integrable_const (1 : ℝ)).congr hae8.symm, ?_⟩
  rw [integral_congr_ae hae8, integral_const, probReal_univ, one_smul]

/-- Concrete non-vacuity witness instantiating
`tendsto_prob_sSup_norm_trace_isotropicSampleResolvent_sub_gt` on the canonical Rademacher product
array space (`p k = m k = k + 1`, `κ = 1`, rank-one projection `e₀ e₀ᴴ`, `K = {-1}`). -/
theorem tendsto_prob_sSup_norm_trace_rademacherResolvent_sub_gt {ε : ℝ} (hε : 0 < ε) :
    let e₀ (k : ℕ) : Fin (k + 1) → ℂ := fun i ↦ if i = 0 then 1 else 0
    Tendsto (fun k ↦ rademacherArrayMeasure {ω | ε <
        sSup ((fun ζ ↦ ‖(Matrix.vecMulVec (e₀ k) (star (e₀ k)) *
          (isotropicSampleResolvent (rademacherMatrixSlice (k + 1) (k + 1) (k + 1) ω) ζ -
            isotropicDetScalar 1 ζ • 1)).trace‖) '' ({(-1 : ℂ)} : Set ℂ))})
      atTop (𝓝 0) := by
  intro e₀
  let h := fun k ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice (k + 1) (k + 1) (k + 1)
  have hΘ_bd : ∀ k,
      matrixTraceNorm (Matrix.vecMulVec (e₀ k) (star (e₀ k))) ≤ 1 := fun k ↦ by
    rw [matrixTraceNorm_vecMulVec]
    have hsum : ∑ i : Fin (k + 1), ‖e₀ k i‖ ^ 2 = 1 := by
      have h1 : ∀ i : Fin (k + 1),
          ‖e₀ k i‖ ^ 2 = if i = 0 then (1 : ℝ) else 0 := fun i ↦ by
        dsimp only [e₀]; split_ifs <;> simp
      simp [h1]
    rw [hsum, Real.sqrt_one, mul_one]
  have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ (div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).symm
  have hm_atTop : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hK_sub : ({(-1 : ℂ)} : Set ℂ) ⊆ slitRight := fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]; exact mem_slitRight_iff_lt_or_ne.mpr (Or.inl (by norm_num))
  exact tendsto_prob_sSup_norm_trace_isotropicSampleResolvent_sub_gt
    (P := fun _ : ℕ ↦ rademacherArrayMeasure) (p := fun k ↦ k + 1) (m := fun k ↦ k + 1)
    zero_lt_one zero_le_one hε hm_atTop hratio
    (fun k ↦ (h k).iIndepFun) (fun k i j ↦ (h k).aemeasurable_entry i j)
    (fun k i j ↦ (h k).integral_entry i j) (fun k i j ↦ (h k).integral_sq_entry i j)
    (fun k i j ↦ (rademacher_eighth_moment k i j).1)
    (fun k i j ↦ (rademacher_eighth_moment k i j).2)
    (fun k ↦ Matrix.vecMulVec (e₀ k) (star (e₀ k))) hΘ_bd isCompact_singleton hK_sub

end Witness

end ProbabilityTheory
