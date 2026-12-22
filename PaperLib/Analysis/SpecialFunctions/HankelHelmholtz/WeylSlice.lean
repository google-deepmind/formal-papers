module

public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.WeylPotential

import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.SommerfeldConvolution

/-!
# Weyl's 1D Fourier-Slice Formula for the 2D Outgoing Helmholtz Fundamental Solution

This module establishes Weyl's 1D Fourier-slice representation for the outgoing two-dimensional
Helmholtz fundamental solution `(i / 4) * H_0^{(1)}(k₀ * √(x² + y²))` paired against Schwartz
functions supported strictly inside the propagating band `(-k₀ / (2π), k₀ / (2π))` (both Fourier
and inverse-Fourier conventions, as well as the angular-frequency formulation on `(-k₀, k₀)`),
together with non-vacuity and propagating/evanescent sharpness witnesses.

## Main declarations

* `TemperedDistribution.integral_helmholtzFundSol2D_mul_fourierInv_eq`,
  `TemperedDistribution.integral_helmholtzFundSol2D_mul_fourier_eq`,
  `TemperedDistribution.integral_helmholtzFundSol2D_angular_eq`.
* `TemperedDistribution.exists_schwartz_tsupport_subset_and_weylSlice_ne_zero`,
  `TemperedDistribution.tendsto_norm_weylSliceKernel_nhdsLT_atTop`,
  `TemperedDistribution.weylSliceKernel_eq_zero_and_evanescent_contrast`.

## References

* Clemens Kirisits, Noemi Naujoks, Otmar Scherzer, *Diffraction Tomography for a Generalized
  Incident Field*, arXiv:2403.16835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Real SchwartzMap

namespace TemperedDistribution

/-! ### Section 1: Private Support, Scaling, and Test-Function Helpers -/

private lemma exists_tsupport_subset_Icc_of_subset_Ioo {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : tsupport f ⊆ Ioo (-a) a) : ∃ b, 0 < b ∧ b < a ∧ tsupport f ⊆ Icc (-b) b := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨ξ₀, hξ₀, hmax⟩ := (isCompact_of_isClosed_isBounded isClosed_closure
      ((Metric.isBounded_Ioo (a := -a) (b := a)).subset hf)).exists_isMaxOn hne
      continuous_abs.continuousOn
    have habs0 : |ξ₀| < a := abs_lt.mpr (hf hξ₀)
    exact ⟨(|ξ₀| + a) / 2, by linarith [abs_nonneg ξ₀], by linarith,
      fun ξ hξ ↦ abs_le.mp ((hmax hξ).trans (by linarith))⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨a / 2, by linarith, by linarith, empty_subset _⟩

private lemma continuous_weylVerticalWaveNumber_local (k₀ : ℝ) :
    Continuous (weylVerticalWaveNumber k₀) := by
  rw [show weylVerticalWaveNumber k₀ = fun ξ ↦ Real.sqrt (k₀ ^ 2 - (2 * Real.pi * ξ) ^ 2) from
    funext (weylVerticalWaveNumber_def k₀)]
  fun_prop

private lemma continuousOn_weylSliceKernel {k₀ b' : ℝ} (hk₀ : 0 < k₀)
    (hb' : b' < k₀ / (2 * Real.pi)) (y : ℝ) :
    ContinuousOn (weylSliceKernel k₀ y) (Icc (-b') b') := by
  have hγ := continuous_weylVerticalWaveNumber_local k₀
  rw [show weylSliceKernel k₀ y = fun ξ : ℝ ↦
      Complex.I * Complex.exp (Complex.I * ((weylVerticalWaveNumber k₀ ξ * |y| : ℝ) : ℂ)) /
        (2 * (weylVerticalWaveNumber k₀ ξ : ℂ)) from funext (weylSliceKernel_def k₀ y)]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ ↦ mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr (weylVerticalWaveNumber_pos ?_).ne')
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h2 : 2 * Real.pi * b' < k₀ :=
    (mul_lt_mul_of_pos_left hb' h2pi).trans_eq (by field_simp [h2pi.ne'])
  rw [abs_mul, abs_of_pos h2pi]
  nlinarith [abs_le.mpr hξ]

private lemma exists_bound_weylSliceKernel_local {b' : ℝ} (hb'1 : b' < (2 * Real.pi)⁻¹) :
    ∃ CK ≥ 0, ∀ ξ ∈ Icc (-b') b', ∀ z : ℝ, ‖weylSliceKernel 1 z ξ‖ ≤ CK := by
  have hc : ContinuousOn (fun ξ : ℝ ↦ (2 * weylVerticalWaveNumber 1 ξ)⁻¹) (Icc (-b') b') :=
    (continuous_const.mul (continuous_weylVerticalWaveNumber_local 1)).continuousOn.inv₀
      fun ξ hξ ↦ mul_ne_zero two_ne_zero <| (weylVerticalWaveNumber_pos (by
        have h1 : 0 < 2 * Real.pi := by positivity
        have h2 : 2 * Real.pi * b' < 1 :=
          (mul_lt_mul_of_pos_left hb'1 h1).trans_eq (mul_inv_cancel₀ h1.ne')
        rw [abs_mul, abs_of_pos h1]
        nlinarith [abs_le.mpr hξ])).ne'
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max CK 0, le_max_right _ _, fun ξ hξ z ↦ ?_⟩
  have hband : |2 * Real.pi * ξ| < 1 := by
    have h1 : 0 < 2 * Real.pi := by positivity
    have h2 : 2 * Real.pi * b' < 1 :=
      (mul_lt_mul_of_pos_left hb'1 h1).trans_eq (mul_inv_cancel₀ h1.ne')
    rw [abs_mul, abs_of_pos h1]
    nlinarith [abs_le.mpr hξ]
  rw [norm_weylSliceKernel hband z]
  have h1 := (hCK ξ hξ).trans (le_max_left CK 0)
  have hnn : 0 ≤ (2 * weylVerticalWaveNumber 1 ξ)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg zero_le_two (weylVerticalWaveNumber_nonneg 1 ξ))
  rwa [Real.norm_of_nonneg hnn] at h1

private lemma schwartz_eq_zero_of_notMem_Ioo {f : ℝ → ℂ} {a b : ℝ}
    (hf : tsupport f ⊆ Ioo a b) {t : ℝ} (ht : t ∉ Ioo a b) : f t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hf hm)

private def prodCLEFinTwo : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  ({ toFun := fun x ↦ (x 0, x 1), invFun := fun p ↦ Elasticity.planarRealVecMk p.1 p.2
     left_inv := fun x ↦ Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
     right_inv := fun p ↦ by ext <;> simp
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ).toContinuousLinearEquiv

private def schwartzTensor2D (f g : 𝓢(ℝ, ℂ)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ prodCLEFinTwo (SchwartzMap.prodMul f g)

private lemma schwartzTensor2D_apply (f g : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    schwartzTensor2D f g x = f (x 0) * g (x 1) := by
  simp [schwartzTensor2D]
  rfl

private def schwartzReflTranslate (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv h).compSubConstCLM ℂ x

private lemma schwartzReflTranslate_apply (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x z : EuclideanSpace ℝ (Fin 2)) : schwartzReflTranslate h x z = h (x - z) := by
  simp [schwartzReflTranslate, neg_sub]

private def schwartzReflTranslate1D (ρ : 𝓢(ℝ, ℂ)) (t : ℝ) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv ρ).compSubConstCLM ℂ t

private lemma schwartzReflTranslate1D_apply (ρ : 𝓢(ℝ, ℂ)) (t z : ℝ) :
    schwartzReflTranslate1D ρ t z = ρ (t - z) := by
  simp [schwartzReflTranslate1D, neg_sub]

private def prodMeasurableEquivFinTwo : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_prodMeasurableEquivFinTwo :
    MeasurePreserving prodMeasurableEquivFinTwo volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
    (PiLp.volume_preserving_toLp (Fin 2))

private lemma integral_eq_mul_integral_comp_mul_pos {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, f x) = (c : ℂ) * ∫ u : ℝ, f (c * u) := by
  have hcomp := Measure.integral_comp_mul_left f c
  rw [abs_inv, abs_of_pos hc, Complex.real_smul] at hcomp
  rw [hcomp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

private lemma integrable_schwartz_mul_continuousOn {χ : 𝓢(ℝ, ℂ)} {a b : ℝ} {f : ℝ → ℂ}
    (hχ : tsupport (χ : ℝ → ℂ) ⊆ ball a b) (hf : ContinuousOn f (ball a b)) :
    Integrable (fun t : ℝ ↦ χ t * f t) volume := by
  classical
  refine (continuous_iff_continuousAt.mpr fun t ↦ if ht : t ∈ ball a b then
      χ.continuous.continuousAt.mul (hf.continuousAt (isOpen_ball.mem_nhds ht))
    else (continuousAt_const (y := (0 : ℂ))).congr
      (Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds fun hm ↦ ht (hχ hm))
        fun u hu ↦ by simp [image_eq_zero_of_notMem_tsupport hu])).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a b) fun t ht ↦
      ball_subset_closedBall (hχ (subset_tsupport _ (left_ne_zero_of_mul ht))))

private lemma exists_schwartz_ball_integral_mul_ne_zero {f : ℝ → ℂ} {t₀ r : ℝ} (hr : 0 < r)
    (hf_cont : ContinuousOn f (ball t₀ r)) (hf_ne : f t₀ ≠ 0) :
    ∃ χ : 𝓢(ℝ, ℂ), tsupport (χ : ℝ → ℂ) ⊆ ball t₀ r ∧ ∫ t : ℝ, χ t * f t ≠ 0 := by
  let z₀ : ℂ := star (f t₀)
  have hz0 : 0 < (z₀ * f t₀).re := by
    change 0 < (starRingEnd ℂ (f t₀) * f t₀).re
    rw [Complex.conj_mul']
    norm_cast
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf_ne)
  obtain ⟨δ₁, hδ₁, hδ₁_pos⟩ := Metric.mem_nhds_iff.mp
    ((Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
      (hf_cont.continuousAt (ball_mem_nhds t₀ hr)))).preimage_mem_nhds (Ioi_mem_nhds hz0))
  let δ : ℝ := min (δ₁ / 2) (r / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hr)
  let B : ContDiffBump t₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hB0 : ∀ t ∉ closedBall t₀ δ, B t = 0 := fun t ht ↦
    by_contra fun h ↦ ht (ball_subset_closedBall (B.support_eq ▸ h))
  have hgχ_supp : HasCompactSupport (fun t ↦ (B t : ℂ) * z₀) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall t₀ δ) fun t ht ↦
      by_contra fun hm ↦ ht (by simp [hB0 t hm])
  let χ : 𝓢(ℝ, ℂ) := hgχ_supp.toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp B.contDiff).mul contDiff_const)
  have hχ_tsupp : tsupport (χ : ℝ → ℂ) ⊆ ball t₀ r :=
    (closure_minimal (fun t ht ↦ by_contra fun hm ↦
      Function.mem_support.mp ht (by change (B t : ℂ) * z₀ = 0; simp [hB0 t hm]))
      isClosed_closedBall).trans
      (closedBall_subset_ball (by have hδr : δ ≤ r / 2 := min_le_right _ _; linarith))
  refine ⟨χ, hχ_tsupp, fun h0 ↦ ?_⟩
  have hre_fun : (fun t ↦ Complex.reCLM (χ t * f t)) = fun t ↦ B t * (z₀ * f t).re :=
    funext fun t ↦ by change ((B t : ℂ) * z₀ * f t).re = _; rw [mul_assoc, Complex.re_ofReal_mul]
  have hnn : ∀ t : ℝ, 0 ≤ B t * (z₀ * f t).re := fun t ↦ by
    by_cases ht : t ∈ ball t₀ δ
    · exact mul_nonneg B.nonneg ((mem_Ioi.mp (hδ₁_pos (ball_subset_ball
        (by have hδ1 : δ ≤ δ₁ / 2 := min_le_left _ _; linarith) ht))).le)
    · have hBt : B t = 0 := by_contra fun h ↦ ht (B.support_eq ▸ h)
      simp [hBt]
  have hre_pos : 0 < (∫ t : ℝ, χ t * f t).re := by
    change 0 < Complex.reCLM (∫ t : ℝ, χ t * f t)
    rw [← Complex.reCLM.integral_comp_comm (integrable_schwartz_mul_continuousOn hχ_tsupp hf_cont),
      hre_fun, integral_pos_iff_support_of_nonneg hnn
        (hre_fun ▸ Complex.reCLM.integrable_comp
          (integrable_schwartz_mul_continuousOn hχ_tsupp hf_cont))]
    refine (Metric.measure_ball_pos volume t₀ (half_pos hδ)).trans_le (measure_mono fun t ht ↦ ?_)
    have hB1 : B t = 1 := B.one_of_mem_closedBall (ball_subset_closedBall ht)
    have hδ1 : δ ≤ δ₁ / 2 := min_le_left _ _
    have hp : 0 < (z₀ * f t).re := hδ₁_pos (ball_subset_ball (by linarith [half_lt_self hδ]) ht)
    simpa [Function.mem_support, hB1] using hp.ne'
  rw [h0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-! ### Section 2: Weyl's 1D Fourier-Slice Formula -/

private lemma integral_helmholtzFundSol2D_mul_fourierInv_eq_one {y : ℝ} (hy : 0 < y)
    (ψ : 𝓢(ℝ, ℂ)) (hsupp : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹) :
    ∫ s : ℝ, (Complex.I / 4) * Complex.hankelH1Int 0 (Real.sqrt (s ^ 2 + y ^ 2)) *
        (𝓕⁻ ψ s) =
      ∫ ξ : ℝ, ψ ξ * weylSliceKernel 1 y ξ := by
  let L : ℝ → ℂ := fun t ↦ ∫ s : ℝ, (Complex.I / 4) *
    Complex.hankelH1Int 0 (Real.sqrt (s ^ 2 + t ^ 2)) * (𝓕⁻ ψ s)
  let R : ℝ → ℂ := fun t ↦ ∫ ξ : ℝ, ψ ξ * weylSliceKernel 1 t ξ
  obtain ⟨b', _, hb'1, hψb'⟩ := exists_tsupport_subset_Icc_of_subset_Ioo
    (by positivity : 0 < (2 * Real.pi)⁻¹) hsupp
  let b'' : ℝ := (b' + (2 * Real.pi)⁻¹) / 2
  have hb''0 : 0 < b'' := by dsimp [b'']; linarith
  have hb''1 : b'' < (2 * Real.pi)⁻¹ := by dsimp [b'']; linarith
  have hψb'' : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-b'') b'' :=
    hψb'.trans fun ξ hξ ↦ ⟨by dsimp [b'']; linarith [hξ.1], by dsimp [b'']; linarith [hξ.2]⟩
  obtain ⟨CH, hCH, hH_bd⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  have hL_cont : ContinuousOn L (ball y (y / 2)) := by
    let r₀ : ℝ := y / 2
    have hr₀ : 0 < r₀ := half_pos hy
    obtain ⟨rm, _, hrm⟩ := isCompact_Icc.exists_isMaxOn
      (⟨min r₀ 1, left_mem_Icc.mpr (min_le_right _ _)⟩ : (Icc (min r₀ 1) 1).Nonempty)
      (fun r hr ↦ (Complex.contDiffAt_hankelH1Int 0
        ((lt_min hr₀ zero_lt_one).trans_le hr.1)).continuousAt.norm.continuousWithinAt)
    let M_H : ℝ := max CH ‖Complex.hankelH1Int 0 rm‖
    have hrad : ∀ {s t : ℝ}, t ∈ ball y (y / 2) → 0 < Real.sqrt (s ^ 2 + t ^ 2) := fun {s t} ht ↦
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg s)
        (sq_pos_of_pos (by rw [Real.ball_eq_Ioo] at ht; linarith [ht.1])))
    have hsq_u : ∀ t s : ℝ, ContinuousAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + t ^ 2)) s :=
      fun t s ↦ by fun_prop
    refine continuousOn_of_dominated
      (bound := fun s ↦ (1 / 4 : ℝ) * M_H * ‖𝓕⁻ ψ s‖)
      (fun t ht ↦ ((continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
        ContinuousAt.comp (g := Complex.hankelH1Int 0)
          (Complex.contDiffAt_hankelH1Int 0 (hrad ht)).continuousAt (hsq_u t s))).mul
        (𝓕⁻ ψ).continuous).aestronglyMeasurable)
      (fun t ht ↦ .of_forall fun s ↦ ?_) ((𝓕⁻ ψ).integrable.norm.const_mul _)
      (.of_forall fun s ↦ (continuousOn_const.mul fun t ht ↦
        (show ContinuousAt (fun u : ℝ ↦ Complex.hankelH1Int 0 (Real.sqrt (s ^ 2 + u ^ 2))) t from
          ((Complex.contDiffAt_hankelH1Int 0 (hrad ht)).continuousAt).comp
            (f := fun u : ℝ ↦ Real.sqrt (s ^ 2 + u ^ 2)) (by fun_prop)).continuousWithinAt).mul
        continuousOn_const)
    have hrt : r₀ ≤ Real.sqrt (s ^ 2 + t ^ 2) := by
      rw [Real.ball_eq_Ioo] at ht
      have : r₀ ≤ t := by dsimp [r₀]; linarith [ht.1]
      exact (Real.sqrt_sq hr₀.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s]))
    have hM : ‖Complex.hankelH1Int 0 (Real.sqrt (s ^ 2 + t ^ 2))‖ ≤ M_H := by
      by_cases hr1 : 1 ≤ Real.sqrt (s ^ 2 + t ^ 2)
      · exact ((hH_bd _ hr1).trans (mul_le_of_le_one_right hCH.le
          (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))).trans (le_max_left _ _)
      · exact (hrm ⟨(min_le_left _ _).trans hrt, (not_le.mp hr1).le⟩).trans (le_max_right _ _)
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have hMnn : 0 ≤ M_H := (norm_nonneg _).trans hM
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num))
      (norm_nonneg _)).trans_eq (by ring)
  have hR_cont : ContinuousOn R (ball y (y / 2)) := by
    obtain ⟨CK, _, hK_le⟩ := exists_bound_weylSliceKernel_local hb''1
    have hγc := continuous_weylVerticalWaveNumber_local 1
    refine continuousOn_of_dominated (bound := fun ξ ↦ CK * ‖ψ ξ‖) (fun t _ ↦ ?_)
      (fun t _ ↦ .of_forall fun ξ ↦ ?_) (ψ.integrable.norm.const_mul CK) (.of_forall fun ξ ↦ ?_)
    · have heq : (fun ξ ↦ ψ ξ * weylSliceKernel 1 t ξ) = fun ξ ↦ ψ ξ *
          (Complex.I * Complex.exp (Complex.I * ((weylVerticalWaveNumber 1 ξ * |t| : ℝ) : ℂ)) /
            (2 * (weylVerticalWaveNumber 1 ξ : ℂ))) :=
        funext fun ξ ↦ by rw [weylSliceKernel_def]
      rw [heq]
      exact (ψ.continuous.measurable.mul (((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (hγc.mul continuous_const))))).measurable).div
        (continuous_const.mul
          (Complex.continuous_ofReal.comp hγc)).measurable)).aestronglyMeasurable
    · by_cases hξ : ξ ∈ Icc (-b'') b''
      · rw [norm_mul, mul_comm CK]
        exact mul_le_mul_of_nonneg_left (hK_le ξ hξ t) (norm_nonneg _)
      · simp [schwartz_eq_zero_of_notMem_Ioo hψb'' fun hm ↦ hξ ⟨hm.1.le, hm.2.le⟩]
    · simp_rw [weylSliceKernel_def]
      exact continuousOn_const.mul ((continuousOn_const.mul (Complex.continuous_exp.comp
        (by fun_prop) |>.continuousOn)).div_const _)
  by_contra hne
  obtain ⟨χ, hχ_supp, hχ_ne⟩ := exists_schwartz_ball_integral_mul_ne_zero (half_pos hy)
    (hL_cont.sub hR_cont) (sub_ne_zero.mpr hne)
  let ρ : 𝓢(ℝ, ℂ) := schwartzReflTranslate1D χ 0
  have hρ_eq : ∀ u : ℝ, ρ u = χ (-u) := fun u ↦ by simp [ρ, schwartzReflTranslate1D_apply]
  let R₀ : ℝ := 2 * y
  have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith
  have hρ_supp : tsupport (ρ : ℝ → ℂ) ⊆ Ioo (-R₀) R₀ :=
    (closure_minimal (fun u hu ↦ by
      have hb := hχ_supp (subset_tsupport _ (by simpa [Function.mem_support, hρ_eq] using hu))
      rw [Real.ball_eq_Ioo] at hb
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩ :
        Function.support (ρ : ℝ → ℂ) ⊆ Icc (-(3 * y / 2)) (-(y / 2))) isClosed_Icc).trans
      fun u hu ↦ ⟨by dsimp [R₀]; linarith [hu.1], by dsimp [R₀]; linarith [hu.2]⟩
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := schwartzTensor2D (𝓕⁻ ψ) ρ
  let v : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ helmholtzConv2D g x - weylSlicePot ψ ρ x
  have hcd1 := contDiff_helmholtzConv2D g
  have hcd2 := contDiff_weylSlicePot hb''1 hψb'' hρ_supp
  have hv_helm : ∀ x, Elasticity.planarScalarLaplacian v x + (1 ^ 2 : ℂ) * v x = 0 := fun x ↦ by
    have hsub : ∀ j : Fin 2, Elasticity.planarPartial j v = fun z ↦
        Elasticity.planarPartial j (helmholtzConv2D g) z -
          Elasticity.planarPartial j (weylSlicePot ψ ρ) z := fun j ↦ funext fun z ↦
      Elasticity.planarPartial_sub j (hcd1.differentiable (by norm_num) z)
        (hcd2.differentiable (by norm_num) z)
    have hc1 := planarScalarLaplacian_helmholtzConv2D_add g x
    have hc2 := planarScalarLaplacian_weylSlicePot_add hb''1 hψb'' hρ_supp x
    rw [show g x = 𝓕⁻ ψ (x 0) * ρ (x 1) from schwartzTensor2D_apply (𝓕⁻ ψ) ρ x] at hc1
    rw [Elasticity.planarScalarLaplacian_def] at hc1 hc2 ⊢
    rw [hsub 0, hsub 1,
      Elasticity.planarPartial_sub 0 (hcd1.contDiffAt.differentiableAt_planarPartial 0)
        (hcd2.contDiffAt.differentiableAt_planarPartial 0),
      Elasticity.planarPartial_sub 1 (hcd1.contDiffAt.differentiableAt_planarPartial 1)
        (hcd2.contDiffAt.differentiableAt_planarPartial 1), one_pow, one_mul]
    dsimp only [v]
    linear_combination hc1 - hc2
  have hv_som : Tendsto (fun x ↦ Real.sqrt ‖x‖ *
      ‖Elasticity.radialDerivScalar v x - Complex.I * (1 : ℂ) * v x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun x ↦ ?_) (by
      simpa using (tendsto_sommerfeld_helmholtzConv2D g).add
        (tendsto_sommerfeld_weylSlicePot hb''0 hb''1 hR₀ hψb'' hρ_supp))
    rw [Real.norm_of_nonneg (by positivity)]
    have hrad_sub : Elasticity.radialDerivScalar v x =
        Elasticity.radialDerivScalar (helmholtzConv2D g) x -
          Elasticity.radialDerivScalar (weylSlicePot ψ ρ) x := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [Elasticity.radialDerivScalar_of_ne_zero _ hx,
          Elasticity.radialDerivScalar_of_ne_zero _ hx,
          Elasticity.radialDerivScalar_of_ne_zero _ hx]
        change fderiv ℝ (fun z ↦ helmholtzConv2D g z - weylSlicePot ψ ρ z) x (‖x‖⁻¹ • x) = _
        rw [fderiv_fun_sub (hcd1.differentiable (by norm_num) x)
          (hcd2.differentiable (by norm_num) x)]
        rfl
    have htri : ‖Elasticity.radialDerivScalar v x - Complex.I * (1 : ℂ) * v x‖ ≤
        ‖Elasticity.radialDerivScalar (helmholtzConv2D g) x - Complex.I * helmholtzConv2D g x‖ +
        ‖Elasticity.radialDerivScalar (weylSlicePot ψ ρ) x - Complex.I * weylSlicePot ψ ρ x‖ := by
      rw [show Elasticity.radialDerivScalar v x - Complex.I * (1 : ℂ) * v x =
        (Elasticity.radialDerivScalar (helmholtzConv2D g) x - Complex.I * helmholtzConv2D g x) -
          (Elasticity.radialDerivScalar (weylSlicePot ψ ρ) x -
            Complex.I * weylSlicePot ψ ρ x) by
        rw [hrad_sub]; dsimp [v]; ring]
      exact norm_sub_le _ _
    nlinarith [Real.sqrt_nonneg ‖x‖]
  have hv0 : v 0 = 0 := Elasticity.eq_zero_of_entire_helmholtz_of_sommerfeld zero_lt_one
    (hcd1.sub hcd2) hv_helm hv_som 0
  have hV0 : helmholtzConv2D g 0 = ∫ t : ℝ, χ t * L t := by
    have hmp := measurePreserving_prodMeasurableEquivFinTwo
    have hpe : ∀ p : ℝ × ℝ, prodMeasurableEquivFinTwo p = Elasticity.planarRealVecMk p.1 p.2 :=
      fun p ↦ by ext i; fin_cases i <;> rfl
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ g (-Elasticity.planarRealVecMk p.1 p.2) *
        helmholtzFundSol2D (Elasticity.planarRealVecMk p.1 p.2)) volume :=
      ((hmp.integrable_comp_emb prodMeasurableEquivFinTwo.measurableEmbedding).mpr
        (integrable_schwartz_mul_helmholtzFundSol2D (schwartzReflTranslate g 0))).congr
        (.of_forall fun p ↦ by simp [hpe, schwartzReflTranslate_apply])
    rw [helmholtzConv2D_def,
      show (∫ z : EuclideanSpace ℝ (Fin 2), g (0 - z) * helmholtzFundSol2D z) =
        ∫ z : EuclideanSpace ℝ (Fin 2), g (-z) * helmholtzFundSol2D z from
      integral_congr_ae (.of_forall fun z ↦ by dsimp; rw [zero_sub]),
      ← hmp.integral_comp prodMeasurableEquivFinTwo.measurableEmbedding _]
    simp only [hpe]
    rw [Measure.volume_eq_prod, integral_prod_symm _ hprod_int]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change (∫ s : ℝ, g (-Elasticity.planarRealVecMk s t) *
      helmholtzFundSol2D (Elasticity.planarRealVecMk s t)) = χ t * L t
    rw [← ((LinearIsometryEquiv.neg ℝ).measurePreserving.integral_comp
      (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding _)]
    dsimp only [L]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hgm : g (-Elasticity.planarRealVecMk (-s) t) = 𝓕⁻ ψ s * χ t := by
      simp [g, schwartzTensor2D_apply, hρ_eq]
    have hΦ_eq : helmholtzFundSol2D (Elasticity.planarRealVecMk (-s) t) =
        (Complex.I / 4) * Complex.hankelH1Int 0 (Real.sqrt (s ^ 2 + t ^ 2)) := by
      rw [helmholtzFundSol2D_def, ← Real.sqrt_sq (norm_nonneg _),
        Elasticity.norm_sq_planarRealVecMk, neg_sq]
    change g (-Elasticity.planarRealVecMk (-s) t) *
      helmholtzFundSol2D (Elasticity.planarRealVecMk (-s) t) = _
    rw [hgm, hΦ_eq]
    ring
  have hU0 : weylSlicePot ψ ρ 0 = ∫ t : ℝ, χ t * R t := by
    obtain ⟨CK, _, hK_le⟩ := exists_bound_weylSliceKernel_local hb''1
    have hγc := continuous_weylVerticalWaveNumber_local 1
    let F : ℝ × ℝ → ℂ := fun p ↦ ψ p.1 * χ p.2 * weylSliceKernel 1 p.2 p.1
    have hF_int : Integrable F (volume.prod volume) := by
      have hm_K : Measurable (fun p : ℝ × ℝ ↦ weylSliceKernel 1 p.2 p.1) := by
        have heq : (fun p : ℝ × ℝ ↦ weylSliceKernel 1 p.2 p.1) = fun p ↦
            Complex.I * Complex.exp (Complex.I * ((weylVerticalWaveNumber 1 p.1 * |p.2| : ℝ) : ℂ)) /
              (2 * (weylVerticalWaveNumber 1 p.1 : ℂ)) :=
          funext fun p ↦ weylSliceKernel_def 1 p.2 p.1
        rw [heq]
        exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp ((hγc.comp continuous_fst).mul
            (continuous_abs.comp continuous_snd)))))).measurable.div
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (hγc.comp continuous_fst))).measurable
      refine ((ψ.integrable.norm.mul_prod χ.integrable.norm).const_mul CK).mono'
        (((ψ.continuous.comp continuous_fst).measurable.mul
          (χ.continuous.comp continuous_snd).measurable).mul hm_K).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      dsimp [F]
      by_cases hp : p.1 ∈ Icc (-b'') b''
      · rw [norm_mul, norm_mul]
        calc ‖ψ p.1‖ * ‖χ p.2‖ * ‖weylSliceKernel 1 p.2 p.1‖
            ≤ ‖ψ p.1‖ * ‖χ p.2‖ * CK := by gcongr; exact hK_le p.1 hp p.2
          _ = CK * (‖ψ p.1‖ * ‖χ p.2‖) := by ring
      · simp [schwartz_eq_zero_of_notMem_Ioo hψb'' fun hm ↦ hp ⟨hm.1.le, hm.2.le⟩]
    have h1 : weylSlicePot ψ ρ 0 = ∫ p, F p ∂(volume.prod volume) := by
      rw [weylSlicePot_def, integral_prod _ hF_int]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      change ψ ξ * Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) * (ξ : ℂ)) *
        (∫ s : ℝ, ρ s * weylSliceKernel 1 (0 - s) ξ) = _
      rw [mul_zero, zero_mul, Complex.exp_zero, mul_one, ← integral_const_mul,
        ← ((LinearIsometryEquiv.neg ℝ).measurePreserving.integral_comp
          (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding _)]
      exact integral_congr_ae (.of_forall fun s ↦ by simp [F, hρ_eq]; ring)
    rw [h1, integral_prod_symm _ hF_int]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp [R]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp [F]; ring)
  apply hχ_ne
  rw [show (∫ t : ℝ, χ t * (L - R) t) = (∫ t : ℝ, χ t * L t) - ∫ t : ℝ, χ t * R t from by
    rw [← integral_sub (integrable_schwartz_mul_continuousOn hχ_supp hL_cont)
      (integrable_schwartz_mul_continuousOn hχ_supp hR_cont)]
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp; ring), ← hV0, ← hU0]
  exact hv0

private lemma tsupport_comp_mul_subset_Ioo {f : 𝓢(ℝ, ℂ)} {c a d : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hcd : c * d = a) (hf : tsupport (f : ℝ → ℂ) ⊆ Ioo (-a) a) :
    tsupport (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')) f : ℝ → ℂ) ⊆ Ioo (-d) d := by
  obtain ⟨b, _, _, hfb⟩ := exists_tsupport_subset_Icc_of_subset_Ioo ha hf
  refine (closure_minimal (fun ζ hζ ↦ by
    have hm := hfb (subset_tsupport _ (by
      simpa [Function.mem_support, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, mul_comm] using
        hζ))
    exact ⟨neg_le.mp ((le_div_iff₀ hc).mpr (by linarith [hm.1])),
      (le_div_iff₀ hc).mpr (by linarith [hm.2])⟩ :
    Function.support (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')) f : ℝ → ℂ) ⊆
      Icc (-(b / c)) (b / c)) isClosed_Icc).trans fun ζ hζ ↦ ?_
  have hb_lt : b / c < d := (div_lt_iff₀ hc).mpr (by nlinarith)
  exact ⟨by linarith [hζ.1], by linarith [hζ.2]⟩

/-- **Weyl's 1D Fourier-slice formula (inverse Fourier transform form)**: for `k₀ > 0`, `y ≠ 0`,
and any Schwartz function `ψ : 𝓢(ℝ, ℂ)` compactly supported strictly inside the propagating band
`(-k₀ / (2π), k₀ / (2π))`,
`∫ x, (i / 4) * H_0^{(1)}(k₀ √(x² + y²)) * 𝓕⁻ ψ(x) = ∫ ξ, ψ(ξ) * weylSliceKernel k₀ y ξ`. -/
theorem integral_helmholtzFundSol2D_mul_fourierInv_eq {k₀ y : ℝ} (hk₀ : 0 < k₀) (hy : y ≠ 0)
    (ψ : 𝓢(ℝ, ℂ))
    (hsupp : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-(k₀ / (2 * Real.pi))) (k₀ / (2 * Real.pi))) :
    ∫ x : ℝ, (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * Real.sqrt (x ^ 2 + y ^ 2)) *
        (𝓕⁻ ψ x) =
      ∫ ξ : ℝ, ψ ξ * weylSliceKernel k₀ y ξ := by
  let ψ₁ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 k₀ hk₀.ne')) ψ
  have hψ₁_apply : ∀ ζ : ℝ, ψ₁ ζ = ψ (k₀ * ζ) := fun ζ ↦ by simp [ψ₁, mul_comm]
  have hf_scale : ∀ s : ℝ, 𝓕⁻ ψ (s / k₀) = (k₀ : ℂ) * 𝓕⁻ ψ₁ s := fun s ↦ by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
      Real.fourierInv_eq', integral_eq_mul_integral_comp_mul_pos hk₀]
    congr 1
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp
    simp only [conj_trivial]
    rw [hψ₁_apply, show s / k₀ * (k₀ * ζ) = s * ζ by field_simp [hk₀.ne']]
  have h1 := integral_helmholtzFundSol2D_mul_fourierInv_eq_one (mul_pos hk₀ (abs_pos.mpr hy)) ψ₁
    (tsupport_comp_mul_subset_Ioo hk₀ (by positivity) (by field_simp [Real.pi_ne_zero]) hsupp)
  have hLHS : (∫ x : ℝ, (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * Real.sqrt (x ^ 2 + y ^ 2)) *
        (𝓕⁻ ψ x)) =
      ∫ s : ℝ, (Complex.I / 4) * Complex.hankelH1Int 0 (Real.sqrt (s ^ 2 + (k₀ * |y|) ^ 2)) *
        (𝓕⁻ ψ₁ s) := by
    rw [integral_eq_mul_integral_comp_mul_pos (f := fun x : ℝ ↦
      (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * Real.sqrt (x ^ 2 + y ^ 2)) * (𝓕⁻ ψ x))
      (inv_pos.mpr hk₀), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have harg : k₀ * Real.sqrt ((k₀⁻¹ * s) ^ 2 + y ^ 2) = Real.sqrt (s ^ 2 + (k₀ * |y|) ^ 2) := by
      have hsq : k₀ ^ 2 * ((k₀⁻¹ * s) ^ 2 + y ^ 2) = s ^ 2 + (k₀ * |y|) ^ 2 := by
        rw [← sq_abs y, mul_pow]
        field_simp [hk₀.ne']
      calc k₀ * Real.sqrt ((k₀⁻¹ * s) ^ 2 + y ^ 2)
          = Real.sqrt (k₀ ^ 2) * Real.sqrt ((k₀⁻¹ * s) ^ 2 + y ^ 2) := by rw [Real.sqrt_sq hk₀.le]
        _ = Real.sqrt (k₀ ^ 2 * ((k₀⁻¹ * s) ^ 2 + y ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg k₀) _).symm
        _ = Real.sqrt (s ^ 2 + (k₀ * |y|) ^ 2) := by rw [hsq]
    dsimp
    rw [harg, show k₀⁻¹ * s = s / k₀ by ring, hf_scale s]
    have hkc : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀.ne'
    push_cast
    field_simp [hkc]
  have hRHS : (∫ ξ : ℝ, ψ ξ * weylSliceKernel k₀ y ξ) =
      ∫ ζ : ℝ, ψ₁ ζ * weylSliceKernel 1 (k₀ * |y|) ζ := by
    rw [integral_eq_mul_integral_comp_mul_pos hk₀, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    have hγ : weylVerticalWaveNumber k₀ (k₀ * ζ) = k₀ * weylVerticalWaveNumber 1 ζ := by
      rw [weylVerticalWaveNumber_def, show k₀ ^ 2 - (2 * Real.pi * (k₀ * ζ)) ^ 2 =
          k₀ ^ 2 * (1 ^ 2 - (2 * Real.pi * ζ) ^ 2) by ring, Real.sqrt_mul (sq_nonneg k₀),
        Real.sqrt_sq hk₀.le, ← weylVerticalWaveNumber_def]
    have hK : weylSliceKernel 1 (k₀ * |y|) ζ = (k₀ : ℂ) * weylSliceKernel k₀ y (k₀ * ζ) := by
      rw [weylSliceKernel_def, weylSliceKernel_def, hγ,
        abs_of_nonneg (mul_nonneg hk₀.le (abs_nonneg y)),
        show (weylVerticalWaveNumber 1 ζ * (k₀ * |y|) : ℝ) =
          (k₀ * weylVerticalWaveNumber 1 ζ) * |y| by ring, Complex.ofReal_mul]
      by_cases hγ0 : weylVerticalWaveNumber 1 ζ = 0
      · simp [hγ0]
      · push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hk₀.ne', Complex.ofReal_ne_zero.mpr hγ0]
    dsimp
    rw [hψ₁_apply, hK]
    ring
  rw [hLHS, hRHS]
  simpa only [abs_of_nonneg (mul_nonneg hk₀.le (abs_nonneg y))] using h1

/-- **Weyl's 1D Fourier-slice formula**: for `k₀ > 0`, `y ≠ 0`, and any Schwartz function
`ψ : 𝓢(ℝ, ℂ)` compactly supported strictly inside `(-k₀ / (2π), k₀ / (2π))`,
`∫ x, (i / 4) * H_0^{(1)}(k₀ √(x² + y²)) * 𝓕 ψ(x) = ∫ ξ, ψ(ξ) * weylSliceKernel k₀ y ξ`. -/
theorem integral_helmholtzFundSol2D_mul_fourier_eq {k₀ y : ℝ} (hk₀ : 0 < k₀) (hy : y ≠ 0)
    (ψ : 𝓢(ℝ, ℂ))
    (hsupp : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-(k₀ / (2 * Real.pi))) (k₀ / (2 * Real.pi))) :
    ∫ x : ℝ, (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * Real.sqrt (x ^ 2 + y ^ 2)) *
        (𝓕 ψ x) =
      ∫ ξ : ℝ, ψ ξ * weylSliceKernel k₀ y ξ := by
  let ψ' : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv ψ
  have hψ'_supp : tsupport (ψ' : ℝ → ℂ) ⊆ Ioo (-(k₀ / (2 * Real.pi))) (k₀ / (2 * Real.pi)) := by
    obtain ⟨b, _, _, hψb⟩ := exists_tsupport_subset_Icc_of_subset_Ioo
      (by positivity : 0 < k₀ / (2 * Real.pi)) hsupp
    exact (closure_minimal (fun ξ hζ ↦ by
      have hm := hψb (subset_tsupport _ (by simpa [ψ', Function.mem_support] using hζ))
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩ :
      Function.support (ψ' : ℝ → ℂ) ⊆ Icc (-b) b) isClosed_Icc).trans fun ξ hξ ↦
      ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hinv_eq : ∀ x : ℝ, 𝓕⁻ ψ' x = 𝓕 ψ x := fun x ↦ by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_comp_neg]
    exact congr_arg (fun f : ℝ → ℂ ↦ 𝓕 f x) (funext fun t ↦ by simp [ψ'])
  have hres := integral_helmholtzFundSol2D_mul_fourierInv_eq hk₀ hy ψ' hψ'_supp
  simp_rw [hinv_eq] at hres
  rw [hres, ← ((LinearIsometryEquiv.neg ℝ).measurePreserving.integral_comp
    (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding _)]
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp
    change ψ' (-ξ) * weylSliceKernel k₀ y (-ξ) = _
    simp [ψ'])

/-- **Angular-frequency Weyl 1D Fourier-slice formula**: for `k₀ > 0`, `y ≠ 0`, and any Schwartz
function `φ : 𝓢(ℝ, ℂ)` compactly supported strictly inside `(-k₀, k₀)`,
`∫ x, (i / 4) * H_0^{(1)}(k₀ √(x² + y²)) * (∫ η, exp(-i η x) * φ(η)) =
  ∫ η, φ(η) * (i * exp(i √(k₀² - η²) |y|) / (2 √(k₀² - η²)))`. -/
theorem integral_helmholtzFundSol2D_angular_eq {k₀ y : ℝ} (hk₀ : 0 < k₀) (hy : y ≠ 0)
    (φ : 𝓢(ℝ, ℂ)) (hsupp : tsupport (φ : ℝ → ℂ) ⊆ Ioo (-k₀) k₀) :
    ∫ x : ℝ, (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * Real.sqrt (x ^ 2 + y ^ 2)) *
        (∫ η : ℝ, Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) * φ η) =
      ∫ η : ℝ, φ η *
        (Complex.I * Complex.exp (Complex.I * ((Real.sqrt (k₀ ^ 2 - η ^ 2) * |y| : ℝ) : ℂ)) /
          (2 * (Real.sqrt (k₀ ^ 2 - η ^ 2) : ℂ))) := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (2 * Real.pi) (mul_ne_zero two_ne_zero Real.pi_ne_zero))) φ
  have hψ_apply : ∀ ξ : ℝ, ψ ξ = φ (2 * Real.pi * ξ) := fun ξ ↦ by simp [ψ, mul_comm]
  have hf_eq : ∀ x : ℝ, (∫ η : ℝ, Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) * φ η) =
      (2 * Real.pi : ℂ) * 𝓕 ψ x := fun x ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq',
      integral_eq_mul_integral_comp_mul_pos (by positivity : 0 < 2 * Real.pi)]
    push_cast
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp
    simp only [conj_trivial]
    rw [hψ_apply]
    push_cast
    ring_nf
  have h1 := integral_helmholtzFundSol2D_mul_fourier_eq hk₀ hy ψ
    (tsupport_comp_mul_subset_Ioo (by positivity) hk₀ (by field_simp [Real.pi_ne_zero]) hsupp)
  have hLHS : (∫ x : ℝ, (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * Real.sqrt (x ^ 2 + y ^ 2)) *
        (∫ η : ℝ, Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) * φ η)) =
      (2 * Real.pi : ℂ) * ∫ x : ℝ,
        (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * Real.sqrt (x ^ 2 + y ^ 2)) * (𝓕 ψ x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp
    rw [hf_eq x]
    ring
  have hRHS : (2 * Real.pi : ℂ) * ∫ ξ : ℝ, ψ ξ * weylSliceKernel k₀ y ξ =
      ∫ η : ℝ, φ η *
        (Complex.I * Complex.exp (Complex.I * ((Real.sqrt (k₀ ^ 2 - η ^ 2) * |y| : ℝ) : ℂ)) /
          (2 * (Real.sqrt (k₀ ^ 2 - η ^ 2) : ℂ))) := by
    rw [integral_eq_mul_integral_comp_mul_pos (f := fun η ↦ φ η *
        (Complex.I * Complex.exp (Complex.I * ((Real.sqrt (k₀ ^ 2 - η ^ 2) * |y| : ℝ) : ℂ)) /
          (2 * (Real.sqrt (k₀ ^ 2 - η ^ 2) : ℂ)))) (by positivity : 0 < 2 * Real.pi)]
    push_cast
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp
    rw [weylSliceKernel_def, hψ_apply, weylVerticalWaveNumber_def]
    push_cast
    rfl
  rw [hLHS, h1, hRHS]

/-! ### Section 3: Non-Vacuity and Propagating/Evanescent Sharpness Witnesses -/

/-- **Non-vacuity witness**: for every `k₀ > 0` and `y ≠ 0`, there exists a Schwartz function `ψ`
compactly supported strictly inside `(-k₀ / (2π), k₀ / (2π))` for which both sides of Weyl's
Fourier-slice identity are nonzero. -/
theorem exists_schwartz_tsupport_subset_and_weylSlice_ne_zero {k₀ y : ℝ} (hk₀ : 0 < k₀)
    (hy : y ≠ 0) :
    ∃ ψ : 𝓢(ℝ, ℂ),
      tsupport (ψ : ℝ → ℂ) ⊆ Ioo (-(k₀ / (2 * Real.pi))) (k₀ / (2 * Real.pi)) ∧
        ∫ x : ℝ, (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * Real.sqrt (x ^ 2 + y ^ 2)) *
            (𝓕 ψ x) ≠ 0 ∧
          ∫ ξ : ℝ, ψ ξ * weylSliceKernel k₀ y ξ ≠ 0 := by
  have hc : ContinuousOn (weylSliceKernel k₀ y) (ball 0 (k₀ / (2 * Real.pi))) := by
    rw [Real.ball_zero_eq_Ioo]
    intro ξ hξ
    obtain ⟨b, hb0, hblt⟩ := exists_between (abs_lt.mpr hξ : |ξ| < k₀ / (2 * Real.pi))
    exact ((continuousOn_weylSliceKernel hk₀ hblt y).continuousAt
      (Icc_mem_nhds (by linarith [abs_lt.mp hb0]) (by linarith [abs_lt.mp hb0]))).continuousWithinAt
  have hne0 : weylSliceKernel k₀ y 0 ≠ 0 := fun h0 ↦ by
    have hnorm := norm_weylSliceKernel (k₀ := k₀) (ξ := 0) (by simpa using hk₀) y
    rw [h0, norm_zero] at hnorm
    linarith [inv_pos.mpr
      (mul_pos two_pos (weylVerticalWaveNumber_pos (k₀ := k₀) (ξ := 0) (by simpa using hk₀)))]
  obtain ⟨ψ, hψ_supp, hψ_ne⟩ := exists_schwartz_ball_integral_mul_ne_zero
    (by positivity : 0 < k₀ / (2 * Real.pi)) hc hne0
  rw [Real.ball_zero_eq_Ioo] at hψ_supp
  exact ⟨ψ, hψ_supp,
    by rw [integral_helmholtzFundSol2D_mul_fourier_eq hk₀ hy ψ hψ_supp]; exact hψ_ne, hψ_ne⟩

/-- **Threshold singularity at the propagating-band edge**: as `ξ → (k₀ / (2π))⁻`, the Weyl slice
kernel norm `‖weylSliceKernel k₀ y ξ‖` diverges to `+∞`. -/
theorem tendsto_norm_weylSliceKernel_nhdsLT_atTop {k₀ : ℝ} (hk₀ : 0 < k₀) (y : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ‖weylSliceKernel k₀ y ξ‖) (𝓝[<] (k₀ / (2 * Real.pi))) atTop := by
  let a : ℝ := k₀ / (2 * Real.pi)
  have ha : 0 < a := by positivity
  have hband : ∀ ξ ∈ Ioo 0 a, |2 * Real.pi * ξ| < k₀ := fun ξ hξ ↦ by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [abs_mul, abs_of_pos h2pi, abs_of_pos hξ.1]
    exact (mul_lt_mul_of_pos_left hξ.2 h2pi).trans_eq (mul_div_cancel₀ k₀ h2pi.ne')
  refine Tendsto.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT ha) fun ξ hξ ↦
      (norm_weylSliceKernel (hband ξ hξ) y).symm)
    (Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_,
      Filter.mem_of_superset (Ioo_mem_nhdsLT ha) fun ξ hξ ↦
        mul_pos two_pos (weylVerticalWaveNumber_pos (hband ξ hξ))⟩))
  have h0 : 2 * Real.sqrt (k₀ ^ 2 - (2 * Real.pi * a) ^ 2) = 0 := by
    dsimp [a]
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    simp
  have hc : Continuous fun ξ ↦ 2 * Real.sqrt (k₀ ^ 2 - (2 * Real.pi * ξ) ^ 2) := by fun_prop
  exact h0 ▸ (hc.continuousAt.tendsto.congr
    (fun ξ ↦ by rw [← weylVerticalWaveNumber_def])).mono_left nhdsWithin_le_nhds

/-- **Evanescent-band contrast**: outside the closed propagating band (`k₀ < |2π ξ|`), the
truncated real-wavenumber kernel `weylSliceKernel k₀ y ξ` vanishes identically, whereas for `y > 0`
the genuine evanescent decay factor `exp(-√((2π ξ)² - k₀²) y)` lies strictly in `(0, 1)` and the
non-radiating growing exponential exceeds `1`. -/
theorem weylSliceKernel_eq_zero_and_evanescent_contrast {k₀ y ξ : ℝ} (hk₀ : 0 ≤ k₀)
    (hy : 0 < y) (hξ : k₀ < |2 * Real.pi * ξ|) :
    weylSliceKernel k₀ y ξ = 0 ∧
      Real.exp (-Real.sqrt ((2 * Real.pi * ξ) ^ 2 - k₀ ^ 2) * y) < 1 ∧
        1 < Real.exp (Real.sqrt ((2 * Real.pi * ξ) ^ 2 - k₀ ^ 2) * y) := by
  have hsq : k₀ ^ 2 < (2 * Real.pi * ξ) ^ 2 := by
    rw [← sq_abs (2 * Real.pi * ξ), ← sq_abs k₀, abs_of_nonneg hk₀]
    exact sq_lt_sq' (by linarith) hξ
  have hγ0 : weylVerticalWaveNumber k₀ ξ = 0 := by
    rw [weylVerticalWaveNumber_def, Real.sqrt_eq_zero_of_nonpos (by linarith)]
  have hs_pos : 0 < Real.sqrt ((2 * Real.pi * ξ) ^ 2 - k₀ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨?_, Real.exp_lt_one_iff.mpr (by nlinarith), Real.one_lt_exp_iff.mpr (by positivity)⟩
  rw [weylSliceKernel_def, hγ0]
  simp

end TemperedDistribution

end
