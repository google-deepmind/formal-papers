/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HeatKernel.PlanarLaplace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.PDE.HeatKernel.Smoothing

/-!
# Planar Heat-Kernel Radial Disk-Mass Representation and Two-Zone Splitting Bounds

This module establishes the radial disk-mass layer-cake formula and disk/exterior splitting bounds
for planar ($\dim_{\mathbb{R}} E = 2$) convolutions against `TauCeti.heatKernel`:

1. **Radial disk-mass layer-cake formula**:
   `MeasureTheory.heatKernel_convolution_two_eq_integral_ball` expressing $(K_t \star u)(x)$ for
   nonnegative $u \in L^1(E)$ as
   $(8\pi t^2)^{-1} \int_0^\infty r e^{-r^2/(4t)} \bigl(\int_{B(x, r)} u\bigr)\,\mathrm{d}r$.
2. **Two-zone disk and exterior splitting bounds**:
   `MeasureTheory.heatKernel_convolution_two_le_ball_mass_add_compl`,
   `MeasureTheory.heatKernel_convolution_two_le_bdd_add_ball_compl`,
   `MeasureTheory.heatKernel_convolution_two_le_of_bdd_split`, and the disk-mass lower bound
   `MeasureTheory.le_heatKernel_convolution_two_ball_mass`.
3. **Concrete unit-disk indicator witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `MeasureTheory.heatKernel_convolution_two_eq_integral_ball`:
  planar radial disk-mass representation of `heatKernel t ⋆ u`.
* `MeasureTheory.heatKernel_convolution_two_le_ball_mass_add_compl`,
  `MeasureTheory.heatKernel_convolution_two_le_bdd_add_ball_compl`,
  `MeasureTheory.heatKernel_convolution_two_le_of_bdd_split`,
  `MeasureTheory.le_heatKernel_convolution_two_ball_mass`:
  planar disk and exterior splitting bounds for `heatKernel t ⋆ u`.
* `MeasureTheory.le_heatKernel_convolution_one_indicator_unit_ball_two`,
  `MeasureTheory.norm_heatKernel_convolution_one_indicator_unit_ball_two_le`:
  concrete lower and upper convolution bounds on the unit open disk in `EuclideanSpace ℝ (Fin 2)`.

## References

* Patrick Maheux, *Upper bounds for the blow-up time of the 2-D parabolic-elliptic
  Patlak-Keller-Segel model of chemotaxis*, arXiv:2306.07076 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Module Real Set Topology TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal

/-! ### 1. Radial disk-mass layer-cake representation and disk/exterior splitting bounds -/

section PlanarDiskBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper: `y ↦ heatKernel t (x - y) * u y` is integrable in dimension 2 whenever `u` is
integrable and `0 < t`. -/
private lemma integrable_heatKernel_sub_mul (hdim : finrank ℝ E = 2) {t : ℝ} (ht : 0 < t)
    {u : E → ℝ} (hu_int : Integrable u) (x : E) :
    Integrable fun y : E ↦ heatKernel t (x - y) * u y := by
  have h4πt : (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) = (4 * π * t)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  refine (hu_int.norm.const_mul (4 * π * t)⁻¹).mono'
    (((contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
      hu_int.aestronglyMeasurable) ?_
  refine ae_of_all _ fun y ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos ht _).le]
  exact mul_le_mul_of_nonneg_right ((heatKernel_le ht _).trans_eq h4πt) (norm_nonneg _)

/-- Helper: in dimension 2, `∫ y in ball x R, heatKernel t (x - y) = 1 - exp (-R ^ 2 / (4 * t))`
for `0 < t` and `0 ≤ R`. -/
private lemma setIntegral_ball_heatKernel_sub_two (hdim : finrank ℝ E = 2) {t : ℝ} (ht : 0 < t)
    {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ∫ y in Metric.ball x R, heatKernel t (x - y) = 1 - exp (-R ^ 2 / (4 * t)) := by
  rw [← integral_indicator measurableSet_ball]
  have hind_eq : (Metric.ball x R).indicator (fun y ↦ heatKernel t (x - y)) =
      fun y ↦ (Metric.ball (0 : E) R).indicator (heatKernel t) (x - y) := by
    ext y
    by_cases hy : y ∈ Metric.ball x R
    · have hy0 : x - y ∈ Metric.ball (0 : E) R := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      simp [hy, hy0]
    · have hy0 : x - y ∉ Metric.ball (0 : E) R := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      simp [hy, hy0]
  rw [hind_eq,
    integral_sub_left_eq_self (fun z ↦ (Metric.ball (0 : E) R).indicator (heatKernel t) z)
      volume x,
    integral_indicator measurableSet_ball, integral_heatKernel_ball_two hdim ht hR]

/-- Helper: derivative of `s ↦ -(2 * t) * exp (-s ^ 2 / (4 * t))`. -/
private lemma hasDerivAt_neg_two_mul_exp {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(2 * t) * exp (-s ^ 2 / (4 * t)))
      (r * exp (-r ^ 2 / (4 * t))) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (4 * t)) (-r / (2 * t)) r := by
    have := (hasDerivAt_pow 2 r).neg.div_const (4 * t)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  refine (hsq.exp.const_mul (-(2 * t))).congr_deriv ?_
  have htne : t ≠ 0 := ht.ne'
  field_simp

/-- Helper: `s ↦ -(2 * t) * exp (-s ^ 2 / (4 * t))` tends to `0` at `+∞` for `0 < t`. -/
private lemma tendsto_neg_two_mul_exp {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ ↦ -(2 * t) * exp (-r ^ 2 / (4 * t))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2 / (4 * t)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
  have hexp : Tendsto (fun r : ℝ ↦ exp (-r ^ 2 / (4 * t))) atTop (𝓝 0) := by
    have h1 := tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hsq)
    refine h1.congr fun r ↦ ?_
    simp [neg_div]
  simpa using (tendsto_const_nhds (x := -(2 * t))).mul hexp

/-- Helper: improper integral of `r ↦ r * exp (-r ^ 2 / (4 * t))` on `Ioi a` for `0 ≤ a`. -/
private lemma integral_Ioi_mul_exp_sq {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ r * exp (-r ^ 2 / (4 * t))) (Ioi a) ∧
      ∫ r in Ioi a, r * exp (-r ^ 2 / (4 * t)) = 2 * t * exp (-a ^ 2 / (4 * t)) := by
  have hd : ∀ r ∈ Ici a, HasDerivAt (fun s : ℝ ↦ -(2 * t) * exp (-s ^ 2 / (4 * t)))
      (r * exp (-r ^ 2 / (4 * t))) r := fun r _ ↦ hasDerivAt_neg_two_mul_exp ht r
  have hnn : ∀ r ∈ Ioi a, 0 ≤ r * exp (-r ^ 2 / (4 * t)) :=
    fun r hr ↦ mul_nonneg (ha.trans_lt hr).le (exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn (tendsto_neg_two_mul_exp ht), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn (tendsto_neg_two_mul_exp ht)]
  ring

/-- **Planar radial disk-mass representation of `heatKernel t ⋆ u`.** In dimension `2`, for any
`0 < t`, nonnegative integrable `u : E → ℝ`, and `x : E`:
`(heatKernel t ⋆ u) x =
  (8 * π * t ^ 2)⁻¹ * ∫ r in Ioi 0, r * exp (-r ^ 2 / (4 * t)) * ∫ z in ball x r, u z`. -/
theorem heatKernel_convolution_two_eq_integral_ball (hdim : finrank ℝ E = 2)
    {t : ℝ} (ht : 0 < t) {u : E → ℝ} (hu_nn : ∀ y, 0 ≤ u y) (hu_int : Integrable u)
    (x : E) :
    (heatKernel t ⋆ u) x =
      (8 * π * t ^ 2)⁻¹ *
        ∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / (4 * t)) * ∫ z in Metric.ball x r, u z := by
  have h4πt : (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) = (4 * π * t)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  set c : ℝ := (8 * π * t ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  let u₀ : E → ℝ := hu_int.aestronglyMeasurable.mk u
  have hu₀_meas : Measurable u₀ := hu_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu_ae : u =ᵐ[volume] u₀ := hu_int.aestronglyMeasurable.ae_eq_mk
  have hu₀_nn : ∀ᵐ y ∂(volume : Measure E), 0 ≤ u₀ y :=
    hu_ae.mono fun y hy ↦ hy ▸ hu_nn y
  have hu₀_int : Integrable u₀ := hu_int.congr hu_ae
  let S_open : Set (E × ℝ) := {p : E × ℝ | ‖x - p.1‖ < p.2}
  have hS_meas : MeasurableSet S_open :=
    (isOpen_lt (continuous_norm.comp (continuous_const.sub continuous_fst))
      continuous_snd).measurableSet
  let Φ₀ : E → ℝ → ℝ := fun y r ↦
    if ‖x - y‖ < r then c * (r * exp (-r ^ 2 / (4 * t)) * u₀ y) else 0
  have hΦ₀_meas : Measurable (Function.uncurry Φ₀) := by
    have hfun : Function.uncurry Φ₀ = S_open.indicator
        (fun p : E × ℝ ↦ c * (p.2 * exp (-p.2 ^ 2 / (4 * t)) * u₀ p.1)) := by
      classical
      ext ⟨y, r⟩
      by_cases h : ‖x - y‖ < r
      · have hmem : (y, r) ∈ S_open := h; simp [Φ₀, h, hmem]
      · have hnmem : (y, r) ∉ S_open := h; simp [Φ₀, h, hnmem]
    rw [hfun]
    refine Measurable.indicator ?_ hS_meas
    refine measurable_const.mul ((measurable_snd.mul ?_).mul (hu₀_meas.comp measurable_fst))
    exact Real.measurable_exp.comp ((measurable_snd.pow_const 2).neg.div_const _)
  have hLHS : ∫⁻ y : E, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Φ₀ y r) =
      ENNReal.ofReal ((heatKernel t ⋆ u) x) := by
    have hinner : ∀ᵐ y ∂(volume : Measure E),
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Φ₀ y r) =
          ENNReal.ofReal (heatKernel t (x - y) * u₀ y) := by
      filter_upwards [hu₀_nn] with y hy0
      have hind : (fun r : ℝ ↦ ENNReal.ofReal (Φ₀ y r)) =
          (Ioi ‖x - y‖).indicator
            (fun r ↦ ENNReal.ofReal (c * u₀ y * (r * exp (-r ^ 2 / (4 * t))))) := by
        ext r
        by_cases hr : ‖x - y‖ < r
        · simp only [Φ₀, hr, ↓reduceIte, mem_Ioi, indicator_of_mem]
          congr 1
          ring
        · simp [Φ₀, hr]
      rw [hind, setLIntegral_indicator measurableSet_Ioi,
        Ioi_inter_Ioi, max_eq_left (norm_nonneg _)]
      obtain ⟨hint_base, hint_val⟩ := integral_Ioi_mul_exp_sq ht (norm_nonneg (x - y))
      have hint_r : IntegrableOn (fun r : ℝ ↦ c * u₀ y * (r * exp (-r ^ 2 / (4 * t))))
          (Ioi ‖x - y‖) := hint_base.const_mul _
      have hnn_r : ∀ r ∈ Ioi ‖x - y‖,
          0 ≤ c * u₀ y * (r * exp (-r ^ 2 / (4 * t))) := fun r hr ↦
        mul_nonneg (mul_nonneg hc_pos.le hy0)
          (mul_nonneg ((norm_nonneg _).trans_lt hr).le (exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r
            (ae_restrict_of_forall_mem measurableSet_Ioi hnn_r),
        integral_const_mul, hint_val]
      congr 1
      rw [heatKernel_apply, h4πt]
      have hpi : π ≠ 0 := pi_ne_zero
      have htne : t ≠ 0 := ht.ne'
      dsimp only [c]
      field_simp
      ring
    rw [lintegral_congr_ae hinner]
    have hint_K := integrable_heatKernel_sub_mul hdim ht hu₀_int x
    have hnn_K : ∀ᵐ y ∂(volume : Measure E), 0 ≤ heatKernel t (x - y) * u₀ y :=
      hu₀_nn.mono fun y hy0 ↦ mul_nonneg (heatKernel_pos ht _).le hy0
    rw [← ofReal_integral_eq_lintegral_ofReal hint_K hnn_K]
    congr 1
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul]
    exact integral_congr_ae (hu_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hRHS : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y : E, ENNReal.ofReal (Φ₀ y r) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (c * (r * exp (-r ^ 2 / (4 * t)) *
        ∫ z in Metric.ball x r, u z)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    have hind : (fun y : E ↦ ENNReal.ofReal (Φ₀ y r)) =
        (Metric.ball x r).indicator
          (fun y ↦ ENNReal.ofReal (c * r * exp (-r ^ 2 / (4 * t)) * u₀ y)) := by
      ext y
      by_cases hy : y ∈ Metric.ball x r
      · have hxy : ‖x - y‖ < r := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hy
        simp only [Φ₀, hy, hxy, ↓reduceIte, indicator_of_mem]
        congr 1
        ring
      · have hxy : ¬ ‖x - y‖ < r := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hy
        simp [Φ₀, hy, hxy]
    rw [hind, lintegral_indicator measurableSet_ball]
    have hint_y : IntegrableOn (fun y : E ↦ c * r * exp (-r ^ 2 / (4 * t)) * u₀ y)
        (Metric.ball x r) := (hu₀_int.integrableOn).const_mul _
    have hnn_y : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)),
        0 ≤ c * r * exp (-r ^ 2 / (4 * t)) * u₀ y := by
      filter_upwards [ae_restrict_of_ae hu₀_nn] with y hy0
      exact mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le hr.le) (exp_pos _).le) hy0
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y, integral_const_mul]
    have hset : ∫ z in Metric.ball x r, u₀ z = ∫ z in Metric.ball x r, u z := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hu_ae] with z hz _
      exact hz.symm
    rw [hset]
    congr 1
    ring
  have hmeas_uncurry : Measurable (Function.uncurry fun y r ↦ ENNReal.ofReal (Φ₀ y r)) :=
    hΦ₀_meas.ennreal_ofReal
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure E))
    (ν := volume.restrict (Ioi (0 : ℝ))) hmeas_uncurry.aemeasurable
  have hlint_eq : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (c * (r * exp (-r ^ 2 / (4 * t)) *
      ∫ z in Metric.ball x r, u z)) = ENNReal.ofReal ((heatKernel t ⋆ u) x) :=
    hRHS.symm.trans (hswap.symm.trans hLHS)
  have hmono : Monotone (fun r : ℝ ↦ ∫ z in Metric.ball x r, u z) := fun r₁ r₂ h₁₂ ↦
    setIntegral_mono_set hu_int.integrableOn (ae_of_all _ hu_nn)
      (Eventually.of_forall fun _ hz ↦ Metric.ball_subset_ball h₁₂ hz)
  have hmeas_ball : AEStronglyMeasurable (fun r : ℝ ↦ c * (r * exp (-r ^ 2 / (4 * t)) *
      ∫ z in Metric.ball x r, u z)) (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_const.mul ((measurable_id.mul (Real.measurable_exp.comp
      ((measurable_id.pow_const 2).neg.div_const _))).mul hmono.measurable)).aestronglyMeasurable
  have hnn_ball : ∀ r ∈ Ioi (0 : ℝ),
      0 ≤ c * (r * exp (-r ^ 2 / (4 * t)) * ∫ z in Metric.ball x r, u z) := fun r hr ↦
    mul_nonneg hc_pos.le (mul_nonneg (mul_nonneg hr.le (exp_pos _).le)
      (setIntegral_nonneg measurableSet_ball fun z _ ↦ hu_nn z))
  have hfin : ∫⁻ r in Ioi (0 : ℝ),
      ‖c * (r * exp (-r ^ 2 / (4 * t)) * ∫ z in Metric.ball x r, u z)‖ₑ < ⊤ := by
    have hcongr : ∫⁻ r in Ioi (0 : ℝ),
        ‖c * (r * exp (-r ^ 2 / (4 * t)) * ∫ z in Metric.ball x r, u z)‖ₑ =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (c * (r * exp (-r ^ 2 / (4 * t)) *
          ∫ z in Metric.ball x r, u z)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ Real.eNorm_eq_ofReal (hnn_ball r hr)
    rw [hcongr, hlint_eq]
    exact ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal ⟨hmeas_ball, hfin⟩
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn_ball)] at hlint_eq
  have hconv_nn : 0 ≤ (heatKernel t ⋆ u) x := by
    rw [convolution_lsmul_swap]
    exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos ht _).le (hu_nn y)
  have hint_nonneg : 0 ≤ ∫ r in Ioi (0 : ℝ),
      c * (r * exp (-r ^ 2 / (4 * t)) * ∫ z in Metric.ball x r, u z) :=
    setIntegral_nonneg measurableSet_Ioi hnn_ball
  have hval := (ENNReal.ofReal_eq_ofReal_iff hint_nonneg hconv_nn).mp hlint_eq
  rw [integral_const_mul] at hval
  exact hval.symm

/-- Helper: exterior-disk bound for `heatKernel t (x - y) * u y` in dimension 2. -/
private lemma setIntegral_compl_ball_heatKernel_mul_le (hdim : finrank ℝ E = 2) {t : ℝ}
    (ht : 0 < t) {R : ℝ} (hR : 0 ≤ R) {u : E → ℝ} (hu_nn : ∀ y, 0 ≤ u y)
    (hu_int : Integrable u) (x : E) :
    ∫ y in (Metric.ball x R)ᶜ, heatKernel t (x - y) * u y ≤
      (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * ∫ z in (Metric.ball x R)ᶜ, u z := by
  have h4πt : (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) = (4 * π * t)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  have hint := integrable_heatKernel_sub_mul hdim ht hu_int x
  rw [← integral_const_mul]
  refine setIntegral_mono_on hint.integrableOn (hu_int.integrableOn.const_mul _)
    measurableSet_ball.compl fun y hy ↦ ?_
  rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
  have hK_le : heatKernel t (x - y) ≤ (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) := by
    rw [heatKernel_apply, h4πt]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hR, abs_of_nonneg (norm_nonneg _)])
  exact mul_le_mul_of_nonneg_right hK_le (hu_nn y)

/-- **Planar disk/complement mass upper bound for `heatKernel t ⋆ u`.** For `finrank ℝ E = 2`,
`0 < t`, `0 ≤ R`, and nonnegative integrable `u : E → ℝ`:
`(heatKernel t ⋆ u) x ≤
  ((4 * π * t)⁻¹ * ∫ z in ball x R, u z) +
    (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * ∫ z in (ball x R)ᶜ, u z`. -/
theorem heatKernel_convolution_two_le_ball_mass_add_compl (hdim : finrank ℝ E = 2)
    {t : ℝ} (ht : 0 < t) {R : ℝ} (hR : 0 ≤ R) {u : E → ℝ} (hu_nn : ∀ y, 0 ≤ u y)
    (hu_int : Integrable u) (x : E) :
    (heatKernel t ⋆ u) x ≤
      ((4 * π * t)⁻¹ * ∫ z in Metric.ball x R, u z) +
        (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * ∫ z in (Metric.ball x R)ᶜ, u z := by
  have h4πt : (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) = (4 * π * t)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  have hint := integrable_heatKernel_sub_mul hdim ht hu_int x
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  rw [← integral_add_compl (measurableSet_ball (x := x) (ε := R)) hint]
  have h1 : ∫ y in Metric.ball x R, heatKernel t (x - y) * u y ≤
      (4 * π * t)⁻¹ * ∫ z in Metric.ball x R, u z := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint.integrableOn (hu_int.integrableOn.const_mul _)
      measurableSet_ball fun y _ ↦ ?_
    exact mul_le_mul_of_nonneg_right ((heatKernel_le ht _).trans_eq h4πt) (hu_nn y)
  exact add_le_add h1 (setIntegral_compl_ball_heatKernel_mul_le hdim ht hR hu_nn hu_int x)

/-- **Planar $L^\infty$-disk / $L^1$-exterior upper bound for `heatKernel t ⋆ u`.** If `0 ≤ u`,
`u ≤ M` on `ball x R`, and `Integrable u`, then
`(heatKernel t ⋆ u) x ≤
  M * (1 - exp (-R ^ 2 / (4 * t))) +
    (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * ∫ z in (ball x R)ᶜ, u z`. -/
theorem heatKernel_convolution_two_le_bdd_add_ball_compl (hdim : finrank ℝ E = 2)
    {t : ℝ} (ht : 0 < t) {R M : ℝ} (hR : 0 ≤ R) {u : E → ℝ} (hu_nn : ∀ y, 0 ≤ u y)
    (hu_int : Integrable u) {x : E} (huM : ∀ y ∈ Metric.ball x R, u y ≤ M) :
    (heatKernel t ⋆ u) x ≤
      M * (1 - exp (-R ^ 2 / (4 * t))) +
        (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * ∫ z in (Metric.ball x R)ᶜ, u z := by
  have hint := integrable_heatKernel_sub_mul hdim ht hu_int x
  have hintK : IntegrableOn (fun y : E ↦ heatKernel t (x - y)) (Metric.ball x R) :=
    ((integrable_heatKernel ht).comp_sub_left x).integrableOn
  have hball_eq := setIntegral_ball_heatKernel_sub_two hdim ht hR x
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  rw [← integral_add_compl (measurableSet_ball (x := x) (ε := R)) hint]
  have h1 : ∫ y in Metric.ball x R, heatKernel t (x - y) * u y ≤
      M * (1 - exp (-R ^ 2 / (4 * t))) := by
    calc ∫ y in Metric.ball x R, heatKernel t (x - y) * u y
        ≤ ∫ y in Metric.ball x R, heatKernel t (x - y) * M := by
          refine setIntegral_mono_on hint.integrableOn (hintK.mul_const M)
            measurableSet_ball fun y hy ↦
              mul_le_mul_of_nonneg_left (huM y hy) (heatKernel_pos ht _).le
      _ = M * ∫ y in Metric.ball x R, heatKernel t (x - y) := by
          rw [integral_mul_const, mul_comm]
      _ = M * (1 - exp (-R ^ 2 / (4 * t))) := by rw [hball_eq]
  exact add_le_add h1 (setIntegral_compl_ball_heatKernel_mul_le hdim ht hR hu_nn hu_int x)

/-- **Planar two-zone $L^\infty$ bound for `heatKernel t ⋆ u`.** If `‖u‖ ≤ M₁` on `ball x R`
and `‖u‖ ≤ M₂` on `(ball x R)ᶜ`, then
`‖(heatKernel t ⋆ u) x‖ ≤ (1 - exp (-R ^ 2 / (4 * t))) * M₁ + exp (-R ^ 2 / (4 * t)) * M₂`. -/
theorem heatKernel_convolution_two_le_of_bdd_split (hdim : finrank ℝ E = 2)
    {t : ℝ} (ht : 0 < t) {R M₁ M₂ : ℝ} (hR : 0 ≤ R) {u : E → ℝ} {x : E}
    (h1 : ∀ y ∈ Metric.ball x R, ‖u y‖ ≤ M₁)
    (h2 : ∀ y ∈ (Metric.ball x R)ᶜ, ‖u y‖ ≤ M₂) :
    ‖(heatKernel t ⋆ u) x‖ ≤
      (1 - exp (-R ^ 2 / (4 * t))) * M₁ + exp (-R ^ 2 / (4 * t)) * M₂ := by
  classical
  let w : E → ℝ := fun y ↦ heatKernel t (x - y) *
    (if y ∈ Metric.ball x R then M₁ else M₂)
  have hK_int : Integrable (fun y : E ↦ heatKernel t (x - y)) :=
    (integrable_heatKernel ht).comp_sub_left x
  have hw_int : Integrable w := by
    refine (hK_int.const_mul (max |M₁| |M₂|)).mono' ?_ ?_
    · have hK_meas : AEStronglyMeasurable (fun y : E ↦ heatKernel t (x - y)) volume :=
        (contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      exact hK_meas.mul
        (Measurable.ite measurableSet_ball measurable_const measurable_const).aestronglyMeasurable
    · refine ae_of_all _ fun y ↦ ?_
      dsimp only [w]
      rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos ht _).le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (heatKernel_pos ht _).le
      split_ifs
      · exact (Real.norm_eq_abs M₁).symm ▸ le_max_left _ _
      · exact (Real.norm_eq_abs M₂).symm ▸ le_max_right _ _
  have hball_eq := setIntegral_ball_heatKernel_sub_two hdim ht hR x
  have hcompl_eq : ∫ y in (Metric.ball x R)ᶜ, heatKernel t (x - y) =
      exp (-R ^ 2 / (4 * t)) := by
    rw [setIntegral_compl measurableSet_ball hK_int,
      integral_sub_left_eq_self (heatKernel t) volume x, integral_heatKernel ht,
      hball_eq]
    ring
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  refine (norm_integral_le_of_norm_le hw_int ?_).trans_eq ?_
  · refine ae_of_all _ fun y ↦ ?_
    dsimp only [w]
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos ht _).le]
    refine mul_le_mul_of_nonneg_left ?_ (heatKernel_pos ht _).le
    split_ifs with hy
    · exact h1 y hy
    · exact h2 y hy
  · rw [← integral_add_compl (measurableSet_ball (x := x) (ε := R)) hw_int]
    have hL : ∫ y in Metric.ball x R, w y = (1 - exp (-R ^ 2 / (4 * t))) * M₁ := by
      have hcongr : ∫ y in Metric.ball x R, w y =
          ∫ y in Metric.ball x R, heatKernel t (x - y) * M₁ :=
        setIntegral_congr_fun measurableSet_ball fun y hy ↦ by
          dsimp only [w]
          simp [hy]
      rw [hcongr, integral_mul_const, hball_eq]
    have hR' : ∫ y in (Metric.ball x R)ᶜ, w y = exp (-R ^ 2 / (4 * t)) * M₂ := by
      have hcongr : ∫ y in (Metric.ball x R)ᶜ, w y =
          ∫ y in (Metric.ball x R)ᶜ, heatKernel t (x - y) * M₂ :=
        setIntegral_congr_fun measurableSet_ball.compl fun y (hy : y ∉ Metric.ball x R) ↦ by
          dsimp only [w]
          simp [hy]
      rw [hcongr, integral_mul_const, hcompl_eq]
    rw [hL, hR']

/-- **Planar disk-mass lower bound for `heatKernel t ⋆ u`.** For `finrank ℝ E = 2`, `0 < t`,
`0 ≤ R`, and nonnegative integrable `u : E → ℝ`:
`(4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * ∫ z in ball x R, u z ≤ (heatKernel t ⋆ u) x`. -/
theorem le_heatKernel_convolution_two_ball_mass (hdim : finrank ℝ E = 2)
    {t : ℝ} (ht : 0 < t) {R : ℝ} (hR : 0 ≤ R) {u : E → ℝ} (hu_nn : ∀ y, 0 ≤ u y)
    (hu_int : Integrable u) (x : E) :
    (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * ∫ z in Metric.ball x R, u z ≤
      (heatKernel t ⋆ u) x := by
  have h4πt : (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) = (4 * π * t)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  have hint := integrable_heatKernel_sub_mul hdim ht hu_int x
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  calc (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * ∫ z in Metric.ball x R, u z
      = ∫ z in Metric.ball x R, (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) * u z := by
        rw [integral_const_mul]
    _ ≤ ∫ y in Metric.ball x R, heatKernel t (x - y) * u y := by
        refine setIntegral_mono_on (hu_int.integrableOn.const_mul _) hint.integrableOn
          measurableSet_ball fun y hy ↦ ?_
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
        have hK_ge : (4 * π * t)⁻¹ * exp (-R ^ 2 / (4 * t)) ≤ heatKernel t (x - y) := by
          rw [heatKernel_apply, h4πt]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
          rw [neg_div, neg_div, neg_le_neg_iff]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR]; exact hy.le)
        exact mul_le_mul_of_nonneg_right hK_ge (hu_nn y)
    _ ≤ ∫ y : E, heatKernel t (x - y) * u y :=
        setIntegral_le_integral hint (ae_of_all _ fun y ↦
          mul_nonneg (heatKernel_pos ht _).le (hu_nn y))

end PlanarDiskBounds

/-! ### 2. Concrete unit-disk indicator witnesses -/

section Witnesses

/-- Positive lower-bound witness: for the indicator `u` of the unit open disk `ball 0 1` in
`EuclideanSpace ℝ (Fin 2)`, `(4 : ℝ)⁻¹ * exp (-(4 : ℝ)⁻¹) ≤ (heatKernel 1 ⋆ u) 0`. -/
theorem le_heatKernel_convolution_one_indicator_unit_ball_two :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun _ ↦ 1
    (4 : ℝ)⁻¹ * exp (-(4 : ℝ)⁻¹) ≤ (heatKernel 1 ⋆ u) 0 := by
  intro u
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hu_nn : ∀ y, 0 ≤ u y := fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hu_int : Integrable u :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (hs := measure_ball_lt_top.ne))
  have hle := le_heatKernel_convolution_two_ball_mass hdim one_pos zero_le_one hu_nn hu_int 0
  have hint_ball : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, u z = π := by
    rw [setIntegral_indicator measurableSet_ball, inter_self, setIntegral_const, smul_eq_mul,
      mul_one]
    have hvol := InnerProductSpace.volume_ball_of_dim_even
      (E := EuclideanSpace ℝ (Fin 2)) (k := 1) (by omega) 0 1
    simp only [ENNReal.ofReal_one, one_pow, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      one_mul] at hvol
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal pi_nonneg]
  refine (le_of_eq ?_).trans hle
  rw [hint_ball]
  have hpi : π ≠ 0 := pi_ne_zero
  norm_num
  field_simp

/-- Two-zone upper-bound witness: for the indicator `u` of the unit open disk `ball 0 1` in
`EuclideanSpace ℝ (Fin 2)`, `‖(heatKernel 1 ⋆ u) 0‖ ≤ 1 - exp (-(4 : ℝ)⁻¹)`. -/
theorem norm_heatKernel_convolution_one_indicator_unit_ball_two_le :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun _ ↦ 1
    ‖(heatKernel 1 ⋆ u) 0‖ ≤ 1 - exp (-(4 : ℝ)⁻¹) := by
  intro u
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h1 : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖u y‖ ≤ 1 := fun y hy ↦ by
    simp [u, hy]
  have h2 : ∀ y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ, ‖u y‖ ≤ 0 := fun y hy ↦ by
    have hny : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := hy
    simp [u, hny]
  have hle := heatKernel_convolution_two_le_of_bdd_split hdim one_pos zero_le_one h1 h2
  refine hle.trans_eq ?_
  norm_num

end Witnesses

end MeasureTheory
