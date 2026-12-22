module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Fourier.FourierTransform

import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Integrable
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Spatial Fourier Transform, Nonautonomous Frequency ODE, and Wave Synthesis

This module provides the Fourier-analytic and ODE machinery needed to construct global smooth and
strong Sobolev solutions to `u_{tt} - a(t)^2 u_{xx} = 0` for positive `C¹` `a : [0, ∞) → (0, ∞)`
and `u₀, u₁ ∈ C₀^∞(ℝ)`.

## Main declarations

* `extendPosWaveSpeed`, `contDiff_extendPosWaveSpeed`, `deriv_extendPosWaveSpeed_of_nonneg`
* `angularFourier`, `angularFourier_eq_fourier`, `conj_angularFourier`,
  `exists_one_add_abs_pow_mul_norm_angularFourier_le`
* `freqWaveJet`, `freqWaveMode`, `freqWaveModeVel`, `contDiff_freqWaveMode_time`,
  `eq_freqWaveMode_of_ode`, `continuous_freqWaveMode`, `freqModeScale`, `norm_freqWaveModeVel_le`,
  `abs_mul_norm_freqWaveMode_le`, `norm_freqWaveMode_le`, `norm_deriv_freqWaveModeVel_le`,
  `exists_dom_freqWaveMode`
* `fourierWaveSynth`, `contDiff_fourierWaveSynth`, `contDiff_fourierWaveSynth_space`,
  `fourierWaveSynth_wave_pde`, `fourierWaveSynth_zero`, `deriv_fourierWaveSynth_zero`,
  `memLp_iteratedDeriv_fourierWaveSynth`, `continuous_toLp_iteratedDeriv_fourierWaveSynth`,
  `hasDerivAt_toLp_iteratedDeriv_*`

## References

* Ryo Ikehata, *Some attempts on $L^{2}$ boundedness for 1-D wave equations with time variable
  coeffecients*, arXiv:2309.05986 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal FourierTransform Interval NNReal

namespace TimeVarWave

/-! ### 1. `C¹` Positive Extension from `[0, ∞)` to `ℝ` -/

section WaveSpeedExtension

/-- Positive `C¹` extension of a positive wave speed `a : ℝ → ℝ` from `[0, ∞)` to `ℝ`, given for
`t < 0` by `a 0 * exp ((derivWithin a (Ici 0) 0 / a 0) * t)`. -/
def extendPosWaveSpeed (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then a t else a 0 * Real.exp ((derivWithin a (Ici 0) 0 / a 0) * t)

/-- Defining equality for `extendPosWaveSpeed`. -/
theorem extendPosWaveSpeed_def (a : ℝ → ℝ) (t : ℝ) :
    extendPosWaveSpeed a t =
      if 0 ≤ t then a t else a 0 * Real.exp ((derivWithin a (Ici 0) 0 / a 0) * t) := rfl

/-- On `[0, ∞)`, `extendPosWaveSpeed a` agrees with `a`. -/
@[simp, grind =]
theorem extendPosWaveSpeed_of_nonneg (a : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extendPosWaveSpeed a t = a t := by simp [extendPosWaveSpeed_def, ht]

/-- On `(-∞, 0)`, `extendPosWaveSpeed a` is the exponential match at `0`. -/
@[simp, grind =]
theorem extendPosWaveSpeed_of_neg (a : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    extendPosWaveSpeed a t = a 0 * Real.exp ((derivWithin a (Ici 0) 0 / a 0) * t) := by
  simp [extendPosWaveSpeed_def, not_le.mpr ht]

/-- A positive wave speed on `[0, ∞)` extends to a strictly positive function on `ℝ`. -/
theorem extendPosWaveSpeed_pos {a : ℝ → ℝ} (ha_pos : ∀ t ≥ 0, 0 < a t) (t : ℝ) :
    0 < extendPosWaveSpeed a t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [extendPosWaveSpeed_of_nonneg a ht]; exact ha_pos t ht
  · rw [extendPosWaveSpeed_of_neg a ht]; exact mul_pos (ha_pos 0 le_rfl) (Real.exp_pos _)

private lemma hasDerivAt_extendPosWaveSpeed_of_nonneg {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (extendPosWaveSpeed a) (derivWithin a (Ici 0) t) t := by
  have ha_diff : DifferentiableOn ℝ a (Ici 0) := ha.differentiableOn one_ne_zero
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hright : HasDerivWithinAt (extendPosWaveSpeed a) (derivWithin a (Ici 0) 0) (Ici 0) 0 :=
      (ha_diff 0 self_mem_Ici).hasDerivWithinAt.congr
        (fun s hs ↦ extendPosWaveSpeed_of_nonneg a hs) (extendPosWaveSpeed_of_nonneg a le_rfl)
    have hg0 : HasDerivAt (fun s ↦ a 0 * Real.exp ((derivWithin a (Ici 0) 0 / a 0) * s))
        (derivWithin a (Ici 0) 0) 0 := by
      have ha0 : a 0 ≠ 0 := (ha_pos 0 le_rfl).ne'
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul
        (derivWithin a (Ici 0) 0 / a 0)).exp).const_mul (a 0)
      simpa only [id_eq, mul_zero, Real.exp_zero, mul_one, one_mul, mul_div_cancel₀ _ ha0] using h
    have hleft : HasDerivWithinAt (extendPosWaveSpeed a) (derivWithin a (Ici 0) 0) (Iic 0) 0 :=
      hg0.hasDerivWithinAt.congr (fun s hs ↦ by
        rcases eq_or_lt_of_le hs with rfl | hs_neg <;>
          simp [extendPosWaveSpeed_of_nonneg, extendPosWaveSpeed_of_neg, *])
        (by simp [extendPosWaveSpeed_of_nonneg])
    simpa [Iic_union_Ici] using hleft.union hright
  · have hmem : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht_pos
    exact ((ha_diff t ht).hasDerivWithinAt.hasDerivAt hmem).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun s hs ↦ extendPosWaveSpeed_of_nonneg a hs)

/-- Extending a positive `C¹` wave speed on `[0, ∞)` yields a `C¹` function on `ℝ`. -/
theorem contDiff_extendPosWaveSpeed {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) : ContDiff ℝ 1 (extendPosWaveSpeed a) := by
  let d0 := derivWithin a (Ici 0) 0
  let g' : ℝ → ℝ := fun t ↦ d0 * Real.exp ((d0 / a 0) * t)
  have hdiff_neg : ∀ t < (0 : ℝ), HasDerivAt (extendPosWaveSpeed a) (g' t) t := fun t ht ↦ by
    have ha0 : a 0 ≠ 0 := (ha_pos 0 le_rfl).ne'
    have hg : HasDerivAt (fun s ↦ a 0 * Real.exp ((d0 / a 0) * s)) (g' t) t := by
      dsimp only [g']
      convert (((hasDerivAt_id' t).const_mul (d0 / a 0)).exp).const_mul (a 0) using 1
      field_simp
    exact hg.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
      extendPosWaveSpeed_of_neg a hs)
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · exact (hasDerivAt_extendPosWaveSpeed_of_nonneg ha ha_pos ht).differentiableAt
    · exact (hdiff_neg t ht).differentiableAt, ?_⟩
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_
    ((ha.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).congr fun t ht ↦
      (hasDerivAt_extendPosWaveSpeed_of_nonneg ha ha_pos ht).deriv)
    isClosed_Iic isClosed_Ici
  refine (by fun_prop : Continuous g').continuousOn.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht with rfl | ht_neg
  · simpa [g', d0] using (hasDerivAt_extendPosWaveSpeed_of_nonneg ha ha_pos le_rfl).deriv
  · exact (hdiff_neg t ht_neg).deriv

/-- On `[0, ∞)`, `deriv (extendPosWaveSpeed a) t = derivWithin a (Ici 0) t`. -/
theorem deriv_extendPosWaveSpeed_of_nonneg {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {t : ℝ} (ht : 0 ≤ t) :
    deriv (extendPosWaveSpeed a) t = derivWithin a (Ici 0) t :=
  (hasDerivAt_extendPosWaveSpeed_of_nonneg ha ha_pos ht).deriv

end WaveSpeedExtension

/-! ### 2. Angular Spatial Fourier Transform and Nonautonomous Frequency ODE -/

section AngularFourier

/-- Angular-frequency spatial Fourier transform `∫ e^{-i x ξ} f(x) dx` of `f : ℝ → ℝ`. -/
def angularFourier (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(↑(x * ξ) * Complex.I)) * (f x : ℂ)

/-- Defining equality for `angularFourier`. -/
theorem angularFourier_def (f : ℝ → ℝ) (ξ : ℝ) :
    angularFourier f ξ = ∫ x : ℝ, Complex.exp (-(↑(x * ξ) * Complex.I)) * (f x : ℂ) := rfl

/-- Relation between `angularFourier` and Mathlib's normalized Fourier transform `𝓕`. -/
theorem angularFourier_eq_fourier (f : ℝ → ℝ) (ξ : ℝ) :
    angularFourier f ξ = 𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ * ξ) := by
  rw [angularFourier_def]
  simpa only [inner_apply, RCLike.conj_to_real, smul_eq_mul, mul_comm ξ] using
    TauCeti.integral_exp_smul_eq_fourier (fun x : ℝ ↦ (f x : ℂ)) ξ

/-- Hermitian conjugation symmetry of `angularFourier` for real-valued `f`. -/
theorem conj_angularFourier (f : ℝ → ℝ) (ξ : ℝ) :
    starRingEnd ℂ (angularFourier f ξ) = angularFourier f (-ξ) := by
  rw [angularFourier_def, angularFourier_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [← Complex.exp_conj, mul_neg])

/-- The angular Fourier transform of an integrable function is continuous. -/
theorem continuous_angularFourier {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous (angularFourier f) := by
  rw [show angularFourier f = fun ξ ↦ 𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ * ξ) from
    funext (angularFourier_eq_fourier f)]
  exact hf.ofReal.continuous_fourier.comp (continuous_const.mul continuous_id)

/-- Rapid polynomial decay of `angularFourier f` for smooth compactly supported `f : ℝ → ℝ`. -/
theorem exists_one_add_abs_pow_mul_norm_angularFourier_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, (1 + |ξ|) ^ k * ‖angularFourier f ξ‖ ≤ C := by
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le
    (Complex.ofRealCLM.contDiff.comp hf) (hsupp.comp_left Complex.ofReal_zero) k
  refine ⟨max ((2 * Real.pi) ^ k * C) 1, by positivity, fun ξ ↦ ?_⟩
  have hle : 1 + |ξ| ≤ (2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ * ξ‖) := by
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos Real.two_pi_pos, mul_add, ← mul_assoc,
      mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    linarith [Real.two_le_pi]
  have hpow : (1 + |ξ|) ^ k ≤ (2 * Real.pi) ^ k * (1 + ‖(2 * Real.pi)⁻¹ * ξ‖) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle k
  rw [angularFourier_eq_fourier]
  calc (1 + |ξ|) ^ k * ‖𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ * ξ)‖
      ≤ (2 * Real.pi) ^ k * ((1 + ‖(2 * Real.pi)⁻¹ * ξ‖) ^ k *
          ‖𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ * ξ)‖) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (2 * Real.pi) ^ k * C := mul_le_mul_of_nonneg_left (hC _) (by positivity)
    _ ≤ max ((2 * Real.pi) ^ k * C) 1 := le_max_left _ _

end AngularFourier

section FreqWaveODE

private lemma freqField_continuous {aTilde : ℝ → ℝ} (ha : Continuous aTilde) (ξ : ℝ) :
    Continuous (uncurry fun s (p : ℂ × ℂ) ↦ (p.2, -((aTilde s ^ 2 * ξ ^ 2 : ℝ) • p.1))) :=
  (continuous_snd.comp continuous_snd).prodMk
    ((((ha.comp continuous_fst).pow 2).mul continuous_const).smul
      (continuous_fst.comp continuous_snd)).neg

private lemma exists_lip_freqField_on_Icc {aTilde : ℝ → ℝ} (ha : Continuous aTilde)
    (a b ξ : ℝ) : ∃ K : ℝ, ∀ τ ∈ Icc a b, ∀ p q : ℂ × ℂ,
      ‖((p.2, -((aTilde τ ^ 2 * ξ ^ 2 : ℝ) • p.1)) : ℂ × ℂ) -
          (q.2, -((aTilde τ ^ 2 * ξ ^ 2 : ℝ) • q.1))‖ ≤ K * ‖p - q‖ := by
  by_cases hab : a ≤ b
  · obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
    refine ⟨max 1 (A ^ 2 * ξ ^ 2), fun τ hτ p q ↦ ?_⟩
    rw [show ((p.2, -((aTilde τ ^ 2 * ξ ^ 2 : ℝ) • p.1)) : ℂ × ℂ) -
        (q.2, -((aTilde τ ^ 2 * ξ ^ 2 : ℝ) • q.1)) =
      (p.2 - q.2, -((aTilde τ ^ 2 * ξ ^ 2 : ℝ) • (p.1 - q.1))) by
        ext <;> [simp; (simp [Complex.real_smul]; ring)], Prod.norm_def, max_le_iff]
    have haτ : aTilde τ ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs (aTilde τ), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA τ hτ) 2
    refine ⟨(le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _)), ?_⟩
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : aTilde τ ^ 2 * ξ ^ 2 * ‖p.1 - q.1‖ ≤ A ^ 2 * ξ ^ 2 * ‖p - q‖ := by
      gcongr; exact le_max_left _ _
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact ⟨0, fun τ hτ _ _ ↦ False.elim (hab (hτ.1.trans hτ.2))⟩

/-- Phase-space trajectory `(w(t, ξ), ∂_t w(t, ξ))` solving `∂_t^2 w + aTilde(t)^2 ξ^2 w = 0`. -/
def freqWaveJet (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) : ℂ × ℂ :=
  ODE.nonautFlowGlobal (fun s (p : ℂ × ℂ) ↦ (p.2, -((aTilde s ^ 2 * ξ ^ 2 : ℝ) • p.1))) 0
    (angularFourier u₀ ξ, angularFourier u₁ ξ) t

/-- Defining equality for `freqWaveJet`. -/
theorem freqWaveJet_def (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) :
    freqWaveJet aTilde u₀ u₁ t ξ =
      ODE.nonautFlowGlobal (fun s (p : ℂ × ℂ) ↦ (p.2, -((aTilde s ^ 2 * ξ ^ 2 : ℝ) • p.1))) 0
        (angularFourier u₀ ξ, angularFourier u₁ ξ) t := rfl

/-- Frequency-mode amplitude `w(t, ξ)` solving `∂_t^2 w + aTilde(t)^2 ξ^2 w = 0`. -/
def freqWaveMode (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) : ℂ := (freqWaveJet aTilde u₀ u₁ t ξ).1

/-- Defining equality for `freqWaveMode`. -/
theorem freqWaveMode_def (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) :
    freqWaveMode aTilde u₀ u₁ t ξ = (freqWaveJet aTilde u₀ u₁ t ξ).1 := rfl

/-- Frequency-mode velocity `∂_t w(t, ξ)` for the frequency ODE. -/
def freqWaveModeVel (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) : ℂ :=
  (freqWaveJet aTilde u₀ u₁ t ξ).2

/-- Defining equality for `freqWaveModeVel`. -/
theorem freqWaveModeVel_def (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) :
    freqWaveModeVel aTilde u₀ u₁ t ξ = (freqWaveJet aTilde u₀ u₁ t ξ).2 := rfl

/-- Initial amplitude `w(0, ξ) = angularFourier u₀ ξ`. -/
@[simp, grind =]
theorem freqWaveMode_zero (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (ξ : ℝ) :
    freqWaveMode aTilde u₀ u₁ 0 ξ = angularFourier u₀ ξ := by
  rw [freqWaveMode_def, freqWaveJet_def, ODE.nonautFlowGlobal_init]

/-- Initial velocity `∂_t w(0, ξ) = angularFourier u₁ ξ`. -/
@[simp, grind =]
theorem freqWaveModeVel_zero (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (ξ : ℝ) :
    freqWaveModeVel aTilde u₀ u₁ 0 ξ = angularFourier u₁ ξ := by
  rw [freqWaveModeVel_def, freqWaveJet_def, ODE.nonautFlowGlobal_init]

private lemma hasDerivAt_freqWaveJet {aTilde : ℝ → ℝ} (ha : Continuous aTilde)
    (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) :
    HasDerivAt (fun s ↦ freqWaveJet aTilde u₀ u₁ s ξ)
      ((freqWaveJet aTilde u₀ u₁ t ξ).2,
        -((aTilde t ^ 2 * ξ ^ 2 : ℝ) • (freqWaveJet aTilde u₀ u₁ t ξ).1)) t := by
  let a := min 0 t - 1; let b := max 0 t + 1
  let F : ℝ → ℂ × ℂ → ℂ × ℂ := fun s p ↦ (p.2, -((aTilde s ^ 2 * ξ ^ 2 : ℝ) • p.1))
  obtain ⟨K, hK⟩ := exists_lip_freqField_on_Icc ha a b ξ
  have hFc : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) := (freqField_continuous ha ξ).continuousOn
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  have heq : freqWaveJet aTilde u₀ u₁ t ξ =
      ODE.nonautFlow F a b 0 (angularFourier u₀ ξ, angularFourier u₁ ξ) t :=
    ODE.nonautFlowGlobal_eq_nonautFlow h0 (Ioo_subset_Icc_self ht) hFc hK _
  change HasDerivAt (fun s ↦ freqWaveJet aTilde u₀ u₁ s ξ) (F t (freqWaveJet aTilde u₀ u₁ t ξ)) t
  rw [heq]
  exact (ODE.hasDerivAt_nonautFlow h0 hFc hK (angularFourier u₀ ξ, angularFourier u₁ ξ)
    ht).congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦
      ODE.nonautFlowGlobal_eq_nonautFlow h0 hs hFc hK _)

/-- Time derivative of `freqWaveMode`: `∂_t w(t, ξ) = freqWaveModeVel aTilde u₀ u₁ t ξ`. -/
theorem hasDerivAt_freqWaveMode {aTilde : ℝ → ℝ} (ha : Continuous aTilde) (u₀ u₁ : ℝ → ℝ)
    (t ξ : ℝ) :
    HasDerivAt (fun s ↦ freqWaveMode aTilde u₀ u₁ s ξ) (freqWaveModeVel aTilde u₀ u₁ t ξ) t :=
  (hasDerivAt_freqWaveJet ha u₀ u₁ t ξ).fst

/-- Time derivative of `freqWaveModeVel`: `∂_t v = -(aTilde(t)^2 ξ^2) • w`. -/
theorem hasDerivAt_freqWaveModeVel {aTilde : ℝ → ℝ} (ha : Continuous aTilde) (u₀ u₁ : ℝ → ℝ)
    (t ξ : ℝ) :
    HasDerivAt (fun s ↦ freqWaveModeVel aTilde u₀ u₁ s ξ)
      (-((aTilde t ^ 2 * ξ ^ 2 : ℝ) • freqWaveMode aTilde u₀ u₁ t ξ)) t :=
  (hasDerivAt_freqWaveJet ha u₀ u₁ t ξ).snd

/-- For every `ξ : ℝ`, `t ↦ freqWaveMode aTilde u₀ u₁ t ξ` is `C²(ℝ; ℂ)`. -/
theorem contDiff_freqWaveMode_time {aTilde : ℝ → ℝ} (ha : Continuous aTilde) (u₀ u₁ : ℝ → ℝ)
    (ξ : ℝ) : ContDiff ℝ 2 (fun t ↦ freqWaveMode aTilde u₀ u₁ t ξ) := by
  have h1 : ContDiff ℝ 1 (fun t ↦ freqWaveModeVel aTilde u₀ u₁ t ξ) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t ↦
      (hasDerivAt_freqWaveModeVel ha u₀ u₁ t ξ).differentiableAt, ?_⟩
    rw [show deriv (fun s ↦ freqWaveModeVel aTilde u₀ u₁ s ξ) =
        fun t ↦ -((aTilde t ^ 2 * ξ ^ 2 : ℝ) • freqWaveMode aTilde u₀ u₁ t ξ) from
      funext fun t ↦ (hasDerivAt_freqWaveModeVel ha u₀ u₁ t ξ).deriv]
    exact (((ha.pow 2).mul continuous_const).smul (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_freqWaveMode ha u₀ u₁ t ξ).continuousAt)).neg
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_add, Nat.cast_one,
    contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_freqWaveMode ha u₀ u₁ t ξ).differentiableAt, by simp, ?_⟩
  simpa only [show deriv (fun s ↦ freqWaveMode aTilde u₀ u₁ s ξ) =
    fun t ↦ freqWaveModeVel aTilde u₀ u₁ t ξ from
      funext fun t ↦ (hasDerivAt_freqWaveMode ha u₀ u₁ t ξ).deriv] using h1

private lemma eq_freqWaveJet_of_ode {aTilde : ℝ → ℝ} (ha : Continuous aTilde) {u₀ u₁ : ℝ → ℝ}
    {ξ : ℝ} {γ : ℝ → ℂ × ℂ} (hγ0 : γ 0 = (angularFourier u₀ ξ, angularFourier u₁ ξ))
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ ((γ t).2, -((aTilde t ^ 2 * ξ ^ 2 : ℝ) • (γ t).1)) t)
    (t : ℝ) : γ t = freqWaveJet aTilde u₀ u₁ t ξ := by
  obtain ⟨K, hK⟩ := exists_lip_freqField_on_Icc ha (min 0 t) (max 0 t) ξ
  rw [freqWaveJet_def, ODE.nonautFlowGlobal_def]
  exact ODE.eq_nonautFlow_of_hasDerivAt ⟨min_le_left _ _, le_max_left _ _⟩
    (freqField_continuous ha ξ).continuousOn hK
    (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt) hγ0
    (fun s _ ↦ hγ_deriv s) ⟨min_le_right _ _, le_max_right _ _⟩

/-- Global uniqueness on `ℝ` for `freqWaveMode` solving `∂_t^2 w + aTilde(t)^2 ξ^2 w = 0`. -/
theorem eq_freqWaveMode_of_ode {aTilde : ℝ → ℝ} (ha : Continuous aTilde) {u₀ u₁ : ℝ → ℝ}
    {ξ : ℝ} {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) (hw0 : w 0 = angularFourier u₀ ξ)
    (hw'0 : deriv w 0 = angularFourier u₁ ξ)
    (hode : ∀ t : ℝ, deriv (deriv w) t + (aTilde t ^ 2 * ξ ^ 2 : ℝ) • w t = 0) (t : ℝ) :
    w t = freqWaveMode aTilde u₀ u₁ t ξ := by
  have hw' : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) w := by simpa using hw
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hw'
  have hw2 : Differentiable ℝ (deriv w) := hw'.2.2.differentiable (by simp)
  exact congrArg Prod.fst <| eq_freqWaveJet_of_ode ha (u₀ := u₀) (u₁ := u₁) (ξ := ξ)
    (γ := fun s ↦ (w s, deriv w s)) (by simp [hw0, hw'0]) (fun s ↦ by
      have h2 : HasDerivAt (deriv w) (-((aTilde s ^ 2 * ξ ^ 2 : ℝ) • w s)) s := by
        rw [← eq_neg_of_add_eq_zero_left (hode s)]; exact (hw2 s).hasDerivAt
      exact (hw'.1 s).hasDerivAt.prodMk h2) t

private lemma conj_freqWaveJet {aTilde : ℝ → ℝ} (ha : Continuous aTilde) (u₀ u₁ : ℝ → ℝ)
    (t ξ : ℝ) : (starRingEnd ℂ (freqWaveMode aTilde u₀ u₁ t ξ),
      starRingEnd ℂ (freqWaveModeVel aTilde u₀ u₁ t ξ)) = freqWaveJet aTilde u₀ u₁ t (-ξ) := by
  refine eq_freqWaveJet_of_ode ha (u₀ := u₀) (u₁ := u₁) (ξ := -ξ) (γ := fun s ↦
    (starRingEnd ℂ (freqWaveMode aTilde u₀ u₁ s ξ),
      starRingEnd ℂ (freqWaveModeVel aTilde u₀ u₁ s ξ))) (by simp [conj_angularFourier])
    (fun s ↦ ?_) t
  have h2 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_freqWaveModeVel ha u₀ u₁ s ξ)
  change HasDerivAt (fun r ↦ starRingEnd ℂ (freqWaveModeVel aTilde u₀ u₁ r ξ))
    (starRingEnd ℂ (-((aTilde s ^ 2 * ξ ^ 2 : ℝ) • freqWaveMode aTilde u₀ u₁ s ξ))) s at h2
  rw [show starRingEnd ℂ (-((aTilde s ^ 2 * ξ ^ 2 : ℝ) • freqWaveMode aTilde u₀ u₁ s ξ)) =
      -((aTilde s ^ 2 * (-ξ) ^ 2 : ℝ) • starRingEnd ℂ (freqWaveMode aTilde u₀ u₁ s ξ)) by
    simp [Complex.real_smul] ] at h2
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_freqWaveMode ha u₀ u₁ s ξ)).prodMk h2

/-- Hermitian symmetry of `freqWaveMode`: `conj (w(t, ξ)) = w(t, -ξ)`. -/
theorem conj_freqWaveMode {aTilde : ℝ → ℝ} (ha : Continuous aTilde) (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) :
    starRingEnd ℂ (freqWaveMode aTilde u₀ u₁ t ξ) = freqWaveMode aTilde u₀ u₁ t (-ξ) :=
  congrArg Prod.fst (conj_freqWaveJet ha u₀ u₁ t ξ)

/-- Hermitian symmetry of `freqWaveModeVel`: `conj (∂_t w(t, ξ)) = ∂_t w(t, -ξ)`. -/
theorem conj_freqWaveModeVel {aTilde : ℝ → ℝ} (ha : Continuous aTilde) (u₀ u₁ : ℝ → ℝ) (t ξ : ℝ) :
    starRingEnd ℂ (freqWaveModeVel aTilde u₀ u₁ t ξ) = freqWaveModeVel aTilde u₀ u₁ t (-ξ) :=
  congrArg Prod.snd (conj_freqWaveJet ha u₀ u₁ t ξ)

private lemma continuous_freqWaveJet {aTilde u₀ u₁ : ℝ → ℝ} (ha : Continuous aTilde)
    (hu₀ : Integrable u₀) (hu₁ : Integrable u₁) :
    Continuous (fun p : ℝ × ℝ ↦ freqWaveJet aTilde u₀ u₁ p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, ξ₀⟩
  let T := |t₀| + 1; let K := |ξ₀| + 1
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn ha.continuousOn
  let L := max 1 (A ^ 2 * K ^ 2); have hL_pos : 0 < L := by positivity
  let γ₀ : ℝ → ℂ × ℂ := fun s ↦ freqWaveJet aTilde u₀ u₁ s ξ₀
  have hγ₀_cont : Continuous γ₀ := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_freqWaveJet ha u₀ u₁ s ξ₀).continuousAt
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hγ₀_cont.continuousOn
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hB 0 ⟨by linarith [abs_nonneg t₀], by linarith [abs_nonneg t₀]⟩)
  have hunif : ∀ ξ ∈ Icc (-K) K, ∀ t ∈ Icc (-T) T, ‖freqWaveJet aTilde u₀ u₁ t ξ - γ₀ t‖ ≤
      gronwallBound ‖freqWaveJet aTilde u₀ u₁ 0 ξ - γ₀ 0‖ L (A ^ 2 * |ξ₀ ^ 2 - ξ ^ 2| * B) T := by
    intro ξ hξ t ht
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := -T) (b := T) (t₀ := 0)
      (f := fun s ↦ freqWaveJet aTilde u₀ u₁ s ξ - γ₀ s)
      (δ := ‖freqWaveJet aTilde u₀ u₁ 0 ξ - γ₀ 0‖) (K := L)
      (ε := A ^ 2 * |ξ₀ ^ 2 - ξ ^ 2| * B)
      ⟨by linarith [abs_nonneg t₀], by linarith [abs_nonneg t₀]⟩
      ((continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_freqWaveJet ha u₀ u₁ s ξ).continuousAt).sub hγ₀_cont).continuousOn
      (fun s _ ↦ (hasDerivAt_freqWaveJet ha u₀ u₁ s ξ).sub (hasDerivAt_freqWaveJet ha u₀ u₁ s ξ₀))
      le_rfl (fun s hs ↦ by
        have hs' := Ioo_subset_Icc_self hs
        have hsA : aTilde s ^ 2 ≤ A ^ 2 := by
          rw [← sq_abs (aTilde s), ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (hA s hs') 2
        have hξK : ξ ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hξ.1, hξ.2⟩) 2
        set d := freqWaveJet aTilde u₀ u₁ s ξ - γ₀ s
        rw [show ((freqWaveJet aTilde u₀ u₁ s ξ).2,
              -((aTilde s ^ 2 * ξ ^ 2 : ℝ) • (freqWaveJet aTilde u₀ u₁ s ξ).1)) -
            ((γ₀ s).2, -((aTilde s ^ 2 * ξ₀ ^ 2 : ℝ) • (γ₀ s).1)) =
            (d.2, -((aTilde s ^ 2 * ξ ^ 2 : ℝ) • d.1)) +
              (0, ((aTilde s ^ 2 * (ξ₀ ^ 2 - ξ ^ 2) : ℝ) • (γ₀ s).1)) by
          ext <;> [simp [d]; (simp [d, Complex.real_smul]; ring)] ]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Prod.norm_def, max_le_iff]
          refine ⟨(le_max_right ‖d.1‖ ‖d.2‖).trans
            (le_mul_of_one_le_left (by positivity) (le_max_left _ _)), ?_⟩
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
          have h1 : aTilde s ^ 2 * ξ ^ 2 * ‖d.1‖ ≤ A ^ 2 * K ^ 2 * ‖d‖ := by
            gcongr; rw [Prod.norm_def]; exact le_max_left _ _
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        · rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
            abs_mul, abs_sq]
          have hγB : ‖(γ₀ s).1‖ ≤ B := (le_max_left ‖(γ₀ s).1‖ ‖(γ₀ s).2‖).trans (hB s hs')
          gcongr) t ht
    refine hgr.trans ?_
    simp only [gronwallBound_of_K_ne_0 hL_pos.ne']
    have htT : |t - 0| ≤ T := by simpa [abs_le] using ht
    gcongr
  have hinit_cont : Continuous fun ξ ↦ freqWaveJet aTilde u₀ u₁ 0 ξ - γ₀ 0 := by
    simp_rw [show (fun ξ ↦ freqWaveJet aTilde u₀ u₁ 0 ξ) =
      fun ξ ↦ (angularFourier u₀ ξ, angularFourier u₁ ξ) from
        funext fun ξ ↦ by simp [freqWaveJet_def, ODE.nonautFlowGlobal_init] ]
    exact ((continuous_angularFourier hu₀).prodMk (continuous_angularFourier hu₁)).sub
      continuous_const
  let gb : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (L * T) + p.2 / L * (Real.exp (L * T) - 1)
  have hgb_tend : Tendsto (fun ξ ↦
      gronwallBound ‖freqWaveJet aTilde u₀ u₁ 0 ξ - γ₀ 0‖ L (A ^ 2 * |ξ₀ ^ 2 - ξ ^ 2| * B) T)
      (𝓝 ξ₀) (𝓝 0) := by
    have htend : Tendsto (fun ξ ↦
        gb (‖freqWaveJet aTilde u₀ u₁ 0 ξ - γ₀ 0‖, A ^ 2 * |ξ₀ ^ 2 - ξ ^ 2| * B)) (𝓝 ξ₀) (𝓝 0) := by
      simpa only [Function.comp_def, gb, γ₀, sub_self, norm_zero, abs_zero, mul_zero, zero_mul,
        zero_div, zero_add] using ((by fun_prop : Continuous gb).comp
          (hinit_cont.norm.prodMk (by fun_prop : Continuous fun ξ ↦
            A ^ 2 * |ξ₀ ^ 2 - ξ ^ 2| * B))).continuousAt (x := ξ₀) |>.tendsto
    exact htend.congr fun ξ ↦ (congrFun (gronwallBound_of_K_ne_0 hL_pos.ne') T).symm
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hgb⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hgb_tend (ε / 2) (half_pos hε))
  obtain ⟨δ₂, hδ₂, hγ₀⟩ := Metric.continuousAt_iff.mp hγ₀_cont.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ δ₂) 1, by positivity, fun {p} hp ↦ ?_⟩
  have hp1 : |p.1 - t₀| < min (min δ₁ δ₂) 1 := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hp
  have hp2 : |p.2 - ξ₀| < min (min δ₁ δ₂) 1 := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hp
  refine (dist_triangle _ (γ₀ p.1) _).trans_lt ((add_lt_add ?_ (hγ₀ (by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hp1 ((min_le_left _ _).trans
      (min_le_right _ _))))).trans_eq (add_halves ε))
  rw [dist_eq_norm]
  refine (hunif p.2 (by
      have h := abs_lt.mp (lt_of_lt_of_le hp2 (min_le_right _ _))
      exact ⟨by linarith [neg_le_abs ξ₀], by linarith [le_abs_self ξ₀]⟩) p.1 (by
      have h := abs_lt.mp (lt_of_lt_of_le hp1 (min_le_right _ _))
      exact ⟨by linarith [neg_le_abs t₀], by linarith [le_abs_self t₀]⟩)).trans_lt ?_
  have h3 := hgb (show dist p.2 ξ₀ < δ₁ by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hp2 ((min_le_left _ _).trans (min_le_left _ _)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h3
  · exact h3
  · rw [gronwallBound_of_K_ne_0 hL_pos.ne']
    have hexp1 : 0 ≤ Real.exp (L * T) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    positivity

/-- Joint continuity of `(t, ξ) ↦ freqWaveMode aTilde u₀ u₁ t ξ` on `ℝ × ℝ`. -/
theorem continuous_freqWaveMode {aTilde u₀ u₁ : ℝ → ℝ} (ha : Continuous aTilde)
    (hu₀ : Integrable u₀) (hu₁ : Integrable u₁) :
    Continuous (fun p : ℝ × ℝ ↦ freqWaveMode aTilde u₀ u₁ p.1 p.2) :=
  continuous_fst.comp (continuous_freqWaveJet ha hu₀ hu₁)

/-- Joint continuity of `(t, ξ) ↦ freqWaveModeVel aTilde u₀ u₁ t ξ` on `ℝ × ℝ`. -/
theorem continuous_freqWaveModeVel {aTilde u₀ u₁ : ℝ → ℝ} (ha : Continuous aTilde)
    (hu₀ : Integrable u₀) (hu₁ : Integrable u₁) :
    Continuous (fun p : ℝ × ℝ ↦ freqWaveModeVel aTilde u₀ u₁ p.1 p.2) :=
  continuous_snd.comp (continuous_freqWaveJet ha hu₀ hu₁)

/-- Joint continuity of `(t, ξ) ↦ -((aTilde t ^ 2 * ξ ^ 2 : ℝ) • freqWaveMode aTilde u₀ u₁ t ξ)`.
-/
theorem continuous_freqWaveModeAccel {aTilde u₀ u₁ : ℝ → ℝ} (ha : Continuous aTilde)
    (hu₀ : Integrable u₀) (hu₁ : Integrable u₁) :
    Continuous (fun p : ℝ × ℝ ↦
      -((aTilde p.1 ^ 2 * p.2 ^ 2 : ℝ) • freqWaveMode aTilde u₀ u₁ p.1 p.2)) :=
  (((ha.comp continuous_fst).pow 2).mul (continuous_snd.pow 2) |>.smul
    (continuous_freqWaveMode ha hu₀ hu₁)).neg

/-! #### Uniform energy estimates on `[-T, T]` -/

/-- Initial frequency energy scale `(‖û₁(ξ)‖² + aTilde(0)² ξ² ‖û₀(ξ)‖²)^{1/2}`. -/
def freqModeScale (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.sqrt (‖angularFourier u₁ ξ‖ ^ 2 + aTilde 0 ^ 2 * ξ ^ 2 * ‖angularFourier u₀ ξ‖ ^ 2)

/-- Defining equality for `freqModeScale`. -/
theorem freqModeScale_def (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (ξ : ℝ) :
    freqModeScale aTilde u₀ u₁ ξ = Real.sqrt
      (‖angularFourier u₁ ξ‖ ^ 2 + aTilde 0 ^ 2 * ξ ^ 2 * ‖angularFourier u₀ ξ‖ ^ 2) := rfl

/-- Nonnegativity of `freqModeScale`. -/
theorem freqModeScale_nonneg (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (ξ : ℝ) :
    0 ≤ freqModeScale aTilde u₀ u₁ ξ := Real.sqrt_nonneg _

/-- Positive lower/upper bounds on `aTilde` and `|deriv aTilde|` over `[-T, T]`. -/
theorem exists_waveSpeed_bounds_on_Icc {aTilde : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde)
    (ha_pos : ∀ t : ℝ, 0 < aTilde t) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α_T A_T M_T : ℝ, 0 < α_T ∧ 0 ≤ A_T ∧ 0 ≤ M_T ∧
      (∀ t ∈ Icc (-T) T, α_T ≤ aTilde t) ∧ (∀ t ∈ Icc (-T) T, aTilde t ≤ A_T) ∧
      (∀ t ∈ Icc (-T) T, |deriv aTilde t| ≤ M_T) := by
  have hne : (Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
  obtain ⟨t_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne ha.continuous.continuousOn
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne ha.continuous.continuousOn
  obtain ⟨t_der, _, hder⟩ := isCompact_Icc.exists_isMaxOn hne
    ((ha.continuous_deriv le_rfl).abs.continuousOn)
  exact ⟨aTilde t_min, aTilde t_max, |deriv aTilde t_der|, ha_pos t_min, (ha_pos t_max).le,
    abs_nonneg _, fun t ht ↦ hmin ht, fun t ht ↦ hmax ht, fun t ht ↦ hder ht⟩

private lemma freqModeEnergy_bound {aTilde : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde)
    (u₀ u₁ : ℝ → ℝ) {T α_T M_T : ℝ} (hα : 0 < α_T)
    (h_low : ∀ t ∈ Icc (-T) T, α_T ≤ aTilde t) (h_der : ∀ t ∈ Icc (-T) T, |deriv aTilde t| ≤ M_T)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (ξ : ℝ) :
    ‖freqWaveModeVel aTilde u₀ u₁ t ξ‖ ^ 2 +
        aTilde t ^ 2 * ξ ^ 2 * ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ^ 2 ≤
      (Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ) ^ 2 := by
  have h0_mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hM_nn : 0 ≤ M_T := (abs_nonneg (deriv aTilde 0)).trans (h_der 0 h0_mem)
  let w := fun s ↦ freqWaveMode aTilde u₀ u₁ s ξ; let v := fun s ↦ freqWaveModeVel aTilde u₀ u₁ s ξ
  let E : ℝ → ℝ := fun s ↦ 2⁻¹ * (‖v s‖ ^ 2 + aTilde s ^ 2 * ξ ^ 2 * ‖w s‖ ^ 2)
  have hE_nn (s : ℝ) : 0 ≤ E s := by positivity
  have hE_deriv (s : ℝ) : HasDerivAt E (aTilde s * deriv aTilde s * ξ ^ 2 * ‖w s‖ ^ 2) s := by
    have hnorm_sq {z : ℝ → ℂ} {z' : ℂ} (hz : HasDerivAt z z' s) :
        HasDerivAt (fun r ↦ ‖z r‖ ^ 2) (2 * ((z s).re * z'.re + (z s).im * z'.im)) s := by
      simp_rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : HasDerivAt (fun r ↦ (z r).re) z'.re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hz
      have him : HasDerivAt (fun r ↦ (z r).im) z'.im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hz
      convert (hre.mul hre).add (him.mul him) using 1; ring
    have ha_d := (ha.differentiable one_ne_zero s).hasDerivAt
    have hsq_a : HasDerivAt (fun r ↦ aTilde r ^ 2) (2 * aTilde s * deriv aTilde s) s := by
      simpa only [← sq] using (by convert ha_d.mul ha_d using 1; ring :
        HasDerivAt (fun r ↦ aTilde r * aTilde r) (2 * aTilde s * deriv aTilde s) s)
    convert ((hnorm_sq (hasDerivAt_freqWaveModeVel ha.continuous u₀ u₁ s ξ)).add
      ((hsq_a.mul_const (ξ ^ 2)).mul
        (hnorm_sq (hasDerivAt_freqWaveMode ha.continuous u₀ u₁ s ξ)))).const_mul (2⁻¹ : ℝ) using 1
    simp only [Complex.neg_re, Complex.neg_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.sq_norm, Complex.normSq_apply]; ring
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := -T) (b := T) (t₀ := 0)
    (δ := E 0) (K := 2 * M_T / α_T) (ε := 0) h0_mem
    (continuous_iff_continuousAt.mpr (fun s ↦ (hE_deriv s).continuousAt)).continuousOn
    (fun s _ ↦ hE_deriv s) (by rw [Real.norm_of_nonneg (hE_nn 0)]) (fun s hs ↦ by
      have hs' := Ioo_subset_Icc_self hs
      have has_pos : 0 < aTilde s := lt_of_lt_of_le hα (h_low s hs')
      rw [add_zero, Real.norm_eq_abs, Real.norm_of_nonneg (hE_nn s), abs_mul, abs_mul, abs_mul,
        abs_of_pos has_pos, abs_of_nonneg (sq_nonneg ξ), abs_of_nonneg (sq_nonneg ‖w s‖)]
      calc aTilde s * |deriv aTilde s| * ξ ^ 2 * ‖w s‖ ^ 2
          = (2 * |deriv aTilde s| / aTilde s) * (2⁻¹ * (aTilde s ^ 2 * ξ ^ 2 * ‖w s‖ ^ 2)) := by
            field_simp
        _ ≤ (2 * M_T / α_T) * E s := mul_le_mul (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (h_der s hs') (by norm_num)) hα (h_low s hs'))
            (by dsimp only [E]; nlinarith [sq_nonneg ‖v s‖]) (by positivity) (by positivity)) t ht
  rw [gronwallBound_ε0, Real.norm_of_nonneg (hE_nn t)] at hgr
  have htabs : |t - 0| ≤ T := by simpa [abs_le] using ht
  have hexp : Real.exp (2 * M_T / α_T * |t - 0|) ≤ Real.exp (2 * M_T * T / α_T) :=
    Real.exp_le_exp.mpr (by calc 2 * M_T / α_T * |t - 0| ≤ 2 * M_T / α_T * T := by gcongr
      _ = 2 * M_T * T / α_T := by ring)
  have hE0 : E 0 = 2⁻¹ * freqModeScale aTilde u₀ u₁ ξ ^ 2 := by
    dsimp only [E, w, v]
    rw [freqWaveMode_zero, freqWaveModeVel_zero, freqModeScale_def, Real.sq_sqrt (by positivity)]
  calc ‖v t‖ ^ 2 + aTilde t ^ 2 * ξ ^ 2 * ‖w t‖ ^ 2 = 2 * E t := by dsimp only [E]; ring
    _ ≤ 2 * (E 0 * Real.exp (2 * M_T * T / α_T)) := by
        gcongr; exact hgr.trans (mul_le_mul_of_nonneg_left hexp (hE_nn 0))
    _ = (Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ) ^ 2 := by
        rw [hE0, mul_pow, ← exp_natCast_mul, Nat.cast_ofNat,
          show 2 * (M_T * T / α_T) = 2 * M_T * T / α_T by ring]; ring

/-- Uniform energy bound on `‖freqWaveModeVel aTilde u₀ u₁ t ξ‖` over `[-T, T]`. -/
theorem norm_freqWaveModeVel_le {aTilde : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde) (u₀ u₁ : ℝ → ℝ)
    {T α_T M_T : ℝ} (hα : 0 < α_T) (h_low : ∀ t ∈ Icc (-T) T, α_T ≤ aTilde t)
    (h_der : ∀ t ∈ Icc (-T) T, |deriv aTilde t| ≤ M_T) {t : ℝ} (ht : t ∈ Icc (-T) T) (ξ : ℝ) :
    ‖freqWaveModeVel aTilde u₀ u₁ t ξ‖ ≤ Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (by positivity)).trans
    (freqModeEnergy_bound ha u₀ u₁ hα h_low h_der ht ξ))
    (mul_nonneg (Real.exp_pos _).le (freqModeScale_nonneg _ _ _ _))

/-- Uniform energy bound on `|ξ| * ‖freqWaveMode aTilde u₀ u₁ t ξ‖` over `[-T, T]`. -/
theorem abs_mul_norm_freqWaveMode_le {aTilde : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde) (u₀ u₁ : ℝ → ℝ)
    {T α_T M_T : ℝ} (hα : 0 < α_T) (h_low : ∀ t ∈ Icc (-T) T, α_T ≤ aTilde t)
    (h_der : ∀ t ∈ Icc (-T) T, |deriv aTilde t| ≤ M_T) {t : ℝ} (ht : t ∈ Icc (-T) T) (ξ : ℝ) :
    |ξ| * ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ≤
      (Real.exp (M_T * T / α_T) / α_T) * freqModeScale aTilde u₀ u₁ ξ := by
  have ha_t := h_low t ht
  have h1 : (α_T * (|ξ| * ‖freqWaveMode aTilde u₀ u₁ t ξ‖)) ^ 2 ≤
      aTilde t ^ 2 * ξ ^ 2 * ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ^ 2 := by
    calc (α_T * (|ξ| * ‖freqWaveMode aTilde u₀ u₁ t ξ‖)) ^ 2
        = α_T ^ 2 * (ξ ^ 2 * ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ^ 2) := by
          rw [mul_pow, mul_pow, sq_abs]
      _ ≤ aTilde t ^ 2 * (ξ ^ 2 * ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ^ 2) := by gcongr
      _ = aTilde t ^ 2 * ξ ^ 2 * ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ^ 2 := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀' hα]
  exact le_of_sq_le_sq (h1.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (freqModeEnergy_bound ha u₀ u₁ hα h_low h_der ht ξ)))
    (mul_nonneg (Real.exp_pos _).le (freqModeScale_nonneg _ _ _ _))

/-- Uniform bound on `‖freqWaveMode aTilde u₀ u₁ t ξ‖` over `[-T, T]`. -/
theorem norm_freqWaveMode_le {aTilde : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde) (u₀ u₁ : ℝ → ℝ)
    {T α_T M_T : ℝ} (hα : 0 < α_T) (h_low : ∀ t ∈ Icc (-T) T, α_T ≤ aTilde t)
    (h_der : ∀ t ∈ Icc (-T) T, |deriv aTilde t| ≤ M_T) {t : ℝ} (ht : t ∈ Icc (-T) T) (ξ : ℝ) :
    ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ≤
      ‖angularFourier u₀ ξ‖ + T * Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_freqWaveMode ha.continuous u₀ u₁ s ξ)
    ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_freqWaveModeVel ha.continuous u₀ u₁ s ξ).continuousAt).intervalIntegrable 0 t)
  rw [freqWaveMode_zero] at hint
  rw [show freqWaveMode aTilde u₀ u₁ t ξ =
    angularFourier u₀ ξ + ∫ s in (0 : ℝ)..t, freqWaveModeVel aTilde u₀ u₁ s ξ by
      rw [hint, add_sub_cancel] ]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  have hC_nn : 0 ≤ Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ :=
    mul_nonneg (Real.exp_pos _).le (freqModeScale_nonneg _ _ _ _)
  have hbd : ∀ s ∈ Ι (0 : ℝ) t, ‖freqWaveModeVel aTilde u₀ u₁ s ξ‖ ≤
      Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ :=
    fun s hs ↦ norm_freqWaveModeVel_le ha u₀ u₁ hα h_low h_der
      (uIcc_subset_Icc ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩ ht
        (uIoc_subset_uIcc hs)) ξ
  have htabs : |t - 0| ≤ T := by simpa [abs_le] using ht
  calc ‖∫ s in (0 : ℝ)..t, freqWaveModeVel aTilde u₀ u₁ s ξ‖
      ≤ Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ ≤ Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ * T := by gcongr
    _ = T * Real.exp (M_T * T / α_T) * freqModeScale aTilde u₀ u₁ ξ := by ring

/-- Uniform bound on `‖∂_t^2 w(t, ξ)‖` over `[-T, T]`. -/
theorem norm_deriv_freqWaveModeVel_le {aTilde : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde) (u₀ u₁ : ℝ → ℝ)
    {T α_T A_T M_T : ℝ} (hα : 0 < α_T) (h_low : ∀ t ∈ Icc (-T) T, α_T ≤ aTilde t)
    (h_upp : ∀ t ∈ Icc (-T) T, aTilde t ≤ A_T) (h_der : ∀ t ∈ Icc (-T) T, |deriv aTilde t| ≤ M_T)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (ξ : ℝ) :
    ‖deriv (fun s ↦ freqWaveModeVel aTilde u₀ u₁ s ξ) t‖ ≤
      (A_T ^ 2 * Real.exp (M_T * T / α_T) / α_T) * |ξ| * freqModeScale aTilde u₀ u₁ ξ := by
  rw [(hasDerivAt_freqWaveModeVel ha.continuous u₀ u₁ t ξ).deriv, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have ha_t : aTilde t ^ 2 ≤ A_T ^ 2 := pow_le_pow_left₀ (hα.le.trans (h_low t ht)) (h_upp t ht) 2
  have hw := abs_mul_norm_freqWaveMode_le ha u₀ u₁ hα h_low h_der ht ξ
  calc aTilde t ^ 2 * ξ ^ 2 * ‖freqWaveMode aTilde u₀ u₁ t ξ‖
      = aTilde t ^ 2 * |ξ| * (|ξ| * ‖freqWaveMode aTilde u₀ u₁ t ξ‖) := by rw [← sq_abs ξ]; ring
    _ ≤ A_T ^ 2 * |ξ| * ((Real.exp (M_T * T / α_T) / α_T) * freqModeScale aTilde u₀ u₁ ξ) := by
        gcongr
    _ = (A_T ^ 2 * Real.exp (M_T * T / α_T) / α_T) * |ξ| * freqModeScale aTilde u₀ u₁ ξ := by ring

private lemma inv_one_add_sq_mul_props (D : ℝ) :
    Continuous (fun ξ : ℝ ↦ D * (1 + ξ ^ 2)⁻¹) ∧
    Integrable (fun ξ : ℝ ↦ D * (1 + ξ ^ 2)⁻¹) volume ∧
    MemLp (fun ξ : ℝ ↦ D * (1 + ξ ^ 2)⁻¹) 2 volume := by
  have hc : Continuous (fun ξ : ℝ ↦ D * (1 + ξ ^ 2)⁻¹) := continuous_const.mul
    ((continuous_const.add (continuous_pow 2)).inv₀ fun ξ ↦ by dsimp; linarith [sq_nonneg ξ])
  refine ⟨hc, integrable_inv_one_add_sq.const_mul D, ?_⟩
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (D ^ 2)).mono' (hc.pow 2).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  have hle : (1 + ξ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ξ])
  have hnn : 0 ≤ (1 + ξ ^ 2)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (by positivity), mul_pow, pow_two ((1 + ξ ^ 2)⁻¹)]
  calc D ^ 2 * ((1 + ξ ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹) ≤ D ^ 2 * (1 * (1 + ξ ^ 2)⁻¹) := by gcongr
    _ = D ^ 2 * (1 + ξ ^ 2)⁻¹ := by ring

private lemma exists_dom_freqWaveMode_const {aTilde u₀ u₁ : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde)
    (ha_pos : ∀ t : ℝ, 0 < aTilde t) (hu₀ : ContDiff ℝ ∞ u₀) (hsu₀ : HasCompactSupport u₀)
    (hu₁ : ContDiff ℝ ∞ u₁) (hsu₁ : HasCompactSupport u₁) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (-T) T, ∀ ξ : ℝ,
      |ξ| ^ k * ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹ ∧
      |ξ| ^ k * ‖freqWaveModeVel aTilde u₀ u₁ t ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹ ∧
      |ξ| ^ k * ‖deriv (fun s ↦ freqWaveModeVel aTilde u₀ u₁ s ξ) t‖ ≤ D * (1 + ξ ^ 2)⁻¹ := by
  obtain ⟨α_T, A_T, M_T, hα, _, _, h_low, h_upp, h_der⟩ :=
    exists_waveSpeed_bounds_on_Icc ha ha_pos hT.le
  obtain ⟨B₀, _, hdec₀⟩ := exists_one_add_abs_pow_mul_norm_angularFourier_le hu₀ hsu₀ (k + 4)
  obtain ⟨B₁, _, hdec₁⟩ := exists_one_add_abs_pow_mul_norm_angularFourier_le hu₁ hsu₁ (k + 4)
  let C_T := Real.exp (M_T * T / α_T); let S_bnd := B₁ + |aTilde 0| * B₀
  let D := max (B₀ + T * C_T * S_bnd) (max (C_T * S_bnd) ((A_T ^ 2 * C_T / α_T) * S_bnd))
  refine ⟨D, by positivity, fun t ht ξ ↦ ?_⟩
  have hpoly (m : ℕ) (hm : m ≤ k + 2) : (1 + ξ ^ 2) * |ξ| ^ m ≤ (1 + |ξ|) ^ (k + 4) := by
    have hsq : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ]
    have hmp : |ξ| ^ m ≤ (1 + |ξ|) ^ (k + 2) := (pow_le_pow_left₀ (abs_nonneg _)
      (by linarith) m).trans (pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) hm)
    calc (1 + ξ ^ 2) * |ξ| ^ m ≤ (1 + |ξ|) ^ 2 * (1 + |ξ|) ^ (k + 2) := by gcongr
      _ = (1 + |ξ|) ^ (k + 4) := by rw [← pow_add]; ring_nf
  have h_u0_1 : (1 + ξ ^ 2) * |ξ| ^ k * ‖angularFourier u₀ ξ‖ ≤ B₀ :=
    (mul_le_mul_of_nonneg_right (hpoly k (by omega)) (norm_nonneg _)).trans (hdec₀ ξ)
  have h_S_k (m : ℕ) (hm : m ≤ k + 1) :
      (1 + ξ ^ 2) * |ξ| ^ m * freqModeScale aTilde u₀ u₁ ξ ≤ S_bnd := by
    have hsqrt : freqModeScale aTilde u₀ u₁ ξ ≤
        ‖angularFourier u₁ ξ‖ + |aTilde 0| * |ξ| * ‖angularFourier u₀ ξ‖ := by
      rw [freqModeScale_def, ← sq_abs (aTilde 0), ← sq_abs ξ]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hc : 0 ≤ 2 * ‖angularFourier u₁ ξ‖ * (|aTilde 0| * |ξ| * ‖angularFourier u₀ ξ‖) := by
        positivity
      rw [add_sq, mul_pow, mul_pow]; linarith
    have hm1 := hpoly m (by omega)
    have hm2 : (1 + ξ ^ 2) * |ξ| ^ m * |ξ| ≤ (1 + |ξ|) ^ (k + 4) := by
      rw [mul_assoc, ← pow_succ]; exact hpoly (m + 1) (by omega)
    have h1 := mul_le_mul_of_nonneg_right hm1 (norm_nonneg (angularFourier u₁ ξ))
    have h2 := mul_le_mul_of_nonneg_right hm2 (norm_nonneg (angularFourier u₀ ξ))
    have h3 := hdec₁ ξ; have h4 := hdec₀ ξ
    have hmul := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ (1 + ξ ^ 2) * |ξ| ^ m)
    nlinarith [abs_nonneg (aTilde 0)]
  have hS0 := h_S_k k (Nat.le_succ k); have hS1 := h_S_k (k + 1) le_rfl
  have hpos1 : 0 < 1 + ξ ^ 2 := by positivity
  refine ⟨le_mul_inv_iff₀ hpos1 |>.mpr ?_, le_mul_inv_iff₀ hpos1 |>.mpr ?_,
    le_mul_inv_iff₀ hpos1 |>.mpr ?_⟩
  · have hm := mul_le_mul_of_nonneg_left (norm_freqWaveMode_le ha u₀ u₁ hα h_low h_der ht ξ)
      (by positivity : 0 ≤ (1 + ξ ^ 2) * |ξ| ^ k)
    have hS0' := mul_le_mul_of_nonneg_left hS0 (by positivity : 0 ≤ T * C_T)
    nlinarith [le_max_left (B₀ + T * C_T * S_bnd)
      (max (C_T * S_bnd) ((A_T ^ 2 * C_T / α_T) * S_bnd))]
  · have hm := mul_le_mul_of_nonneg_left (norm_freqWaveModeVel_le ha u₀ u₁ hα h_low h_der ht ξ)
      (by positivity : 0 ≤ (1 + ξ ^ 2) * |ξ| ^ k)
    have h1 : C_T * S_bnd ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : C_T * ((1 + ξ ^ 2) * |ξ| ^ k * freqModeScale aTilde u₀ u₁ ξ) ≤ C_T * S_bnd :=
      mul_le_mul_of_nonneg_left hS0 (Real.exp_pos _).le
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left
      (norm_deriv_freqWaveModeVel_le ha u₀ u₁ hα h_low h_upp h_der ht ξ)
      (by positivity : 0 ≤ (1 + ξ ^ 2) * |ξ| ^ k)
    have hD2 : (A_T ^ 2 * C_T / α_T) * S_bnd ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (A_T ^ 2 * C_T / α_T) *
        ((1 + ξ ^ 2) * |ξ| ^ (k + 1) * freqModeScale aTilde u₀ u₁ ξ) ≤
        (A_T ^ 2 * C_T / α_T) * S_bnd := mul_le_mul_of_nonneg_left hS1 (by positivity)
    rw [pow_succ |ξ| k] at h2; nlinarith

/-- Rapid-decay domination on `[-T, T]` for `freqWaveMode`, `freqWaveModeVel`, and
`∂_t freqWaveModeVel` weighted by `|ξ| ^ k` with dominating function in `L¹(ℝ) ∩ L²(ℝ)`. -/
theorem exists_dom_freqWaveMode {aTilde u₀ u₁ : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde)
    (ha_pos : ∀ t : ℝ, 0 < aTilde t) (hu₀ : ContDiff ℝ ∞ u₀) (hsu₀ : HasCompactSupport u₀)
    (hu₁ : ContDiff ℝ ∞ u₁) (hsu₁ : HasCompactSupport u₁) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ ξ, 0 ≤ g ξ) ∧ Integrable g volume ∧ MemLp g 2 volume ∧
      ∀ t ∈ Icc (-T) T, ∀ ξ : ℝ,
        |ξ| ^ k * ‖freqWaveMode aTilde u₀ u₁ t ξ‖ ≤ g ξ ∧
        |ξ| ^ k * ‖freqWaveModeVel aTilde u₀ u₁ t ξ‖ ≤ g ξ ∧
        |ξ| ^ k * ‖deriv (fun s ↦ freqWaveModeVel aTilde u₀ u₁ s ξ) t‖ ≤ g ξ := by
  obtain ⟨D, _, hbd⟩ := exists_dom_freqWaveMode_const ha ha_pos hu₀ hsu₀ hu₁ hsu₁ hT k
  obtain ⟨hc, hi, hm⟩ := inv_one_add_sq_mul_props D
  exact ⟨fun ξ ↦ D * (1 + ξ ^ 2)⁻¹, hc, fun ξ ↦ by positivity, hi, hm, hbd⟩

end FreqWaveODE

/-! ### 3. Spatial Fourier Synthesis, Classical Derivatives, and `L²` Regularity -/

section FourierWaveSynthesis

/-- Real-valued spatial Fourier synthesis of the frequency-mode solution `freqWaveMode`. -/
def fourierWaveSynth (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ((2 * Real.pi : ℂ)⁻¹ *
    ∫ ξ : ℝ, Complex.exp (↑(x * ξ) * Complex.I) * freqWaveMode aTilde u₀ u₁ t ξ).re

/-- Defining equality for `fourierWaveSynth`. -/
theorem fourierWaveSynth_def (aTilde : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t x : ℝ) :
    fourierWaveSynth aTilde u₀ u₁ t x = ((2 * Real.pi : ℂ)⁻¹ *
      ∫ ξ : ℝ, Complex.exp (↑(x * ξ) * Complex.I) * freqWaveMode aTilde u₀ u₁ t ξ).re := rfl

private def synthComplex (W : ℝ → ℝ → ℂ) (k : ℕ) (t x : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, Complex.exp (↑(x * ξ) * Complex.I) * ((Complex.I * ξ) ^ k * W t ξ)

private def synthReal (W : ℝ → ℝ → ℂ) (k : ℕ) (t x : ℝ) : ℝ := (synthComplex W k t x).re

private def freqSlice (W : ℝ → ℝ → ℂ) (k : ℕ) (t η : ℝ) : ℂ :=
  (Complex.I * (2 * Real.pi * η)) ^ k * W t (2 * Real.pi * η)

private def modeAt (aTilde u₀ u₁ : ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℂ
  | 0 => fun t ξ ↦ freqWaveMode aTilde u₀ u₁ t ξ
  | 1 => fun t ξ ↦ freqWaveModeVel aTilde u₀ u₁ t ξ
  | 2 => fun t ξ ↦ -((aTilde t ^ 2 * ξ ^ 2 : ℝ) • freqWaveMode aTilde u₀ u₁ t ξ)

private lemma ofReal_synthReal {W : ℝ → ℝ → ℂ}
    (hconj : ∀ t ξ, starRingEnd ℂ (W t ξ) = W t (-ξ)) (k : ℕ) (t x : ℝ) :
    (synthReal W k t x : ℂ) = synthComplex W k t x := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [synthComplex, map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, ← integral_conj]
  congr 1
  rw [show (∫ ξ : ℝ, starRingEnd ℂ
        (Complex.exp (↑(x * ξ) * Complex.I) * ((Complex.I * ξ) ^ k * W t ξ))) =
      ∫ ξ : ℝ, Complex.exp (↑(x * (-ξ)) * Complex.I) * ((Complex.I * (-ξ)) ^ k * W t (-ξ)) from
    integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      simp only [map_mul, map_pow, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal,
        hconj t ξ]
      congr 2 <;> [ (push_cast; ring) ; (congr 1; ring) ])]
  simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul, Complex.ofReal_neg] using
    Measure.integral_comp_mul_left
      (fun ξ : ℝ ↦ Complex.exp (↑(x * ξ) * Complex.I) * ((Complex.I * ξ) ^ k * W t ξ)) (-1 : ℝ)

private lemma synthComplex_eq_fourierInv (W : ℝ → ℝ → ℂ) (k : ℕ) (t x : ℝ) :
    synthComplex W k t x = 𝓕⁻ (freqSlice W k t) x := by
  rw [synthComplex, Real.fourierInv_eq']
  have hscale := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ Complex.exp (↑(x * ξ) * Complex.I) * ((Complex.I * ξ) ^ k * W t ξ))
    (2 * Real.pi)
  rw [abs_inv, abs_of_pos Real.two_pi_pos, Complex.real_smul, Complex.ofReal_inv] at hscale
  push_cast at hscale
  rw [← show ∫ η : ℝ, Complex.exp (↑(x * (2 * Real.pi * η)) * Complex.I) *
        ((Complex.I * ↑(2 * Real.pi * η)) ^ k * W t (2 * Real.pi * η)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, Complex.exp (↑(x * ξ) * Complex.I) *
        ((Complex.I * ξ) ^ k * W t ξ) by simpa [mul_assoc] using hscale]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  simp only [smul_eq_mul, freqSlice, inner_apply]; push_cast; congr 2; ring

private lemma integrable_synth_integrand {W : ℝ → ℝ → ℂ} (hcont : Continuous (uncurry W))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (k : ℕ) (t x : ℝ) : Integrable (fun ξ : ℝ ↦
      Complex.exp (↑(x * ξ) * Complex.I) * ((Complex.I * ξ) ^ k * W t ξ)) volume := by
  obtain ⟨D, _, hbd⟩ := hdom (|t| + 1) (by positivity) k
  refine (inv_one_add_sq_mul_props D).2.1.mono'
    (((Complex.continuous_exp.comp (by fun_prop)).mul
      (((continuous_const.mul Complex.continuous_ofReal).pow k).mul
        (hcont.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hbd t ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩ ξ

private lemma hasDerivAt_synthComplex_space {W : ℝ → ℝ → ℂ} (hcont : Continuous (uncurry W))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (k : ℕ) (t x : ℝ) : HasDerivAt (synthComplex W k t) (synthComplex W (k + 1) t x) x := by
  obtain ⟨D, _, hbd⟩ := hdom (|t| + 1) (by positivity) (k + 1)
  let F : ℝ → ℝ → ℂ := fun y ξ ↦ Complex.exp (↑(y * ξ) * Complex.I) * ((Complex.I * ξ) ^ k * W t ξ)
  let F' : ℝ → ℝ → ℂ := fun y ξ ↦
    Complex.exp (↑(y * ξ) * Complex.I) * ((Complex.I * ξ) ^ (k + 1) * W t ξ)
  have hbound : ∀ᵐ ξ ∂volume, ∀ y ∈ univ, ‖F' y ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹ :=
    ae_of_all _ fun ξ y _ ↦ by
      dsimp only [F']
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_pow, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hbd t ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩ ξ
  have hdiff : ∀ᵐ ξ ∂volume, ∀ y ∈ univ, HasDerivAt (fun r ↦ F r ξ) (F' y ξ) y :=
    ae_of_all _ fun ξ y _ ↦ by
      dsimp only [F, F']
      have h1 : HasDerivAt (fun r : ℝ ↦ (↑(r * ξ) : ℂ)) (ξ : ℂ) y := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, id_eq, one_mul] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id y).mul_const ξ)
      have hlin : HasDerivAt (fun r : ℝ ↦ ↑(r * ξ) * Complex.I) (Complex.I * ξ) y := by
        convert h1.mul_const Complex.I using 1; ring
      convert (hlin.cexp).mul_const ((Complex.I * ξ) ^ k * W t ξ) using 1; rw [pow_succ']; ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall fun y ↦
      (integrable_synth_integrand hcont hdom k t y).aestronglyMeasurable)
    (integrable_synth_integrand hcont hdom k t x)
    (integrable_synth_integrand hcont hdom (k + 1) t x).aestronglyMeasurable
    hbound (inv_one_add_sq_mul_props D).2.1 hdiff).2
  change HasDerivAt ((2 * Real.pi : ℂ)⁻¹ • fun y ↦ ∫ ξ : ℝ, F y ξ)
    ((2 * Real.pi : ℂ)⁻¹ • ∫ ξ : ℝ, F' x ξ) x
  exact key.const_smul (2 * Real.pi : ℂ)⁻¹

private lemma iteratedDeriv_synthReal_space {W : ℝ → ℝ → ℂ} (hcont : Continuous (uncurry W))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (k : ℕ) (t x : ℝ) : iteratedDeriv k (synthReal W 0 t) x = synthReal W k t x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (synthReal W 0 t) = synthReal W k t from funext ih]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_synthComplex_space hcont hdom k t x)).deriv

private lemma contDiff_synthReal_space {W : ℝ → ℝ → ℂ} (hcont : Continuous (uncurry W))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (t : ℝ) : ContDiff ℝ ∞ (synthReal W 0 t) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  suffices ∀ k : ℕ, ContDiff ℝ n (synthReal W k t) from this 0
  induction n with
  | zero => exact fun k ↦ contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_synthComplex_space hcont hdom k t x)).continuousAt)
  | succ n ih =>
    intro k; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_synthComplex_space hcont hdom k t x)).differentiableAt, by simp, ?_⟩
    rw [show deriv (synthReal W k t) = synthReal W (k + 1) t from funext fun x ↦
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_synthComplex_space hcont hdom k t x)).deriv]
    exact ih (k + 1)

private lemma continuous_synthReal {W : ℝ → ℝ → ℂ} (hcont : Continuous (uncurry W))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (k : ℕ) : Continuous (fun p : ℝ × ℝ ↦ synthReal W k p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  let T : ℝ := |t₀| + 1; obtain ⟨D, _, hbd⟩ := hdom T (by positivity) k
  have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ : ℝ,
        Complex.exp (↑(p.2 * ξ) * Complex.I) * ((Complex.I * ξ) ^ k * W p.1 ξ))
      (Icc (-T) T ×ˢ univ) :=
    continuousOn_of_dominated (bound := fun ξ ↦ D * (1 + ξ ^ 2)⁻¹)
      (fun p _ ↦ (integrable_synth_integrand hcont hdom k p.1 p.2).aestronglyMeasurable)
      (fun p hp ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_pow, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hbd p.1 hp.1 ξ) (inv_one_add_sq_mul_props D).2.1 (ae_of_all _ fun ξ ↦
        ((Complex.continuous_exp.comp (by fun_prop)).mul
          (continuous_const.mul
            (hcont.comp (continuous_fst.prodMk continuous_const)))).continuousOn)
  exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (hcont_on.continuousAt
    (prod_mem_nhds (Icc_mem_nhds (by linarith [neg_le_abs t₀]) (by linarith [le_abs_self t₀]))
      univ_mem)))

private lemma hasDerivAt_synthReal_time {W W' : ℝ → ℝ → ℂ} (hcont : Continuous (uncurry W))
    (hcont' : Continuous (uncurry W'))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (hdom' : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W' s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (hderiv : ∀ s ξ, HasDerivAt (fun r ↦ W r ξ) (W' s ξ) s) (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ synthReal W k s x) (synthReal W' k t x) t := by
  let T : ℝ := |t| + 1; obtain ⟨D, _, hbd⟩ := hdom' T (by positivity) k
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (a := -T) (b := T) (by linarith [neg_le_abs t]) (by linarith [le_abs_self t]))
    (Eventually.of_forall fun s ↦
      (integrable_synth_integrand hcont hdom k s x).aestronglyMeasurable)
    (integrable_synth_integrand hcont hdom k t x)
    (integrable_synth_integrand hcont' hdom' k t x).aestronglyMeasurable
    (ae_of_all _ fun ξ s hs ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_pow, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hbd s (Ioo_subset_Icc_self hs) ξ) (inv_one_add_sq_mul_props D).2.1
    (ae_of_all _ fun ξ s _ ↦ ((hderiv s ξ).const_mul _).const_mul _)).2
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (by simpa only [synthComplex, Pi.smul_def, smul_eq_mul] using
      key.const_smul (2 * Real.pi : ℂ)⁻¹)

private lemma hasFDerivAt_of_partials_prod {f ft fx : ℝ × ℝ → ℝ}
    (hft : ∀ t x, HasDerivAt (fun s ↦ f (s, x)) (ft (t, x)) t)
    (hfx : ∀ t x, HasDerivAt (fun y ↦ f (t, y)) (fx (t, x)) x)
    (hft_cont : Continuous ft) (p : ℝ × ℝ) :
    HasFDerivAt f
      (ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + fx p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rcases p with ⟨t₀, x₀⟩
  let L := ft (t₀, x₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    fx (t₀, x₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hft_ball⟩ := Metric.continuousAt_iff.mp hft_cont.continuousAt (ε / 2)
    (half_pos hε)
  obtain ⟨δ₂, hδ₂, hfx_ball⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (hfx t₀ x₀)) (half_pos hε))
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {q} hq ↦ ?_⟩
  rcases q with ⟨t, x⟩
  have hqt : |t - t₀| < min δ₁ δ₂ := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hq
  have hqx : |x - x₀| < min δ₁ δ₂ := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hq
  let g : ℝ → ℝ := fun s ↦ f (s, x) - ft (t₀, x₀) * s
  have hg_deriv (s : ℝ) : HasDerivAt g (ft (s, x) - ft (t₀, x₀)) s :=
    (hft s x).sub (by simpa using (hasDerivAt_id s).const_mul (ft (t₀, x₀)))
  have hmvt' : |f (t, x) - f (t₀, x) - ft (t₀, x₀) * (t - t₀)| ≤ ε / 2 * |t - t₀| := by
    simpa only [g, Real.norm_eq_abs, show f (t, x) - ft (t₀, x₀) * t - (f (t₀, x) -
      ft (t₀, x₀) * t₀) = f (t, x) - f (t₀, x) - ft (t₀, x₀) * (t - t₀) by ring] using
      (convex_segment t₀ t).norm_image_sub_le_of_norm_deriv_le (f := g)
        (fun s _ ↦ (hg_deriv s).differentiableAt) (fun s hs ↦ by
          rw [(hg_deriv s).deriv, Real.norm_eq_abs, ← Real.dist_eq]
          have hst : |s - t₀| ≤ |t - t₀| := by
            simpa [Real.norm_eq_abs] using norm_sub_le_of_mem_segment hs
          exact (hft_ball (by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            exact max_lt (lt_of_le_of_lt hst (lt_of_lt_of_le hqt (min_le_left _ _)))
              (lt_of_lt_of_le hqx (min_le_left _ _)))).le)
        (left_mem_segment ℝ t₀ t) (right_mem_segment ℝ t₀ t)
  have hx_bound : |f (t₀, x) - f (t₀, x₀) - fx (t₀, x₀) * (x - x₀)| ≤ ε / 2 * |x - x₀| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (x - x₀)] using
      hfx_ball (lt_of_lt_of_le hqx (min_le_right _ _))
  rw [Real.norm_eq_abs, show f (t, x) - f (t₀, x₀) - L ((t, x) - (t₀, x₀)) =
      (f (t, x) - f (t₀, x) - ft (t₀, x₀) * (t - t₀)) +
        (f (t₀, x) - f (t₀, x₀) - fx (t₀, x₀) * (x - x₀)) by
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring]
  have h1 : |t - t₀| ≤ ‖(t, x) - (t₀, x₀)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : |x - x₀| ≤ ‖(t, x) - (t₀, x₀)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  linarith [abs_add_le (f (t, x) - f (t₀, x) - ft (t₀, x₀) * (t - t₀))
      (f (t₀, x) - f (t₀, x₀) - fx (t₀, x₀) * (x - x₀)),
    hmvt', hx_bound, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 2),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε / 2)]

private lemma contDiff_one_of_continuous_partials {f ft fx : ℝ × ℝ → ℝ}
    (hft : ∀ t x, HasDerivAt (fun s ↦ f (s, x)) (ft (t, x)) t)
    (hfx : ∀ t x, HasDerivAt (fun y ↦ f (t, y)) (fx (t, x)) x)
    (hft_cont : Continuous ft) (hfx_cont : Continuous fx) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun p ↦ (hasFDerivAt_of_partials_prod hft hfx
    hft_cont p).differentiableAt, ?_⟩
  rw [show fderiv ℝ f = fun p ↦
      ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + fx p • ContinuousLinearMap.snd ℝ ℝ ℝ from
    funext fun p ↦ (hasFDerivAt_of_partials_prod hft hfx hft_cont p).fderiv]
  exact (hft_cont.smul continuous_const).add (hfx_cont.smul continuous_const)

private lemma eLpNorm_ofReal_eq {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x ↦ (f x : ℂ)) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_norm, show (fun x ↦ ‖(f x : ℂ)‖) = fun x ↦ ‖f x‖ by ext x; simp, eLpNorm_norm]
  exacts [hf, Complex.continuous_ofReal.comp_aestronglyMeasurable hf]

private lemma norm_freqSlice_le_of_dom {W : ℝ → ℝ → ℂ} {T D : ℝ} (hD : 0 ≤ D) {k : ℕ}
    (hbd : ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    {s : ℝ} (hs : s ∈ Icc (-T) T) (η : ℝ) : ‖freqSlice W k s η‖ ≤ D * (1 + η ^ 2)⁻¹ := by
  have hpi : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have h1 : 1 + η ^ 2 ≤ 1 + (2 * Real.pi * η) ^ 2 := by rw [mul_pow]; nlinarith [hpi, sq_nonneg η]
  rw [freqSlice, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (hbd s hs (2 * Real.pi * η)).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hD)

private lemma freqSlice_l1_l2 {W : ℝ → ℝ → ℂ} (hcont : Continuous (uncurry W))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (k : ℕ) (t : ℝ) : Integrable (freqSlice W k t) volume ∧ MemLp (freqSlice W k t) 2 volume := by
  obtain ⟨D, hD, hbd⟩ := hdom (|t| + 1) (by positivity) k
  have hc : Continuous (freqSlice W k t) := by unfold freqSlice; fun_prop
  have hle (η : ℝ) : ‖freqSlice W k t η‖ ≤ D * (1 + η ^ 2)⁻¹ := norm_freqSlice_le_of_dom hD hbd
    ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩ η
  refine ⟨(inv_one_add_sq_mul_props D).2.1.mono' hc.aestronglyMeasurable (ae_of_all _ hle),
    (inv_one_add_sq_mul_props D).2.2.mono hc.aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]; exact hle η

private lemma eLpNorm_fourierInv_two_eq {g : ℝ → ℂ} (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 volume) : eLpNorm (𝓕⁻ g) 2 volume = eLpNorm g 2 volume := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  rw [hg1.comp_neg.eLpNorm_fourier_two_eq (hg2.comp_measurePreserving hmp)]
  exact eLpNorm_comp_measurePreserving hg2.aestronglyMeasurable hmp

private lemma fourierInv_sub {g₁ g₂ : ℝ → ℂ} (hg₁ : Integrable g₁ volume)
    (hg₂ : Integrable g₂ volume) : 𝓕⁻ (g₁ - g₂) = 𝓕⁻ g₁ - 𝓕⁻ g₂ := by
  ext x; rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_comp_neg,
    Real.fourierInv_eq_fourier_comp_neg, Pi.sub_apply]
  exact congrFun (hg₁.comp_neg.fourier_sub hg₂.comp_neg) x

private lemma fourierInv_const_smul (c : ℂ) (g : ℝ → ℂ) : 𝓕⁻ (c • g) = c • 𝓕⁻ g := by
  ext x; rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_comp_neg,
    Pi.smul_apply, show (fun y ↦ (c • g) (-y)) = c • (fun y ↦ g (-y)) from rfl,
    Real.fourier_const_smul, Pi.smul_apply]

private lemma memLp_synthReal {W : ℝ → ℝ → ℂ} (hconj : ∀ t ξ, starRingEnd ℂ (W t ξ) = W t (-ξ))
    (hcont : Continuous (uncurry W))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (k : ℕ) (t : ℝ) : MemLp (synthReal W k t) 2 volume := by
  have hc : Continuous (synthReal W k t) :=
    (continuous_synthReal hcont hdom k).comp (continuous_const.prodMk continuous_id)
  have hfg := freqSlice_l1_l2 hcont hdom k t
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), ← eLpNorm_ofReal_eq hc.aestronglyMeasurable,
    show (fun x ↦ (synthReal W k t x : ℂ)) = 𝓕⁻ (freqSlice W k t) from
      funext fun x ↦ by rw [ofReal_synthReal hconj, synthComplex_eq_fourierInv],
    eLpNorm_fourierInv_two_eq hfg.1 hfg.2]
  exact hfg.2.eLpNorm_lt_top

private lemma continuous_toLp_synthReal {W : ℝ → ℝ → ℂ}
    (hconj : ∀ t ξ, starRingEnd ℂ (W t ξ) = W t (-ξ)) (hcont : Continuous (uncurry W))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (k : ℕ) (hMem : ∀ t : ℝ, MemLp (synthReal W k t) 2 volume) :
    Continuous (fun t : ℝ ↦ (hMem t).toLp (synthReal W k t)) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let T : ℝ := |t₀| + 1; obtain ⟨D, hD, hbd⟩ := hdom T (by positivity) k
  let bound : ℝ → ℝ := fun η ↦ 2 * (D * (1 + η ^ 2)⁻¹)
  have h_ae_bd : ∀ᶠ s in 𝓝 t₀, ∀ᵐ η ∂volume,
      ‖freqSlice W k s η - freqSlice W k t₀ η‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ‖bound η‖ₑ := by
    refine Filter.eventually_of_mem (Icc_mem_nhds (a := -T) (b := T)
      (by linarith [neg_le_abs t₀]) (by linarith [le_abs_self t₀])) fun s hs ↦
      ae_of_all _ fun η ↦ ?_
    rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le, Real.norm_of_nonneg (by positivity)]
    have ht0 : t₀ ∈ Icc (-T) T := ⟨by linarith [neg_le_abs t₀], by linarith [le_abs_self t₀]⟩
    linarith [norm_sub_le (freqSlice W k s η) (freqSlice W k t₀ η),
      norm_freqSlice_le_of_dom (T := T) hD hbd hs η, norm_freqSlice_le_of_dom (T := T) hD hbd ht0 η]
  have htend := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := 𝓝 t₀)
    (q := 2) (C := 1) (by norm_num)
    (Eventually.of_forall fun s ↦ (freqSlice_l1_l2 hcont hdom k s).1.aestronglyMeasurable)
    ((inv_one_add_sq_mul_props D).2.2.const_mul 2) h_ae_bd (ae_of_all _ fun η ↦
      (continuous_const.mul
        (hcont.comp (continuous_id.prodMk continuous_const))).continuousAt.tendsto)
  have hnorm_eq (s : ℝ) : ‖(hMem s).toLp (synthReal W k s) - (hMem t₀).toLp (synthReal W k t₀)‖ =
      (eLpNorm (freqSlice W k s - freqSlice W k t₀) 2 volume).toReal := by
    rw [← MemLp.toLp_sub (hMem s) (hMem t₀), Lp.norm_toLp,
      ← eLpNorm_ofReal_eq ((hMem s).aestronglyMeasurable.sub (hMem t₀).aestronglyMeasurable)]
    have hs := freqSlice_l1_l2 hcont hdom k s; have ht0 := freqSlice_l1_l2 hcont hdom k t₀
    rw [show (fun x ↦ ((synthReal W k s - synthReal W k t₀) x : ℂ)) =
        𝓕⁻ (freqSlice W k s - freqSlice W k t₀) from funext fun x ↦ by
      rw [Pi.sub_apply, Complex.ofReal_sub, ofReal_synthReal hconj, ofReal_synthReal hconj,
        synthComplex_eq_fourierInv, synthComplex_eq_fourierInv, fourierInv_sub hs.1 ht0.1,
        Pi.sub_apply], eLpNorm_fourierInv_two_eq (hs.1.sub ht0.1) (hs.2.sub ht0.2)]
  simp_rw [hnorm_eq]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma hasDerivAt_toLp_synthReal {W W' : ℝ → ℝ → ℂ}
    (hconj : ∀ t ξ, starRingEnd ℂ (W t ξ) = W t (-ξ))
    (hconj' : ∀ t ξ, starRingEnd ℂ (W' t ξ) = W' t (-ξ))
    (hcont : Continuous (uncurry W)) (hcont' : Continuous (uncurry W'))
    (hdom : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (hdom' : ∀ T > 0, ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Icc (-T) T, ∀ ξ, |ξ| ^ k * ‖W' s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹)
    (hderiv : ∀ s ξ, HasDerivAt (fun r ↦ W r ξ) (W' s ξ) s) (k : ℕ)
    (hMem : ∀ t : ℝ, MemLp (synthReal W k t) 2 volume)
    (hMem' : ∀ t : ℝ, MemLp (synthReal W' k t) 2 volume) (t₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (hMem s).toLp (synthReal W k s))
      ((hMem' t₀).toLp (synthReal W' k t₀)) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  let T : ℝ := |t₀| + 1; obtain ⟨D, hD, hbd⟩ := hdom' T (by positivity) k
  let bound : ℝ → ℝ := fun η ↦ 2 * (D * (1 + η ^ 2)⁻¹)
  let slopeF : ℝ → ℝ → ℂ := fun h ↦ (h : ℂ)⁻¹ • (freqSlice W k (t₀ + h) - freqSlice W k t₀)
  have h_ae_bd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ η ∂volume,
      ‖slopeF h η - freqSlice W' k t₀ η‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ‖bound η‖ₑ := by
    refine Filter.eventually_of_mem (inter_mem_nhdsWithin ({0}ᶜ)
      (Ioo_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num)))
      fun h hh ↦ ae_of_all _ fun η ↦ ?_
    rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le, Real.norm_of_nonneg (by positivity)]
    have hh0 : h ≠ 0 := by simpa using hh.1
    have hh_abs : |h| < 1 := abs_lt.mpr hh.2
    have hfd (s : ℝ) : HasDerivAt (fun r ↦ freqSlice W k r η) (freqSlice W' k s η) s := by
      simpa only [freqSlice] using (hderiv s (2 * Real.pi * η)).const_mul _
    have hmvt : ‖freqSlice W k (t₀ + h) η - freqSlice W k t₀ η‖ ≤ (D * (1 + η ^ 2)⁻¹) * |h| := by
      simpa only [add_sub_cancel_left, Real.norm_eq_abs] using
        (convex_segment t₀ (t₀ + h)).norm_image_sub_le_of_norm_deriv_le
          (fun s _ ↦ (hfd s).differentiableAt) (fun s hs ↦ by
            have hst := abs_le.mp (by simpa [Real.norm_eq_abs, add_sub_cancel_left] using
              norm_sub_le_of_mem_segment hs)
            rw [(hfd s).deriv]
            exact norm_freqSlice_le_of_dom (T := T) hD hbd
              ⟨by linarith [neg_le_abs t₀, hst.1], by linarith [le_abs_self t₀, hst.2]⟩ η)
          (left_mem_segment ℝ t₀ (t₀ + h)) (right_mem_segment ℝ t₀ (t₀ + h))
    have hslope_bd : ‖slopeF h η‖ ≤ D * (1 + η ^ 2)⁻¹ := by
      simp only [slopeF, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs]
      have ha0 : |h| ≠ 0 := abs_ne_zero.mpr hh0
      calc |h|⁻¹ * ‖freqSlice W k (t₀ + h) η - freqSlice W k t₀ η‖
          ≤ |h|⁻¹ * ((D * (1 + η ^ 2)⁻¹) * |h|) := by gcongr
        _ = D * (1 + η ^ 2)⁻¹ := by field_simp
    have ht0 : t₀ ∈ Icc (-T) T := ⟨by linarith [neg_le_abs t₀], by linarith [le_abs_self t₀]⟩
    linarith [norm_sub_le (slopeF h η) (freqSlice W' k t₀ η),
      norm_freqSlice_le_of_dom (T := T) hD hbd ht0 η]
  have htend := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := 𝓝[≠] (0 : ℝ))
    (q := 2) (C := 1) (by norm_num) (Eventually.of_forall fun h ↦
      ((freqSlice_l1_l2 hcont hdom k (t₀ + h)).1.sub
        (freqSlice_l1_l2 hcont hdom k t₀).1).aestronglyMeasurable.const_smul _)
    ((inv_one_add_sq_mul_props D).2.2.const_mul 2) h_ae_bd (ae_of_all _ fun η ↦ by
      have hd_slice : HasDerivAt (fun s ↦ freqSlice W k s η) (freqSlice W' k t₀ η) t₀ := by
        simpa only [freqSlice] using (hderiv t₀ (2 * Real.pi * η)).const_mul _
      simpa only [slopeF, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_inv] using hd_slice.tendsto_slope_zero)
  have hnorm_eq (h : ℝ) : ‖h⁻¹ • ((hMem (t₀ + h)).toLp (synthReal W k (t₀ + h)) -
      (hMem t₀).toLp (synthReal W k t₀)) - (hMem' t₀).toLp (synthReal W' k t₀)‖ =
      (eLpNorm (slopeF h - freqSlice W' k t₀) 2 volume).toReal := by
    have hae : (h⁻¹ • ((hMem (t₀ + h)).toLp (synthReal W k (t₀ + h)) -
        (hMem t₀).toLp (synthReal W k t₀)) - (hMem' t₀).toLp (synthReal W' k t₀) :
          Lp ℝ 2 volume) =ᵐ[volume]
        fun x ↦ h⁻¹ * (synthReal W k (t₀ + h) x - synthReal W k t₀ x) - synthReal W' k t₀ x := by
      filter_upwards [Lp.coeFn_sub (h⁻¹ • ((hMem (t₀ + h)).toLp (synthReal W k (t₀ + h)) -
          (hMem t₀).toLp (synthReal W k t₀))) ((hMem' t₀).toLp (synthReal W' k t₀)),
        Lp.coeFn_smul h⁻¹ ((hMem (t₀ + h)).toLp (synthReal W k (t₀ + h)) -
          (hMem t₀).toLp (synthReal W k t₀)),
        Lp.coeFn_sub ((hMem (t₀ + h)).toLp (synthReal W k (t₀ + h)))
          ((hMem t₀).toLp (synthReal W k t₀)),
        (hMem (t₀ + h)).coeFn_toLp, (hMem t₀).coeFn_toLp, (hMem' t₀).coeFn_toLp]
        with x h1 h2 h3 h4 h5 h6
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4, h5, h6]
    rw [Lp.norm_def, eLpNorm_congr_ae hae, ← eLpNorm_ofReal_eq (f := fun x ↦
      h⁻¹ * (synthReal W k (t₀ + h) x - synthReal W k t₀ x) - synthReal W' k t₀ x)
      ((((hMem (t₀ + h)).aestronglyMeasurable.sub
        (hMem t₀).aestronglyMeasurable).const_mul _).sub (hMem' t₀).aestronglyMeasurable)]
    have h1 := freqSlice_l1_l2 hcont hdom k (t₀ + h); have h2 := freqSlice_l1_l2 hcont hdom k t₀
    have h3 := freqSlice_l1_l2 hcont' hdom' k t₀
    rw [show (fun x ↦ ((h⁻¹ * (synthReal W k (t₀ + h) x - synthReal W k t₀ x) -
          synthReal W' k t₀ x : ℝ) : ℂ)) = 𝓕⁻ (slopeF h - freqSlice W' k t₀) from funext fun x ↦ by
        rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv,
          ofReal_synthReal hconj, ofReal_synthReal hconj, ofReal_synthReal hconj',
          synthComplex_eq_fourierInv, synthComplex_eq_fourierInv, synthComplex_eq_fourierInv,
          fourierInv_sub ((h1.1.sub h2.1).smul _) h3.1, Pi.sub_apply, fourierInv_const_smul,
          Pi.smul_apply, smul_eq_mul, fourierInv_sub h1.1 h2.1, Pi.sub_apply],
      eLpNorm_fourierInv_two_eq (((h1.1.sub h2.1).smul _).sub h3.1)
        (((h1.2.sub h2.2).const_smul _).sub h3.2)]
  simp_rw [hnorm_eq]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma fourierInv_angularFourier_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsf : HasCompactSupport f) (x : ℝ) :
    (𝓕⁻ (fun η ↦ angularFourier f (2 * Real.pi * η)) x).re = f x := by
  have hfC : ContDiff ℝ ∞ (fun y : ℝ ↦ (f y : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hsfC : HasCompactSupport (fun y : ℝ ↦ (f y : ℂ)) := hsf.comp_left Complex.ofReal_zero
  have hinv := congrFun (hfC.continuous.fourierInv_fourier_eq
    (hfC.continuous.integrable_of_hasCompactSupport (μ := volume) hsfC)
    (hfC.integrable_fourier_of_hasCompactSupport hsfC)) x
  rw [show (fun η : ℝ ↦ angularFourier f (2 * Real.pi * η)) = 𝓕 (fun y : ℝ ↦ (f y : ℂ)) from
    funext fun η ↦ by rw [angularFourier_eq_fourier, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul], hinv, Complex.ofReal_re]

/-- Initial position `fourierWaveSynth aTilde u₀ u₁ 0 x = u₀ x`. -/
theorem fourierWaveSynth_zero {aTilde u₀ u₁ : ℝ → ℝ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hsu₀ : HasCompactSupport u₀) (x : ℝ) :
    fourierWaveSynth aTilde u₀ u₁ 0 x = u₀ x := by
  rw [fourierWaveSynth_def, show (2 * Real.pi : ℂ)⁻¹ *
      ∫ ξ : ℝ, Complex.exp (↑(x * ξ) * Complex.I) * freqWaveMode aTilde u₀ u₁ 0 ξ =
      synthComplex (modeAt aTilde u₀ u₁ 0) 0 0 x by simp [synthComplex, modeAt],
    synthComplex_eq_fourierInv,
    show freqSlice (modeAt aTilde u₀ u₁ 0) 0 0 = fun η ↦ angularFourier u₀ (2 * Real.pi * η) from
      funext fun η ↦ by simp [freqSlice, modeAt, freqWaveMode_zero] ]
  exact fourierInv_angularFourier_eq hu₀ hsu₀ x

private lemma modeAt_conj {aTilde u₀ u₁ : ℝ → ℝ} (ha : Continuous aTilde) (j : Fin 3) (t ξ : ℝ) :
    starRingEnd ℂ (modeAt aTilde u₀ u₁ j t ξ) = modeAt aTilde u₀ u₁ j t (-ξ) := by
  fin_cases j
  · exact conj_freqWaveMode ha u₀ u₁ t ξ
  · exact conj_freqWaveModeVel ha u₀ u₁ t ξ
  · simp [modeAt, Complex.real_smul, conj_freqWaveMode ha u₀ u₁ t ξ]

private def waveSlot (aTilde u₀ u₁ : ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ
  | 0 => fourierWaveSynth aTilde u₀ u₁
  | 1 => fun t y ↦ deriv (fun s ↦ fourierWaveSynth aTilde u₀ u₁ s y) t
  | 2 => fun t y ↦ deriv (fun s ↦ deriv (fun r ↦ fourierWaveSynth aTilde u₀ u₁ r y) s) t

section WaveSynthRegularity

variable {aTilde u₀ u₁ : ℝ → ℝ} (ha : ContDiff ℝ 1 aTilde) (ha_pos : ∀ t : ℝ, 0 < aTilde t)
  (hu₀ : ContDiff ℝ ∞ u₀) (hsu₀ : HasCompactSupport u₀) (hu₁ : ContDiff ℝ ∞ u₁)
  (hsu₁ : HasCompactSupport u₁)

include ha hu₀ hsu₀ hu₁ hsu₁ in
private lemma modeAt_cont (j : Fin 3) : Continuous (uncurry (modeAt aTilde u₀ u₁ j)) := by
  have hi₀ := hu₀.continuous.integrable_of_hasCompactSupport (μ := volume) hsu₀
  have hi₁ := hu₁.continuous.integrable_of_hasCompactSupport (μ := volume) hsu₁
  fin_cases j <;> [exact continuous_freqWaveMode ha.continuous hi₀ hi₁;
    exact continuous_freqWaveModeVel ha.continuous hi₀ hi₁;
    exact continuous_freqWaveModeAccel ha.continuous hi₀ hi₁]

include ha ha_pos hu₀ hsu₀ hu₁ hsu₁

private lemma modeAt_dom (j : Fin 3) (T : ℝ) (hT : 0 < T) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc (-T) T, ∀ ξ : ℝ,
      |ξ| ^ k * ‖modeAt aTilde u₀ u₁ j s ξ‖ ≤ D * (1 + ξ ^ 2)⁻¹ := by
  obtain ⟨D, hD, hbd⟩ := exists_dom_freqWaveMode_const ha ha_pos hu₀ hsu₀ hu₁ hsu₁ hT k
  refine ⟨D, hD, fun s hs ξ ↦ ?_⟩
  fin_cases j <;> [exact (hbd s hs ξ).1; exact (hbd s hs ξ).2.1;
    (dsimp only [modeAt]; rw [← (hasDerivAt_freqWaveModeVel ha.continuous u₀ u₁ s ξ).deriv];
      exact (hbd s hs ξ).2.2)]

private lemma waveSlot_eq_synthReal (j : Fin 3) (t x : ℝ) :
    waveSlot aTilde u₀ u₁ j t x = synthReal (modeAt aTilde u₀ u₁ j) 0 t x := by
  have h01 (s : ℝ) : waveSlot aTilde u₀ u₁ 1 s x = synthReal (modeAt aTilde u₀ u₁ 1) 0 s x := by
    change deriv (fun r ↦ fourierWaveSynth aTilde u₀ u₁ r x) s =
      synthReal (modeAt aTilde u₀ u₁ 1) 0 s x
    rw [show (fun r ↦ fourierWaveSynth aTilde u₀ u₁ r x) =
        fun r ↦ synthReal (modeAt aTilde u₀ u₁ 0) 0 r x from
      funext fun r ↦ by simp [fourierWaveSynth_def, synthReal, synthComplex, modeAt] ]
    exact (hasDerivAt_synthReal_time (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 0)
      (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 1) (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0)
      (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1)
      (fun r ξ ↦ hasDerivAt_freqWaveMode ha.continuous u₀ u₁ r ξ) 0 s x).deriv
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · simp [waveSlot, fourierWaveSynth_def, synthReal, synthComplex, modeAt]
  · exact h01 t
  · change deriv (fun s ↦ deriv (fun r ↦ fourierWaveSynth aTilde u₀ u₁ r x) s) t =
      synthReal (modeAt aTilde u₀ u₁ 2) 0 t x
    rw [show (fun s ↦ deriv (fun r ↦ fourierWaveSynth aTilde u₀ u₁ r x) s) =
        fun s ↦ synthReal (modeAt aTilde u₀ u₁ 1) 0 s x from funext h01]
    exact (hasDerivAt_synthReal_time (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 1)
      (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 2) (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1)
      (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 2)
      (fun s ξ ↦ hasDerivAt_freqWaveModeVel ha.continuous u₀ u₁ s ξ) 0 t x).deriv
  · omega

private lemma iteratedDeriv_waveSlot_eq (j : Fin 3) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (waveSlot aTilde u₀ u₁ j t) = synthReal (modeAt aTilde u₀ u₁ j) k t := by
  ext x
  rw [show waveSlot aTilde u₀ u₁ j t = synthReal (modeAt aTilde u₀ u₁ j) 0 t from
    funext (waveSlot_eq_synthReal ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j t)]
  exact iteratedDeriv_synthReal_space (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j)
    (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j) k t x

/-- For every `t : ℝ`, `x ↦ fourierWaveSynth aTilde u₀ u₁ t x` is smooth (`C^∞(ℝ)`). -/
theorem contDiff_fourierWaveSynth_space (t : ℝ) :
    ContDiff ℝ ∞ (fourierWaveSynth aTilde u₀ u₁ t) := by
  rw [show fourierWaveSynth aTilde u₀ u₁ t = synthReal (modeAt aTilde u₀ u₁ 0) 0 t from
    funext (waveSlot_eq_synthReal ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 t)]
  exact contDiff_synthReal_space (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 0)
    (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0) t

private lemma continuous_iteratedDeriv_waveSlot (j : Fin 3) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (waveSlot aTilde u₀ u₁ j p.1) p.2) := by
  simp_rw [iteratedDeriv_waveSlot_eq ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j k]
  exact continuous_synthReal (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j)
    (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j) k

/-- Joint continuity of `(t, x) ↦ iteratedDeriv k (fourierWaveSynth aTilde u₀ u₁ t) x`. -/
theorem continuous_iteratedDeriv_fourierWaveSynth (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (fourierWaveSynth aTilde u₀ u₁ p.1) p.2) :=
  continuous_iteratedDeriv_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 k

/-- Joint continuity of `(t, x) ↦ iteratedDeriv k (∂_t fourierWaveSynth aTilde u₀ u₁ t) x`. -/
theorem continuous_iteratedDeriv_deriv_fourierWaveSynth (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      iteratedDeriv k (fun y ↦ deriv (fun s ↦ fourierWaveSynth aTilde u₀ u₁ s y) p.1) p.2) :=
  continuous_iteratedDeriv_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1 k

/-- Joint continuity of `(t, x) ↦ iteratedDeriv k (∂_t^2 fourierWaveSynth aTilde u₀ u₁ t) x`. -/
theorem continuous_iteratedDeriv_deriv_deriv_fourierWaveSynth (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k
      (fun y ↦ deriv (fun s ↦ deriv (fun r ↦ fourierWaveSynth aTilde u₀ u₁ r y) s) p.1) p.2) :=
  continuous_iteratedDeriv_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 2 k

/-- Symmetry of mixed partial derivatives `∂_x ∂_t u = ∂_t ∂_x u` for `fourierWaveSynth`. -/
theorem deriv_deriv_fourierWaveSynth_comm (t x : ℝ) :
    deriv (fun y ↦ deriv (fun s ↦ fourierWaveSynth aTilde u₀ u₁ s y) t) x =
      deriv (fun s ↦ deriv (fourierWaveSynth aTilde u₀ u₁ s) x) t := by
  have hlhs : deriv (fun y ↦ deriv (fun s ↦ fourierWaveSynth aTilde u₀ u₁ s y) t) x =
      synthReal (modeAt aTilde u₀ u₁ 1) 1 t x := by
    rw [← iteratedDeriv_one]
    exact congrFun (iteratedDeriv_waveSlot_eq ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1 1 t) x
  rw [hlhs, show (fun s ↦ deriv (fourierWaveSynth aTilde u₀ u₁ s) x) =
      fun s ↦ synthReal (modeAt aTilde u₀ u₁ 0) 1 s x from funext fun s ↦ by
    rw [← iteratedDeriv_one]
    exact congrFun (iteratedDeriv_waveSlot_eq ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 1 s) x]
  exact ((hasDerivAt_synthReal_time (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 0)
    (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 1) (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0)
    (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1)
    (fun s ξ ↦ hasDerivAt_freqWaveMode ha.continuous u₀ u₁ s ξ) 1 t x).deriv).symm

/-- Joint `C²(ℝ²)` regularity of `Function.uncurry (fourierWaveSynth aTilde u₀ u₁)`. -/
theorem contDiff_fourierWaveSynth :
    ContDiff ℝ 2 (Function.uncurry (fourierWaveSynth aTilde u₀ u₁)) := by
  let u := Function.uncurry (fourierWaveSynth aTilde u₀ u₁)
  let ut : ℝ × ℝ → ℝ := fun p ↦ synthReal (modeAt aTilde u₀ u₁ 1) 0 p.1 p.2
  let ux : ℝ × ℝ → ℝ := fun p ↦ synthReal (modeAt aTilde u₀ u₁ 0) 1 p.1 p.2
  have hc0 := modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 0; have hc1 := modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 1
  have hc2 := modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ 2
  have hd0 := modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0
  have hd1 := modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1
  have hd2 := modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 2
  have hu_t (t x : ℝ) : HasDerivAt (fun s ↦ u (s, x)) (ut (t, x)) t := by
    rw [show (fun s ↦ u (s, x)) = fun s ↦ synthReal (modeAt aTilde u₀ u₁ 0) 0 s x from
      funext fun s ↦ waveSlot_eq_synthReal ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 s x]
    exact hasDerivAt_synthReal_time hc0 hc1 hd0 hd1
      (fun s ξ ↦ hasDerivAt_freqWaveMode ha.continuous u₀ u₁ s ξ) 0 t x
  have hu_x (t x : ℝ) : HasDerivAt (fun y ↦ u (t, y)) (ux (t, x)) x := by
    rw [show (fun y ↦ u (t, y)) = synthReal (modeAt aTilde u₀ u₁ 0) 0 t from
      funext fun y ↦ waveSlot_eq_synthReal ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 t y]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_synthComplex_space hc0 hd0 0 t x)
  have hut_1 : ContDiff ℝ 1 ut := contDiff_one_of_continuous_partials
    (fun t x ↦ hasDerivAt_synthReal_time hc1 hc2 hd1 hd2
      (fun s ξ ↦ hasDerivAt_freqWaveModeVel ha.continuous u₀ u₁ s ξ) 0 t x)
    (fun t x ↦ by
      dsimp only [ut]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_synthComplex_space hc1 hd1 0 t x))
    (continuous_synthReal hc2 hd2 0) (continuous_synthReal hc1 hd1 1)
  have hux_1 : ContDiff ℝ 1 ux := contDiff_one_of_continuous_partials
    (fun t x ↦ hasDerivAt_synthReal_time hc0 hc1 hd0 hd1
      (fun s ξ ↦ hasDerivAt_freqWaveMode ha.continuous u₀ u₁ s ξ) 1 t x)
    (fun t x ↦ by
      dsimp only [ux]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_synthComplex_space hc0 hd0 1 t x))
    (continuous_synthReal hc1 hd1 1) (continuous_synthReal hc0 hd0 2)
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_add, Nat.cast_one,
    contDiff_succ_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_of_partials_prod hu_t hu_x (continuous_synthReal hc1 hd1 0)
    p).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ u = fun p ↦ ut p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ux p • ContinuousLinearMap.snd ℝ ℝ ℝ from funext fun p ↦
    (hasFDerivAt_of_partials_prod hu_t hu_x (continuous_synthReal hc1 hd1 0) p).fderiv]
  exact (hut_1.smul contDiff_const).add (hux_1.smul contDiff_const)

/-- Classical wave equation `∂_t^2 u(t, x) - aTilde(t)^2 ∂_x^2 u(t, x) = 0` on `ℝ × ℝ`. -/
theorem fourierWaveSynth_wave_pde (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ fourierWaveSynth aTilde u₀ u₁ r x) s) t -
      aTilde t ^ 2 * deriv (deriv (fourierWaveSynth aTilde u₀ u₁ t)) x = 0 := by
  change waveSlot aTilde u₀ u₁ 2 t x -
    aTilde t ^ 2 * deriv (deriv (waveSlot aTilde u₀ u₁ 0 t)) x = 0
  rw [waveSlot_eq_synthReal ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 2 t x,
    show deriv (deriv (waveSlot aTilde u₀ u₁ 0 t)) x = synthReal (modeAt aTilde u₀ u₁ 0) 2 t x by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
      exact congrFun (iteratedDeriv_waveSlot_eq ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 2 t) x]
  suffices aTilde t ^ 2 * synthReal (modeAt aTilde u₀ u₁ 0) 2 t x =
      synthReal (modeAt aTilde u₀ u₁ 2) 0 t x by rw [this, sub_self]
  simp only [synthReal, synthComplex, pow_zero, one_mul, modeAt]
  rw [← Complex.re_ofReal_mul, Complex.ofReal_pow, ← mul_assoc,
    mul_comm ((aTilde t : ℂ) ^ 2) (2 * Real.pi : ℂ)⁻¹, mul_assoc, ← integral_const_mul]
  congr 2; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [Complex.real_smul]; push_cast
  calc (aTilde t : ℂ) ^ 2 * (Complex.exp (↑x * ↑ξ * Complex.I) *
          ((Complex.I * ↑ξ) ^ 2 * freqWaveMode aTilde u₀ u₁ t ξ))
      = Complex.exp (↑x * ↑ξ * Complex.I) *
          (-((aTilde t : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * freqWaveMode aTilde u₀ u₁ t ξ)) := by
        rw [show (Complex.I * ↑ξ) ^ 2 = -(↑ξ ^ 2 : ℂ) by rw [mul_pow, Complex.I_sq]; ring]; ring

/-- Initial velocity `∂_t fourierWaveSynth aTilde u₀ u₁ 0 x = u₁ x`. -/
theorem deriv_fourierWaveSynth_zero (x : ℝ) :
    deriv (fun s ↦ fourierWaveSynth aTilde u₀ u₁ s x) 0 = u₁ x := by
  change waveSlot aTilde u₀ u₁ 1 0 x = u₁ x
  rw [waveSlot_eq_synthReal ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1 0 x, synthReal,
    synthComplex_eq_fourierInv,
    show freqSlice (modeAt aTilde u₀ u₁ 1) 0 0 = fun η ↦ angularFourier u₁ (2 * Real.pi * η) from
      funext fun η ↦ by simp [freqSlice, modeAt, freqWaveModeVel_zero] ]
  exact fourierInv_angularFourier_eq hu₁ hsu₁ x

private lemma memLp_waveSlot (j : Fin 3) (k : ℕ) (t : ℝ) :
    MemLp (iteratedDeriv k (waveSlot aTilde u₀ u₁ j t)) 2 volume := by
  rw [iteratedDeriv_waveSlot_eq ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j k t]
  exact memLp_synthReal (modeAt_conj ha.continuous j)
    (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j) (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j) k t

private lemma continuous_toLp_waveSlot (j : Fin 3) (k : ℕ) :
    Continuous (fun t : ℝ ↦ (memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j k t).toLp _) := by
  have hM := memLp_synthReal (modeAt_conj ha.continuous j)
    (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j) (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j) k
  rw [show (fun t : ℝ ↦ (memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j k t).toLp _) =
    fun t : ℝ ↦ (hM t).toLp (synthReal (modeAt aTilde u₀ u₁ j) k t) from funext fun t ↦
      MemLp.toLp_congr _ _ (Eventually.of_forall
        (congrFun (iteratedDeriv_waveSlot_eq ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j k t)))]
  exact continuous_toLp_synthReal (modeAt_conj ha.continuous j)
    (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j) (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j) k hM

/-- Square-integrability (`L²(ℝ)`) of `iteratedDeriv k (fourierWaveSynth aTilde u₀ u₁ t)`. -/
theorem memLp_iteratedDeriv_fourierWaveSynth (k : ℕ) (t : ℝ) :
    MemLp (iteratedDeriv k (fourierWaveSynth aTilde u₀ u₁ t)) 2 volume :=
  memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 k t

/-- Square-integrability (`L²(ℝ)`) of `iteratedDeriv k (∂_t fourierWaveSynth aTilde u₀ u₁ t)`. -/
theorem memLp_iteratedDeriv_deriv_fourierWaveSynth (k : ℕ) (t : ℝ) :
    MemLp (iteratedDeriv k (fun y ↦ deriv (fun s ↦ fourierWaveSynth aTilde u₀ u₁ s y) t))
      2 volume := memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1 k t

/-- Square-integrability (`L²(ℝ)`) of `iteratedDeriv k (∂_t^2 fourierWaveSynth aTilde u₀ u₁ t)`. -/
theorem memLp_iteratedDeriv_deriv_deriv_fourierWaveSynth (k : ℕ) (t : ℝ) :
    MemLp (iteratedDeriv k (fun y ↦ deriv (fun s ↦
      deriv (fun r ↦ fourierWaveSynth aTilde u₀ u₁ r y) s) t)) 2 volume :=
  memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 2 k t

/-- `L²`-continuity in `t` of `iteratedDeriv k (fourierWaveSynth aTilde u₀ u₁ t)`. -/
theorem continuous_toLp_iteratedDeriv_fourierWaveSynth (k : ℕ) : Continuous (fun t : ℝ ↦
    (memLp_iteratedDeriv_fourierWaveSynth ha ha_pos hu₀ hsu₀ hu₁ hsu₁ k t).toLp _) :=
  continuous_toLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 k

/-- `L²`-continuity in `t` of `iteratedDeriv k (∂_t fourierWaveSynth aTilde u₀ u₁ t)`. -/
theorem continuous_toLp_iteratedDeriv_deriv_fourierWaveSynth (k : ℕ) : Continuous (fun t : ℝ ↦
    (memLp_iteratedDeriv_deriv_fourierWaveSynth ha ha_pos hu₀ hsu₀ hu₁ hsu₁ k t).toLp _) :=
  continuous_toLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1 k

/-- `L²`-continuity in `t` of `iteratedDeriv k (∂_t^2 fourierWaveSynth aTilde u₀ u₁ t)`. -/
theorem continuous_toLp_iteratedDeriv_deriv_deriv_fourierWaveSynth (k : ℕ) : Continuous (fun t : ℝ ↦
    (memLp_iteratedDeriv_deriv_deriv_fourierWaveSynth ha ha_pos hu₀ hsu₀ hu₁ hsu₁ k t).toLp _) :=
  continuous_toLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 2 k

private lemma hasDerivAt_toLp_waveSlot (j j' : Fin 3)
    (hderiv : ∀ s ξ, HasDerivAt (fun r ↦ modeAt aTilde u₀ u₁ j r ξ)
      (modeAt aTilde u₀ u₁ j' s ξ) s) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j k s).toLp _)
      ((memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j' k t).toLp _) t := by
  have hM := memLp_synthReal (modeAt_conj ha.continuous j) (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j)
    (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j) k
  have hM' := memLp_synthReal (modeAt_conj ha.continuous j')
    (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j') (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j') k
  rw [show (fun s : ℝ ↦ (memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j k s).toLp _) =
      fun s : ℝ ↦ (hM s).toLp (synthReal (modeAt aTilde u₀ u₁ j) k s) from funext fun s ↦
      MemLp.toLp_congr _ _ (Eventually.of_forall
        (congrFun (iteratedDeriv_waveSlot_eq ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j k s))),
    show (memLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j' k t).toLp _ =
      (hM' t).toLp (synthReal (modeAt aTilde u₀ u₁ j') k t) from MemLp.toLp_congr _ _
      (Eventually.of_forall (congrFun
        (iteratedDeriv_waveSlot_eq ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j' k t)))]
  exact hasDerivAt_toLp_synthReal (modeAt_conj ha.continuous j) (modeAt_conj ha.continuous j')
    (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j) (modeAt_cont ha hu₀ hsu₀ hu₁ hsu₁ j')
    (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j) (modeAt_dom ha ha_pos hu₀ hsu₀ hu₁ hsu₁ j')
    hderiv k hM hM' t

/-- `L²`-valued time differentiability of `iteratedDeriv k (fourierWaveSynth aTilde u₀ u₁ t)`. -/
theorem hasDerivAt_toLp_iteratedDeriv_fourierWaveSynth (k : ℕ) (t : ℝ) : HasDerivAt (fun s : ℝ ↦
      (memLp_iteratedDeriv_fourierWaveSynth ha ha_pos hu₀ hsu₀ hu₁ hsu₁ k s).toLp _)
    ((memLp_iteratedDeriv_deriv_fourierWaveSynth ha ha_pos hu₀ hsu₀ hu₁ hsu₁ k t).toLp _) t :=
  hasDerivAt_toLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 0 1
    (fun s ξ ↦ hasDerivAt_freqWaveMode ha.continuous u₀ u₁ s ξ) k t

/-- `L²`-valued time differentiability of `iteratedDeriv k (∂_t fourierWaveSynth)`. -/
theorem hasDerivAt_toLp_iteratedDeriv_deriv_fourierWaveSynth (k : ℕ) (t : ℝ) : HasDerivAt
    (fun s : ℝ ↦ (memLp_iteratedDeriv_deriv_fourierWaveSynth
      ha ha_pos hu₀ hsu₀ hu₁ hsu₁ k s).toLp _)
    ((memLp_iteratedDeriv_deriv_deriv_fourierWaveSynth ha ha_pos hu₀ hsu₀ hu₁ hsu₁ k t).toLp _) t :=
  hasDerivAt_toLp_waveSlot ha ha_pos hu₀ hsu₀ hu₁ hsu₁ 1 2
    (fun s ξ ↦ hasDerivAt_freqWaveModeVel ha.continuous u₀ u₁ s ξ) k t

end WaveSynthRegularity
end FourierWaveSynthesis
end TimeVarWave
